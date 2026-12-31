// Camera Action for JinSB; event driven, no polling.
// Selector references: the user-supplied PullOver Pro and Triggr Lite (iOS 27).
// Only one backend may own a physical press; all other events pass through.
const VERSION = "1.0-beta.2";
const TARGET = "SBCaptureHardwareButton";
const ACTION = "_captureButtonGestureRecognizerAction:";
const DOWN = "_handleButtonDownAtTimestamp:isAccessibilityEvent:";
const UP = "_handleButtonUpAtTimestamp:forDownTimestamp:isAccessibilityEvent:";
const FULL_PRESS = "SBCaptureHardwareButtonFullPressRecognizer";
const TAG = "[Camera Action]";
const PASS = 1, TAKE = 2;
let on = true;
let backend = "", directDownHook = false, directUpHook = false, gestureHook = false, frontHook = false;
let route = 0, lastAction = -Infinity;
let directPress = null, gesturePress = null, generation = 0;
let sensorHook = false, sensorQueued = false, sensorEpoch = 0;
let sensorAccum = 0, volumeRemainder = 0, lastSensorLog = -Infinity, sensorBackoff = 0;
let lastSensorRead = -Infinity, lastSensorTouch = -Infinity, lastSensorPosition = null;
const SENSOR_CHANGED = "_dynamicButtonsChanged:withEvent:";
const HOLD_MS = 500;
let frontKnown = false, frontID = "";
let reported = new Set();

const say = (...a) => log(TAG, ...a);
function once(key, ...a) {
  if (reported.has(key) || reported.size >= 48) return;
  reported.add(key);
  say(...a);
}
function has(obj, sel) {
  return !!obj && !!obj.call("respondsToSelector:", sel);
}
function shared(name, selector) {
  const c = cls(name);
  return has(c, selector) ? c.call(selector) : null;
}
function app() { return shared("UIApplication", "sharedApplication"); }
function isUnlocked() {
  const manager = shared("SBLockScreenManager", "sharedInstance");
  if (!has(manager, "isUILocked")) return false;
  const value = manager.isUILocked();
  return value === false || value === 0;
}
function rememberDisplay(obj) {
  if (!obj) { frontID = ""; frontKnown = true; return; }
  if (!has(obj, "bundleIdentifier")) { frontKnown = false; return; }
  const identifier = obj.bundleIdentifier();
  if (typeof identifier !== "string" || !identifier) { frontKnown = false; return; }
  frontID = identifier.toLowerCase();
  frontKnown = true;
}
function refreshFront() {
  try {
    const sb = app();
    // A null frontmost application is the unlocked Home Screen. If neither
    // selector is available, rely on SpringBoard's frontDisplayDidChange:.
    for (const sel of ["_accessibilityFrontMostApplication", "frontmostApplication"]) {
      if (has(sb, sel)) { rememberDisplay(sb.call(sel)); if (frontKnown) return; }
    }
  } catch (e) {}
}
function mayRemap() {
  if (!on || !isUnlocked()) return false;
  const phone = shared("SBTelephonyManager", "sharedTelephonyManager");
  if (has(phone, "incomingCallExists") && phone.incomingCallExists()) return false;
  refreshFront();
  // Fail open if the current screen cannot be identified.
  if (!frontKnown) { once("front", "Front app unknown; stock event retained. Open Home Screen and retry."); return false; }
  if (frontID === "com.apple.camera" || frontID === "com.apple.cameraoverlayangel") return false;
  // Optional Home Screen-only mode gives camera apps their original controls.
  if (pref("homeOnly") === true && frontID && frontID !== "com.apple.springboard") return false;
  return true;
}
function flashlight() {
  const ctrl = shared("SBUIFlashlightController", "sharedInstance");
  if (!has(ctrl, "level") || !has(ctrl, "setLevel:")) return null;
  return ctrl;
}
function ringer() {
  const sb = app();
  if (!has(sb, "ringerControl")) return null;
  const r = sb.ringerControl();
  if (!has(r, "setRingerMuted:withFeedback:reason:clientType:") ||
      (!has(r, "isRingerMuted") && !has(r, "valueForKey:"))) return null;
  return r;
}
function focusService() {
  const c = cls("DNDModeAssertionService");
  if (!has(c, "serviceForClientIdentifier:")) return null;
  return c.call("serviceForClientIdentifier:", "com.apple.donotdisturb.control-center.module");
}
function focusReady() {
  const dnd = focusService(), details = cls("DNDModeAssertionDetails");
  return has(dnd, "activeModeAssertionWithError:") &&
    has(dnd, "invalidateAllActiveModeAssertionsWithError:") &&
    has(dnd, "takeModeAssertionWithDetails:error:") &&
    has(details, "userRequestedAssertionDetailsWithIdentifier:modeIdentifier:lifetime:");
}
function validBundle(value) {
  return typeof value === "string" && value.length <= 180 && /^[a-zA-Z0-9][a-zA-Z0-9.-]*\.[a-zA-Z0-9.-]+$/.test(value);
}
function selection() {
  const mode = String(pref("action") || "Flashlight");
  if (mode === "Flashlight") {
    if (flashlight()) return { mode };
    once("flashlight", "SBUIFlashlightController unavailable; stock Camera retained.");
  } else if (mode === "Silent Mode") {
    if (ringer()) return { mode };
    once("ringer", "Ringer controller unavailable; stock Camera retained.");
  } else if (mode === "Do Not Disturb") {
    if (focusReady()) return { mode };
    once("focus", "Focus service unavailable; stock Camera retained.");
  } else if (mode === "Home Screen") {
    if (has(app(), "_simulateHomeButtonPressWithCompletion:")) return { mode };
  } else if (mode === "Open App") {
    const bundle = String(pref("bundleID") || "com.apple.Preferences").trim();
    if (!validBundle(bundle)) { once("bundle", "Invalid bundle identifier; stock Camera retained."); return null; }
    const sb = app();
    if (!has(sb, "launchApplicationWithIdentifier:suspended:")) {
      once("launch", "App launching selector unavailable; stock Camera retained."); return null;
    }
    const controller = shared("SBApplicationController", "sharedInstance");
    if (has(controller, "applicationWithBundleIdentifier:") &&
        !controller.call("applicationWithBundleIdentifier:", bundle)) {
      once("missingApp:"+bundle, "Application not found:", bundle); return null;
    }
    return { mode, bundle };
  } else if (mode === "Run Shortcut") {
    const name = String(pref("shortcutName") || "").trim();
    if (!name || name.length > 120) { once("shortcutName", "Enter the exact shortcut name; stock Camera retained."); return null; }
    const sb = app();
    if (!has(sb, "openURL:options:completionHandler:") ||
        !has(cls("NSURL"), "URLWithString:")) {
      once("shortcutURL", "Shortcut URL opening unavailable; stock Camera retained."); return null;
    }
    return { mode, name };
  }
  // Stock Camera and Diagnostics intentionally preserve all native events.
  return null;
}
function run(selected) {
  // Resolve fresh native objects; never store remote handles between callbacks.
  if (!mayRemap()) return false;
  if (selected.mode === "Flashlight") {
    const ctrl = flashlight();
    if (!ctrl) return false;
    const level = Number(ctrl.level());
    if (!Number.isFinite(level) || level < 0) return false;
    if (level > 0) {
      ctrl.call("setLevel:", 0);
      if (has(ctrl, "coolDown")) ctrl.coolDown();
    } else {
      // iOS 27's stock controller warms the torch before setting brightness.
      if (has(ctrl, "warmUp")) ctrl.warmUp();
      const stored = has(ctrl, "_loadFlashlightLevel") ? Number(ctrl.call("_loadFlashlightLevel")) : 2;
      ctrl.call("setLevel:", Math.min(4, Math.max(1, Number.isFinite(stored) && stored > 0 ? stored : 2)));
    }
    say("Flashlight toggle requested");
    return true;
  }
  if (selected.mode === "Silent Mode") {
    const r = ringer();
    if (!r) return false;
    const value = has(r, "isRingerMuted") ? r.isRingerMuted() : r.call("valueForKey:", "_ringerMuted");
    if (value === null || value === undefined || !Number.isFinite(Number(value))) return false;
    r.call("setRingerMuted:withFeedback:reason:clientType:", !Boolean(Number(value)), true, "Camera Action", 1);
    say("Silent Mode toggle requested");
    return true;
  }
  if (selected.mode === "Do Not Disturb") {
    const dnd = focusService(), details = cls("DNDModeAssertionDetails");
    if (!has(dnd, "activeModeAssertionWithError:")) return false;
    if (dnd.call("activeModeAssertionWithError:", 0)) {
      if (!has(dnd, "invalidateAllActiveModeAssertionsWithError:")) return false;
      dnd.call("invalidateAllActiveModeAssertionsWithError:", 0);
    } else {
      if (!has(dnd, "takeModeAssertionWithDetails:error:") ||
          !has(details, "userRequestedAssertionDetailsWithIdentifier:modeIdentifier:lifetime:")) return false;
      const request = details.call("userRequestedAssertionDetailsWithIdentifier:modeIdentifier:lifetime:",
        "com.apple.control-center.manual-toggle", "com.apple.donotdisturb.mode.default", null);
      if (!request) return false;
      dnd.call("takeModeAssertionWithDetails:error:", request, 0);
    }
    say("Do Not Disturb toggle requested");
    return true;
  }
  if (selected.mode === "Home Screen") {
    const sb = app();
    if (!has(sb, "_simulateHomeButtonPressWithCompletion:")) return false;
    sb.call("_simulateHomeButtonPressWithCompletion:", null);
    say("Home Screen requested");
    return true;
  }
  if (selected.mode === "Open App") {
    const sb = app();
    if (!has(sb, "launchApplicationWithIdentifier:suspended:")) return false;
    sb.call("launchApplicationWithIdentifier:suspended:", selected.bundle, false);
    say("App launch requested:", selected.bundle);
    return true;
  }
  if (selected.mode === "Run Shortcut") {
    const sb = app(), URL = cls("NSURL");
    if (!has(sb, "openURL:options:completionHandler:") || !has(URL, "URLWithString:")) return false;
    const url = URL.call("URLWithString:", "shortcuts://run-shortcut?name=" + encodeURIComponent(selected.name));
    if (!url) return false;
    if (has(sb, "canOpenURL:") && !sb.call("canOpenURL:", url)) return false;
    // Nil completion: JinSB does not bridge blocks. The system handles
    // authorization, any user prompt, and opening the shortcut.
    sb.call("openURL:options:completionHandler:", url, {}, null);
    say("Shortcut requested:", selected.name);
    return true;
  }
  return false;
}
// One-shot action scheduling, as in the supplied Triggr example. No repeat
// timer. Generations cancel pending work on disable or preference changes.
function reset() {
  route = 0;
  directPress = null;
  gesturePress = null;
  generation++;
  resetSensor();
}
function schedule(selected) {
  const now = Date.now();
  if (now - lastAction < 250) return;
  lastAction = now;
  const token = generation;
  after(0.02, () => {
    if (!on || token !== generation) return;
    try {
      if (!selected || !run(selected)) say("Action unavailable; next press can use stock Camera.");
    } catch (e) { say("Action failed:", String(e)); }
  });
}
function prepare() {
  const mode = String(pref("action") || "Flashlight");
  if (mode === "Stock Camera" || mode === "Diagnostics" || !mayRemap()) return null;
  const selected = selection();
  return selected ? {
    selected,
    started: Date.now(),
    generation,
    hold: pref("activation") === "Hold (0.5 sec)",
    fired: false
  } : null;
}
function beginHold(press, isCurrent) {
  if (!press || !press.hold) return;
  const token = generation;
  after(HOLD_MS / 1000, () => {
    if (!on || token !== generation || !isCurrent() || press.fired) return;
    press.fired = true;
    schedule(press.selected);
  });
}
function finish(press) {
  if (!press || press.fired || press.generation !== generation) return;
  // If queue delivery delayed the hold timer until physical release, allow
  // the release to complete an already-long press once, never twice.
  if (press.hold && Date.now() - press.started < HOLD_MS) return;
  press.fired = true;
  schedule(press.selected);
}
function debug(...a) {
  if (pref("diagnostics") === true || pref("action") === "Diagnostics") say(...a);
}
function physical(value) {
  // Accessibility-generated events from other tweaks must remain untouched.
  return value === false || value === 0;
}
function stamp(value) {
  const n = Number(value);
  return Number.isSafeInteger(n) && n >= 0 ? n : null;
}
function nativeDown(self, orig, timestamp, accessibility) {
  if (backend !== "native" || !on || !physical(accessibility)) return orig();
  let down;
  try {
    down = stamp(timestamp);
    debug("Native down", down);
    if (down === null) throw new Error("Invalid physical timestamp");
    if (directPress && directPress.down === down) return;
    directPress = null;
    const press = prepare();
    if (press) {
      press.down = down;
      directPress = press;
      beginHold(press, () => directPress === press);
      return;
    }
  } catch (e) {
    directPress = null;
    once("downError", "Native down error:", String(e));
  }
  return orig();
}
function nativeUp(self, orig, timestamp, downTimestamp, accessibility) {
  if (backend !== "native" || !on || !physical(accessibility)) return orig();
  const down = stamp(downTimestamp);
  debug("Native up", stamp(timestamp), "for", down);
  const press = directPress;
  if (!press || down === null || press.down !== down) return orig();
  directPress = null;
  try { finish(press); } catch (e) { once("upError", "Native up error:", String(e)); }
  // Both the matched down and up belonged to the tweak; never pass an
  // unmatched release into the stock state machine.
}
function decide(recognizer) {
  if (backend !== "gesture" || !on) return false;
  let own = false;
  try {
    if (!recognizer) return false;
    const kind = String(recognizer.class().description());
    if (kind !== FULL_PRESS) {
      once("class:"+kind, "Ignored recognizer:", kind);
      return false;
    }
    const state = Number(recognizer.state());
    own = route === TAKE;
    debug("Native full press", kind, "state", state);
    if ([0,4,5].includes(state)) {
      route = 0; gesturePress = null;
      return own;
    }
    if (![1,2,3].includes(state)) return false;
    if (state === 2 && route === 0) route = PASS;
    if (state === 1 || (state === 3 && route === 0)) {
      gesturePress = prepare();
      route = gesturePress ? TAKE : PASS;
      own = route === TAKE;
      const press = gesturePress;
      if (state === 1 && press) beginHold(press, () => gesturePress === press);
    }
    if (route !== TAKE) {
      if (state === 3) { route = 0; gesturePress = null; }
      return false;
    }
    if (state !== 3) return true;
    const press = gesturePress;
    route = 0; gesturePress = null;
    finish(press);
    return true;
  } catch (e) {
    route = 0; gesturePress = null;
    once("callbackError", "Gesture processing failed:", String(e));
    return own;
  }
}
function handler(self, orig, recognizer) {
  if (!decide(recognizer)) return orig();
}
function available(name, selector, count) {
  const c = cls(name);
  if (!c || !c.call("instancesRespondToSelector:", selector)) return false;
  if (count && has(c, "instanceMethodSignatureForSelector:")) {
    const sig = c.call("instanceMethodSignatureForSelector:", selector);
    if (!sig || Number(sig.numberOfArguments()) !== count ||
        Number(sig.methodReturnLength()) !== 0) return false;
  }
  return true;
}
function installNative() {
  if (directDownHook && directUpHook) return true;
  if (!available(TARGET, DOWN, 4) || !available(TARGET, UP, 5)) return false;
  // Install the release first. The hooks remain pass-through unless BOTH
  // installs succeed and the native backend is selected.
  if (!directUpHook) directUpHook = hook(TARGET, UP, nativeUp) !== false;
  if (!directUpHook) return false;
  if (!directDownHook) directDownHook = hook(TARGET, DOWN, nativeDown) !== false;
  return directDownHook && directUpHook;
}
function installGesture() {
  if (gestureHook) return true;
  if (!available(TARGET, ACTION, 3)) return false;
  gestureHook = hook(TARGET, ACTION, handler) !== false;
  return gestureHook;
}
// --- Experimental touch-sensitive Camera Control ---
// _UIDynamicButton's _positionDelta is a CGPoint and _isTouching is a BOOL
// (UIKitCore iOS 26 runtime headers). Only the Camera Control-specific
// recognizer is listened to. Never hook UIApplication.sendEvent:, synthesize
// HID events, or request a different scanning/deferral mode.
function sensorMode() { return String(pref("sensorMode") || "Off"); }
function resetSensor() {
  sensorEpoch++;
  sensorAccum = 0;
  volumeRemainder = 0;
  sensorQueued = false;
  sensorBackoff = 0;
  lastSensorRead = -Infinity;
  lastSensorTouch = -Infinity;
  lastSensorPosition = null;
}
function validPair(a) {
  return Array.isArray(a) && a.length >= 2 && Number.isFinite(a[0]) && Number.isFinite(a[1]);
}
function clamp(n, low, high) { return Math.max(low, Math.min(high, n)); }
function sensorButtons(value) {
  if (Array.isArray(value)) return value;
  if (has(value, "allObjects")) {
    const result = value.allObjects();
    return Array.isArray(result) ? result : [];
  }
  return [];
}
function sensorDelta(buttons) {
  // Scope is the native Camera Control recognizer; reject other object types.
  for (const button of sensorButtons(buttons).slice(0, 2)) {
    if (!button || String(button.class().description()) !== "_UIDynamicButton") continue;
    if (!has(button, "_positionDelta") || !has(button, "_isTouching") || !button.call("_isTouching")) continue;
    const delta = button.call("_positionDelta");
    const position = has(button, "_position") ? button.call("_position") : null;
    if (!validPair(delta)) continue;
    return { delta: [delta[0], delta[1]], position: validPair(position) ? [position[0], position[1]] : null };
  }
  return null;
}
function allowedSensor() {
  if (!on || !isUnlocked()) return false;
  const phone = shared("SBTelephonyManager", "sharedTelephonyManager");
  if (has(phone, "incomingCallExists") && phone.incomingCallExists()) return false;
  refreshFront();
  return frontKnown && frontID !== "com.apple.camera" && frontID !== "com.apple.cameraoverlayangel";
}
function scrollViewAt(win, point) {
  const Scroll = cls("UIScrollView");
  if (!Scroll || !has(win, "hitTest:withEvent:")) return false;
  let v = win.call("hitTest:withEvent:", point, null);
  // A bounded superview walk, not a global view enumeration.
  for (let i = 0; v && i < 12; i++) {
    if (has(v, "isKindOfClass:") && v.call("isKindOfClass:", Scroll) &&
        has(v, "isScrollEnabled") && v.isScrollEnabled() &&
        !v.isHidden() && v.alpha() > 0.05 &&
        has(v, "contentOffset") && has(v, "contentSize") &&
        has(v, "setContentOffset:animated:")) {
      const bounds = v.bounds(), content = v.contentSize(), offset = v.contentOffset();
      if (Array.isArray(bounds) && bounds.length >= 4 && bounds.every(Number.isFinite) &&
          validPair(content) && validPair(offset)) {
        let inset = has(v, "adjustedContentInset") ? v.adjustedContentInset() : [0,0,0,0];
        if (!Array.isArray(inset) || inset.length < 4 || !inset.every(Number.isFinite)) inset = [0,0,0,0];
        const minX = -inset[1], maxX = Math.max(minX, content[0] - bounds[2] + inset[3]);
        const minY = -inset[0], maxY = Math.max(minY, content[1] - bounds[3] + inset[2]);
        if (maxY - minY > 3 || maxX - minX > 3) return {v, offset, minX, maxX, minY, maxY};
      }
    }
    v = has(v, "superview") ? v.superview() : null;
  }
  return false;
}
function scrollSpringBoard(amount) {
  // JinSB's SpringBoard script cannot access the foreground app's UIKit
  // views. Limit scroll to Home Screen and other SpringBoard-owned UI.
  if (frontID && frontID !== "com.apple.springboard") {
    once("sensorApp", "Scroll is limited to SpringBoard views; foreground app is a separate process.");
    return false;
  }
  const sb = app();
  let scene = has(sb, "activeDisplayWindowScene") ? sb.activeDisplayWindowScene() : null;
  if (!scene && has(sb, "embeddedDisplayWindowScene")) scene = sb.embeddedDisplayWindowScene();
  if (!has(scene, "keyWindow")) return false;
  const win = scene.keyWindow();
  if (!win || !has(win, "bounds") || win.isHidden() || win.alpha() <= 0.05) return false;
  const b = win.bounds();
  if (!Array.isArray(b) || b.length < 4 || !b.every(Number.isFinite) || b[2] < 1 || b[3] < 1) return false;
  let target = null;
  for (const f of [[0.5, 0.5],[0.5, 0.68]]) {
    target = scrollViewAt(win, [b[0] + f[0]*b[2], b[1] + f[1]*b[3]]);
    if (target) break;
  }
  if (!target) {
    once("noScrollView", "No reachable SpringBoard scroll view at the center of the visible screen.");
    return false;
  }
  const {v, offset, minX, maxX, minY, maxY} = target;
  const y = maxY - minY > 3;
  const next = y ? [offset[0], clamp(offset[1] + amount, minY, maxY)] :
                   [clamp(offset[0] + amount, minX, maxX), offset[1]];
  if (next[0] !== offset[0] || next[1] !== offset[1]) {
    v.call("setContentOffset:animated:", next, false);
  }
  return true;
}
function flushSensor(epoch) {
  if (epoch !== sensorEpoch) return;
  sensorQueued = false;
  const movement = sensorAccum;
  sensorAccum = 0;
  try {
    const mode = sensorMode();
    if (!movement || !allowedSensor()) return;
    const speed = clamp(Number(pref("sensorSpeed")) || 100, 25, 200) / 100;
    if (mode === "Scroll (SpringBoard)") {
      const points = clamp(movement * 500 * speed, -120, 120);
      if (!scrollSpringBoard(points)) sensorBackoff = Date.now() + 500;
    } else if (mode === "Volume") {
      const sb = app(), volume = has(sb, "volumeControl") ? sb.volumeControl() : null;
      if (!has(volume, "changeVolumeByDelta:")) return;
      volumeRemainder += movement * speed * 3;
      const step = clamp(Math.trunc(volumeRemainder * 16), -2, 2) / 16;
      if (step) {
        volume.call("changeVolumeByDelta:", step);
        volumeRemainder = clamp(volumeRemainder - step, -0.25, 0.25);
      }
    }
  } catch (e) {
    sensorBackoff = Date.now() + 1000;
    once("sensorError", "Sensor action failed:", String(e));
  }
}
function observeSensor(buttons) {
  const mode = sensorMode();
  if (!on || mode === "Off") return;
  const now = Date.now();
  // Throttle BEFORE calling any native methods. Position differences recover
  // movement between samples instead of issuing a bridge call on every event.
  if (now - lastSensorRead < 50) return;
  lastSensorRead = now;
  const sample = sensorDelta(buttons);
  if (!sample) {
    lastSensorPosition = null;
    if (mode === "Diagnostics") once("sensorNoSample", "Camera Control change callback reached; no touching dynamic button sample.");
    return;
  }
  let movement = sample.delta;
  if (sample.position && lastSensorPosition && now - lastSensorTouch < 220)
    movement = [sample.position[0] - lastSensorPosition[0], sample.position[1] - lastSensorPosition[1]];
  // Reset baseline if a new swipe begins after a pause; use its own delta
  // instead of the jump from the previous finger location.
  lastSensorPosition = sample.position;
  lastSensorTouch = now;
  if (mode === "Diagnostics" || pref("diagnostics") === true) {
    if (now - lastSensorLog >= 120) {
      lastSensorLog = now;
      say("Sensor delta", sample.delta[0], sample.delta[1], "position", sample.position);
    }
  }
  if (mode === "Diagnostics" || now < sensorBackoff) return;
  // Default to the dominant axis; an explicit axis is also available if
  // the hardware reports a different orientation.
  const axis = String(pref("sensorAxis") || "Auto");
  let step = axis === "X" ? movement[0] : axis === "Y" ? movement[1] :
    (Math.abs(movement[0]) >= Math.abs(movement[1]) ? movement[0] : movement[1]);
  if (pref("sensorReverse") === true) step = -step;
  if (Math.abs(step) < 0.0001) return;
  sensorAccum = clamp(sensorAccum + clamp(step, -1, 1), -2, 2);
  // Coalesce all movement into one delayed update per 100ms; no repeating
  // timer, no retained native objects, no work during idle.
  if (!sensorQueued) {
    sensorQueued = true;
    const epoch = sensorEpoch;
    after(0.10, () => flushSensor(epoch));
  }
}
function configureSensor() {
  if (sensorMode() === "Off" || sensorHook) return;
  try {
    if (!available(FULL_PRESS, SENSOR_CHANGED, 4) ||
        !available("_UIDynamicButton", "_positionDelta") ||
        !available("_UIDynamicButton", "_isTouching")) {
      say("Sensor API unavailable; leave native Camera Control unchanged.");
      return;
    }
    sensorHook = hook(FULL_PRESS, SENSOR_CHANGED, (self, orig, buttons, event) => {
      // Capture the scalar movement while its native event is alive. The
      // original always runs exactly once, including in Camera.
      try { observeSensor(buttons); } catch (e) { once("sensorCallback", "Sensor sample error:", String(e)); }
      return orig();
    }) !== false;
    say(sensorHook ? "Sensor observer ready (experimental):" : "Sensor observer refused:", sensorMode());
  } catch (e) { say("Sensor setup failed:", String(e)); }
}
function configure() {
  const requested = String(pref("inputMethod") || "Automatic");
  const previous = backend;
  try {
    if (!frontHook && available("SpringBoard", "frontDisplayDidChange:")) {
      frontHook = hook("SpringBoard", "frontDisplayDidChange:", (self, orig, display) => {
        const result = orig();
        try { rememberDisplay(display); } catch (e) { frontKnown = false; }
        return result;
      }) !== false;
    }
    refreshFront();
    let selected = "";
    if (requested !== "Gesture Recognizer") {
      try { if (installNative()) selected = "native"; }
      catch (e) { once("nativeSetup", "Native input unavailable:", String(e)); }
    }
    if (!selected && installGesture()) selected = "gesture";
    if (selected !== previous) reset();
    backend = selected;
    if (backend) say("Ready", VERSION, "input:", backend, "action:", String(pref("action") || "Flashlight"));
    else say("No supported Camera Control input; stock Camera retained.");
  } catch (e) {
    backend = previous;
    say("Setup failed:", String(e));
  }
}
onSwitch(value => {
  on = !!value;
  reset();
  if (on && !backend) configure();
  if (on) configureSensor();
  say(on ? "Enabled" : "Disabled; stock Camera Control restored");
});
onPrefs(() => {
  reported.clear();
  generation++;
  resetSensor();
  configure();
  configureSensor();
  say("Settings updated:", String(pref("action") || "Flashlight"));
});
configure();
configureSensor();
