// Loaded only in a developer session. The player owns a single clock,
// renderer and set of input handlers. Each toy gets its own simulation.
import * as kit from './toys.js';
import { World } from './runoff.js';
import { beadsToy } from './beads.js';

function copyFields(target, source) {
  for (const key of Object.keys(target)) {
    const value = target[key];
    if (ArrayBuffer.isView(value)) value.set(source[key]);
    else if (typeof value === 'object') copyFields(value, source[key]);
    else target[key] = source[key];
  }
}

function branch(source, preview) {
  if (!(source instanceof kit.Pool) || source.extra || (!preview && source.tickSeconds !== kit.DT)) {
    throw new TypeError('Choose a two-layer pool with the browser tick, or show a shorter-tick snapshot');
  }
  const world = new World(source.crest);
  // Keep the new world's outlet closure. A bare Pool has no outside
  // inventory. A World also owns live packets, ground and a drifting ring.
  const { out, ...water } = kit.fork(source);
  Object.assign(world, water);
  if (source.runoff) copyFields(world.runoff, source.runoff);
  return world;
}

export function workshop(host) {
  let current = null, changing = false, lastError = null;

  function close() {
    return current?.close() ?? false;
  }

  function open(setup, options = {}) {
    return install(setup, options, false);
  }

  function install(setup, { source = host.home().pool, paused = false }, preview) {
    if (changing) throw new Error('Already changing toys');
    if (typeof setup !== 'function' || typeof paused !== 'boolean') {
      throw new TypeError('Supply a toy setup function and a boolean paused option');
    }
    const pool = branch(source, preview);
    const run = host.create(pool, paused);
    run.preview = preview;
    const life = new AbortController();
    let error = null;
    const handle = {
      pool,
      get active() { return current === handle; },
      get paused() { return run.paused; },
      get error() { return error; },
      pause(value = true) {
        if (current !== handle || preview) return false;
        host.pause(value);
        return true;
      },
      advance(seconds) {
        if (current !== handle || preview) return false;
        host.advance(seconds);
        return true;
      },
      close() {
        if (current !== handle || changing) return false;
        changing = true;
        try {
          current = null;
          life.abort();
          host.swap(null);
        } finally {
          changing = false;
        }
        return true;
      },
    };
    run.fail = reason => {
      error = lastError = reason;
      handle.close();
    };
    // Build and validate the candidate before retiring an existing toy.
    changing = true;
    try {
      const hooks = setup({ pool, signal: life.signal }) ?? {};
      if (typeof hooks !== 'object' || hooks.then) throw new TypeError('Use synchronous toy hooks');
      for (const key of ['beforeStep', 'afterStep', 'mesh', 'key']) {
        if (key in hooks && typeof hooks[key] !== 'function') throw new TypeError('Invalid hook ' + key);
      }
      for (const [name, control] of Object.entries(hooks.controls ?? {})) {
        if (name in handle || typeof control !== 'function') throw new TypeError('Invalid control ' + name);
        handle[name] = (...args) => current === handle && control(...args);
      }
      run.hooks = hooks;
    } catch (e) {
      life.abort();
      throw e;
    } finally {
      changing = false;
    }
    close();
    current = Object.freeze(handle);
    lastError = null;
    try {
      host.swap(run);
    } catch (e) {
      run.fail(e);
      throw e;
    }
    return handle;
  }

  return Object.freeze({
    ...kit,
    get current() { return current; },
    get lastError() { return lastError; },
    open, close, replay: host.replay,
    fork: (source = host.visible().pool) => kit.fork(source),
    show: source => install(() => ({}), { source, paused: true }, true),
    hoop({ source, paused, ...options } = {}) {
      return open(({ pool }) => beadsToy(pool, options), { source, paused });
    },
  });
}
