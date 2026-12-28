// Loaded only in a developer session. The player owns a single clock,
// renderer and set of input handlers. Each toy gets its own simulation.
import * as kit from './toys.js';
import { World } from './runoff.js';
import { beadsToy } from './beads.js';
import { bendsToy } from './bends-screen.js';

function copyFields(target, source) {
  for (const key of Object.keys(target)) {
    const value = target[key];
    if (ArrayBuffer.isView(value)) {
      value.set(source[key]);
    } else if (typeof value === 'object') {
      copyFields(value, source[key]);
    } else {
      target[key] = source[key];
    }
  }
}

function branch(source, preview) {
  if (!(source instanceof kit.Pool) || source.extra || (!preview && source.tickSeconds !== kit.DT)) {
    throw new TypeError('Choose a two-layer pool with the browser tick, or show a shorter-tick snapshot');
  }
  const world = new World(source.crest);
  // Keep the new world's outlet closure. A bare Pool has no outside
  // inventory. A World also owns live packets, ground and a drifting ring.
  const water = kit.fork(source);
  delete water.out;
  Object.assign(world, water);
  if (source.runoff) {
    copyFields(world.runoff, source.runoff);
  }
  return world;
}

// Fail synchronously on async extensions. Never leave a rejected promise
// running unobserved in the animation loop.
function requireSync(value) {
  if (typeof value?.then === 'function') {
    const error = new TypeError('Toy hooks must be synchronous');
    Promise.resolve(value).catch((cause) => {
      error.cause = cause;
    });
    throw error;
  }
  return value;
}

export function workshop(host) {
  let current = null;
  let changingToy = false;
  let lastError = null;
  const poolSignals = new WeakMap();

  function close() {
    return current?.close() ?? false;
  }

  function open(setup, options = {}) {
    return install(setup, options, 'extension');
  }

  function install(setup, { source = host.home().pool, paused = false, ...unknown }, kind) {
    const preview = kind === 'snapshot' || kind === 'bends';
    if (changingToy) {
      throw new Error('Already changing toys');
    }
    if (Object.keys(unknown).length) {
      throw new TypeError('Unknown toy option ' + Object.keys(unknown)[0]);
    }
    if (typeof setup !== 'function' || typeof paused !== 'boolean') {
      throw new TypeError('Supply a toy setup function and a boolean paused option');
    }
    const pool = branch(source, preview);
    const run = host.create(pool, paused);
    run.preview = preview;
    run.kind = kind;
    const lifetime = new AbortController();
    poolSignals.set(pool, lifetime.signal);
    lifetime.signal.addEventListener('abort', () => poolSignals.delete(pool), { once: true });
    let error = null;
    const handle = {
      get active() {
        return current === handle;
      },
      get paused() {
        return run.paused;
      },
      get error() {
        return error;
      },
      pause(value = true) {
        if (current !== handle || preview) {
          return false;
        }
        host.pause(value);
        return true;
      },
      advance(seconds) {
        if (current !== handle || preview) {
          return false;
        }
        return host.advance(seconds);
      },
      advanceAsync(seconds) {
        if (current !== handle || preview) {
          return Promise.resolve(false);
        }
        return host.advanceAsync(seconds);
      },
      close() {
        if (current !== handle || changingToy) {
          return false;
        }
        changingToy = true;
        try {
          current = null;
          lifetime.abort();
          host.swap(null);
        } finally {
          changingToy = false;
        }
        return true;
      },
    };
    // Avoid serializing the entire grid and packet bank with the handle.
    Object.defineProperty(handle, 'pool', { value: pool });
    run.fail = (reason) => {
      error = reason;
      lastError = reason;
      handle.close();
    };
    // Two extensions may borrow the same page state. Release it before
    // the next setup reads it. Built-ins use only private data, so we
    // can preflight their replacements without losing a working toy.
    if (kind === 'extension' && host.visible().kind === 'extension') {
      close();
    }
    let initialMesh;
    changingToy = true;
    try {
      const hooks = requireSync(setup({ pool, signal: lifetime.signal })) ?? {};
      if (typeof hooks !== 'object') {
        throw new TypeError('Expected toy hooks');
      }
      run.hooks = wrapHooks(hooks);
      if ('drifters' in hooks) {
        if (!Array.isArray(hooks.drifters)) {
          throw new TypeError('Supply a list of points to follow on the surface');
        }
        run.traces.drifters = hooks.drifters;
      }
      attachControls(hooks);
      initialMesh = host.geometry(run);
    } catch (e) {
      lifetime.abort();
      throw e;
    } finally {
      changingToy = false;
    }
    close();
    current = Object.freeze(handle);
    try {
      host.swap(run, initialMesh);
    } catch (e) {
      run.fail(e);
      throw e;
    }
    return handle;

    function wrapHooks(hooks) {
      const callbacks = {};
      for (const key of ['beforeStep', 'afterStep', 'mesh', 'key']) {
        if (!(key in hooks)) {
          continue;
        }
        if (typeof hooks[key] !== 'function') {
          throw new TypeError('Invalid hook ' + key);
        }
        callbacks[key] = (arg) => requireSync(hooks[key](arg));
      }
      return callbacks;
    }

    function attachControls(hooks) {
      const readOnly = new Set(hooks.readOnly);
      for (const [name, control] of Object.entries(hooks.controls ?? {})) {
        if (name in handle || typeof control !== 'function') {
          throw new TypeError('Invalid control ' + name);
        }
        const isReadOnly = readOnly.delete(name);
        handle[name] = (...args) => {
          if (!isReadOnly && current !== handle) {
            throw new Error('Toy is closed. Only controls marked readOnly are available');
          }
          if (!isReadOnly) {
            run.needsDraw = true;
          }
          return requireSync(control(...args));
        };
      }
      if (readOnly.size) {
        throw new TypeError('Unknown readOnly control');
      }
    }
  }

  // A developer can attach an observer to the original player too.
  // Detach a failing receiver there, leaving the accepted tick intact.
  function watchSpill(world, receive, options) {
    if (typeof receive !== 'function') {
      throw new TypeError('Supply a spill receiver');
    }
    const signal = poolSignals.get(world);
    const disconnect = kit.watchSpill(world, (row) => {
      try {
        requireSync(receive(row));
      } catch (e) {
        stop();
        if (world !== host.home().pool) {
          throw e;
        }
        lastError = e;
      }
    }, options);
    function stop() {
      signal?.removeEventListener('abort', stop);
      disconnect();
    }
    signal?.addEventListener('abort', stop, { once: true });
    return stop;
  }

  return Object.freeze({
    ...kit,
    watchSpill,
    beadsToy,
    get current() {
      return current;
    },
    get lastError() {
      return lastError;
    },
    open,
    close,
    replay: host.replay,
    // Both strokes are known at tick zero. Change only the date of the
    // return, measured from the start of the first stroke.
    returnStroke(delay = 1.35, seconds) {
      const [x, y, end, dt] = kit.strokes.A;
      if (!Number.isFinite(delay) || delay < dt) {
        throw new RangeError('Return after the first stroke ends');
      }
      return host.replay([
        [0, 0, x, y, true],
        [0, dt, x, end, false],
        [0, delay, x, end, true],
        [0, delay + dt, x, y, false],
      ], seconds);
    },
    fork: (source = host.visible().pool) => kit.fork(source),
    show: (source) => install(() => ({}), { source, paused: true }, 'snapshot'),
    bends(options) {
      return install(({ signal }) => bendsToy(options, signal), { paused: true }, 'bends');
    },
    hoop({ source, paused, ...options } = {}) {
      return install(() => beadsToy(options), { source, paused }, 'hoop');
    },
  });
}
