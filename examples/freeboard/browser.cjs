// Optional integration test. Run with Playwright and its Chromium installed.
// The private origin serves only this checkout. No app server is needed.
const assert = require('node:assert/strict');
const path = require('node:path');
const { chromium } = require('playwright');

async function check() {
  const browser = await chromium.launch({ args: ['--enable-unsafe-swiftshader'] });
  try {
    const page = await browser.newPage();
    const origin = 'https://freeboard.test/';
    const noise = [];
    let wallRequests = 0;
    page.on('pageerror', (e) => noise.push(e.message));
    page.on('console', (m) => {
      // SwiftShader reports its own readback even on the bare page.
      // Freeboard never calls readPixels. Keep every application message.
      if (
        m.type() === 'warning' && m.text().startsWith('[.WebGL-') &&
        m.text().includes('GL Driver Message') && m.text().includes('GPU stall due to ReadPixels')
      ) {
        return;
      }
      noise.push(m.text());
    });
    await page.route('**/*', (route) => {
      const url = new URL(route.request().url());
      if (url.origin !== origin.slice(0, -1)) {
        return route.abort();
      }
      if (url.pathname === '/freeboard/wall.js' || url.pathname === '/freeboard/outlet.js') {
        wallRequests++;
      }
      const name = url.pathname.endsWith('/') ? url.pathname + 'index.html' : url.pathname;
      return route.fulfill({ path: path.join(__dirname, '../../site', name) });
    });
    const visit = async (suffix) => {
      await page.goto(origin + 'freeboard/' + suffix);
      if (suffix) {
        await page.waitForFunction(() => globalThis.freeboard?.toys);
      }
    };
    await page.goto(origin);
    const pool = page.frame({ url: origin + 'freeboard/#figure' });
    assert.ok(pool);
    const canvas = pool.locator('canvas');
    assert.equal(await canvas.evaluate(() => typeof globalThis.freeboard), 'undefined');
    assert.equal(await pool.locator('#help').isVisible(), false);
    await canvas.press('ArrowDown');
    await pool.waitForFunction(() => document.querySelector('#hint').style.opacity === '0');
    await pool.locator('#reset').click();
    await pool.waitForFunction(() => document.querySelector('#hint').style.opacity === '1');
    await page.locator('#full').click();
    await page.waitForURL(origin + 'freeboard/');
    assert.ok(await page.locator('#help').isVisible());
    assert.equal(await page.evaluate(() => typeof globalThis.freeboard), 'undefined');
    assert.equal(wallRequests, 0);
    await visit('?experiment');
    assert.ok(await page.evaluate(() => freeboard.experiment === freeboard.toys));
    await visit('?toys&aa=0');
    assert.deepEqual(
      await page.evaluate(() => {
        const gl = document.querySelector('canvas').getContext('webgl2');
        const t = freeboard.toys, home = freeboard.pool;
        const litres = [0.75, 1.35, 1.75].map((delay) => {
          const trial = t.returnStroke(delay, 3.5);
          const lost = (1000 * trial.pool.escaped).toFixed(3);
          trial.close();
          return lost;
        });
        return [gl.getContextAttributes().antialias, gl.getError(), home === freeboard.pool, litres];
      }),
      [false, 0, true, ['0.000', '8.618', '0.000']],
    );
    await visit('?toys');
    assert.ok(wallRequests > 0);
    // The optical display is a console-only snapshot. Borrow it over a
    // paused player, replace it and put it away without ticking the water.
    assert.ok(
      await page.evaluate(() => {
        const f = freeboard, toys = f.toys;
        f.pause();
        const home = f.pool, tick = home.tick;
        const screen = () => document.querySelector('[data-bends]');
        if (screen()) {
          return false;
        }
        const b = toys.bends(), view = screen();
        const open = view.textContent.includes('0.4393') && !b.advance(1) && !f.advance(1);
        b.gap(0);
        const closed = view.textContent.includes('15.2194');
        const centre = b.at(0);
        const fixed = centre.coherent === b.gap(2.4).coherent;
        const next = toys.bends({ gap: 1 });
        const replaced = !view.isConnected && !b.active && !b.close() && screen() && b.read().x === 0;
        try {
          b.at(0.1);
          return false;
        } catch {
          if (next.read().x !== 0.02) {
            return false;
          }
        }
        const hoop = toys.hoop({ paused: true });
        return open && closed && fixed && replaced && !screen() && !next.active && hoop.close() &&
          f.pool === home && f.paused && home.tick === tick && !toys.current && !toys.lastError;
      }),
    );
    await page.evaluate(() => {
      freeboard.toys.bends();
    });
    await page.keyboard.press('Escape');
    assert.equal(await page.locator('[data-bends]').count(), 0);
    const result = await page.evaluate(() => {
      const f = freeboard, t = f.toys;
      const path = [
        [0, 0, 5, 4, true],
        [0, 0.32, 5, 1, false],
        [0, 1.35, 5, 1, true],
        [0, 1.67, 5, 4, false],
        [370, 3.1, 4, 3, true],
        [375, 3.2, 5, 2, false],
      ];
      const state = () => JSON.stringify([f.inspect(), f.marks, f.record, f.paused]);
      f.replay(path, 3.5);
      const uninterrupted = state();
      f.replay(path, 3);
      const home = f.pool, before = state();
      const h = t.hoop({ paused: true });
      const outside = home.runoff.count > 0 && h.pool.runoff.count === home.runoff.count &&
        h.pool.runoff.volume.buffer !== home.runoff.volume.buffer;
      const initial = h.specks();
      h.advance(0.3);
      const moved = h.specks();
      const drifting = moved.length > 0 && moved.some((p, i) => p.x !== initial[i].x || p.y !== initial[i].y);
      const parked = state(), trial = t.arrival(11), row = trial.history[11];
      const arrival = typeof t.arrival.clocks === 'function' &&
        t.current === h && trial.pool !== h.pool && state() === parked &&
        row.leftX < 0 && row.left === 0 && row.right > 0 && trial.history[12].left < 0;
      const strip = t.openStrip(), outlet = strip.station(5);
      const wall = strip.at(240).volume > 0.000188 && strip.at(190).q > 0.00136 &&
        Math.abs(outlet(190).flux - strip.at(190).q) < 1e-12 && strip.at(0).volume === 0 &&
        t.current === h && state() === parked;
      const [ordinary, corrected] = [t.Pool, t.OutletPool].map((Model) => {
        const pool = new Model();
        pool.h[0] = pool.crest + 0.2;
        pool.overtop(t.DT);
        return pool.escaped;
      });
      const corner = corrected > 0 && corrected < ordinary && t.current === h && state() === parked;
      const [one, two] = [t.crossing(), t.crossing(0.19)];
      const crossing = t.crossing.predict(one.speeds) < 0 && t.crossing.predict(two.speeds) > 0 &&
        t.current === h && state() === parked;
      const collision = t.stress(), pulse = t.stress.once();
      const halfway = collision.halfway.runs.at(-1);
      const stress = collision.slabs[0].transport === 0 && collision.profile[0].transport < 0 &&
        pulse.left < 0 && pulse.right > 0 && Math.abs(pulse.middle) < 1e-12 && pulse.afterMixing > 0 &&
        halfway.fixed.history[0].transport < 0 && halfway.local.history[0].transport > 0 &&
        collision.shifted.runs.at(-1).fixed.history[0].transport > 0 && t.current === h && state() === parked;
      const m = t.show(t.fork());
      const stale = !h.close() && !h.advance(0.1) && t.current === m;
      const inert = document.querySelector('canvas').inert;
      m.close();
      const restored = home === f.pool && state() === before && !document.querySelector('canvas').inert;
      f.advance(0.5);
      const continued = state() === uninterrupted;

      let cleanups = 0, samples = 0;
      const meter = t.open(({ pool, signal }) => {
        t.watchSpill(pool, () => {});
        signal.addEventListener('abort', () => {
          cleanups++;
        });
        return {
          afterStep() {
            samples++;
          },
          controls: { count: () => samples },
        };
      }, { paused: true });
      meter.advance(0.25);
      const counted = meter.count() === 30;
      const h2 = t.hoop({ paused: true });
      const replaced = cleanups === 1 && !meter.active && !meter.pool.packets && !meter.close();
      let invalid = false;
      try {
        t.hoop({ radius: 10 });
      } catch {
        invalid = t.current === h2;
      }
      const crash = t.open(() => ({
        beforeStep() {
          throw new Error('stop here');
        },
      }), { paused: true });
      let recovered = false;
      try {
        crash.advance(0.1);
      } catch (error) {
        recovered = error === crash.error && error.message === 'stop here' && !t.current && f.pool === home;
      }
      const again = t.replay(path, 3);
      again.close();
      return {
        outside,
        drifting,
        arrival,
        wall,
        corner,
        crossing,
        stress,
        inert,
        stale,
        restored,
        continued,
        counted,
        replaced,
        invalid,
        recovered,
        settled: state() === uninterrupted && !t.close(),
      };
    });
    for (const [name, passed] of Object.entries(result)) {
      assert.ok(passed, name);
    }

    assert.ok(
      await page.evaluate(async () => {
        const t = freeboard.toys;
        const h = t.hoop({ paused: true });
        const done = await h.advanceAsync(0.25);
        if (!done || h.read().ticks !== 30 || !h.paused) {
          return false;
        }
        const advancing = h.advanceAsync(60);
        await new Promise(requestAnimationFrame);
        const n = h.read().ticks;
        const next = t.hoop({ paused: true });
        const cancelled = !await advancing;
        await new Promise(requestAnimationFrame);
        return n > 30 && n < 7230 && cancelled && next.read().ticks === 0 && next.close();
      }),
    );

    await page.evaluate(() => {
      freeboard.toys.hoop();
    });
    await page.waitForFunction(() => freeboard.toys.current.read().ticks >= 3);
    await page.keyboard.press('l');
    assert.equal(await page.evaluate(() => freeboard.toys.current.read().mode), 'locked');
    await page.keyboard.press('f');
    await page.waitForFunction(() => freeboard.toys.current.read().omega !== 0);
    await page.keyboard.press('Escape');
    assert.ok(await page.evaluate(() => !freeboard.toys.current && freeboard.paused));
    await page.evaluate(() => {
      freeboard.toys.hoop({ paused: true });
    });
    await page.locator('#reset').click();
    assert.ok(await page.evaluate(() => !freeboard.toys.current && freeboard.pool.tick === 420));
    // A paused snapshot borrows the display and focus only.
    await page.locator('canvas').focus();
    await page.evaluate(() => {
      freeboard.toys.show(freeboard.toys.fork());
    });
    await page.waitForFunction(() => document.activeElement !== document.querySelector('canvas'));
    assert.ok(
      await page.evaluate(() => {
        const t = freeboard.toys, m = t.current;
        return !freeboard.advance(0.1) && m.active && m.close() &&
          freeboard.pool.tick === 420 && document.activeElement.tagName === 'CANVAS';
      }),
    );

    // A replacement must release borrowed DOM state. A malformed first
    // mesh must not displace the built-in hoop.
    assert.ok(
      await page.evaluate(() => {
        const t = freeboard.toys, title = document.title;
        function gauge({ signal }) {
          const old = document.title;
          document.title = 'Gauge';
          signal.addEventListener('abort', () => {
            document.title = old;
          });
        }
        t.open(gauge);
        t.open(gauge);
        t.close();
        const h = t.hoop({ paused: true });
        try {
          t.open(() => ({ mesh: () => [1, 2, 3] }));
          return false;
        } catch (error) {
          if (!(error instanceof TypeError)) {
            throw error;
          }
        }
        return document.title === title && h.active && h.close() && h.read().ticks === 0;
      }),
    );

    // Keyboard shortcuts leave editable fields alone. Paused key and
    // control changes repaint without advancing a tick.
    await page.evaluate(() => {
      freeboard.toys.open(({ signal }) => {
        const field = document.createElement('input');
        document.body.append(field);
        field.focus();
        signal.addEventListener('abort', () => field.remove());
        let n = 0, draws = 0;
        return {
          mesh() {
            draws++;
          },
          key() {
            n++;
            return true;
          },
          controls: {
            change() {
              n++;
            },
            stats: () => [n, draws],
          },
          readOnly: ['stats'],
        };
      }, { paused: true });
    });
    await page.keyboard.type('full power');
    await page.keyboard.press('Escape');
    assert.equal(await page.locator('input').inputValue(), 'full power');
    assert.deepEqual(await page.evaluate(() => freeboard.toys.current.stats()), [0, 1]);
    await page.locator('canvas').focus();
    await page.keyboard.press('f');
    await page.waitForFunction(() => freeboard.toys.current.stats()[1] === 2);
    await page.evaluate(() => freeboard.toys.current.change());
    await page.waitForFunction(() => freeboard.toys.current.stats()[1] === 3);
    assert.ok(
      await page.evaluate(() => {
        const t = freeboard.toys;
        t.close();
        const m = t.open(() => {
          const rows = [];
          return {
            afterStep(p) {
              rows.push(p.tick);
              if (rows.length === 2) {
                throw new Error('enough');
              }
            },
            controls: { samples: () => rows.slice() },
            readOnly: ['samples'],
          };
        }, { paused: true });
        try {
          m.advance(1);
          return false;
        } catch (error) {
          return !m.active && m.error === error && error.message === 'enough' && m.samples().length === 2;
        }
      }),
    );

    // A failing receiver on the original player detaches at first
    // delivery. Future frames and future toys must keep working.
    await page.evaluate(() => {
      const f = freeboard;
      f.replay(
        [[0, 0, 3, 4, true], [0, 0.32, 4, 1, false], [0, 0.95, 4, 1, true], [0, 1.27, 3, 4, false]],
        1.3,
      );
      f.toys.watchSpill(f.pool, () => {
        throw new Error('bad receiver');
      });
      f.pause(false);
    });
    await page.waitForFunction(() => freeboard.toys.lastError?.message === 'bad receiver');
    await page.waitForFunction(() => !freeboard.pool.packets && freeboard.pool.time > 4);
    await page.evaluate(() => {
      freeboard.toys.hoop();
    });
    await page.waitForFunction(() => freeboard.toys.current.read().ticks > 3);
    await page.evaluate(() => freeboard.toys.close());
    assert.equal(
      await page.evaluate(() => document.querySelector('canvas').getContext('webgl2').getError()),
      0,
    );
    assert.deepEqual(noise, []);
    console.log('Toy isolation, replay, cleanup, controls and quiet console passed');
  } finally {
    await browser.close();
  }
}
check().catch((error) => {
  console.error(error);
  process.exitCode = 1;
});
