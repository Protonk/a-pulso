// Optional integration test. Run with Playwright and its Chromium installed.
// The private origin serves only this checkout. No app server is needed.
const assert = require('node:assert/strict');
const path = require('node:path');
const { chromium } = require('playwright');

async function check() {
  const browser = await chromium.launch({ args: ['--enable-unsafe-swiftshader'] });
  try {
    const page = await browser.newPage();
    const origin = 'https://freeboard.test/a-pulso/';
    const noise = [];
    let scripts = 0;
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
      if (!url.href.startsWith(origin)) {
        return route.abort();
      }
      if (url.pathname.endsWith('.js')) {
        scripts++;
      }
      const file = url.pathname.slice(new URL(origin).pathname.length);
      const name = url.pathname.endsWith('/') ? file + 'index.html' : file;
      return route.fulfill({ path: path.join(__dirname, '../../site', name) });
    });
    await page.goto(origin);
    const pool = page.frame({ url: origin + 'freeboard/#figure' });
    assert.ok(pool);
    await pool.evaluate(async () => void await import('./play.js'));
    const canvas = pool.locator('canvas');
    assert.equal(await canvas.evaluate(() => typeof globalThis.freeboard), 'undefined');
    assert.equal(await pool.locator('#help').isVisible(), false);
    await canvas.press('ArrowDown');
    await pool.waitForFunction(() => document.querySelector('#hint').style.opacity === '0');
    await pool.locator('#reset').click();
    await pool.waitForFunction(() => document.querySelector('#hint').style.opacity === '1');
    await page.locator('#full').click();
    await page.waitForURL(origin + 'freeboard/');
    await page.evaluate(async () => void await import('./play.js'));
    assert.ok(await page.locator('#help').isVisible());
    assert.equal(await page.evaluate(() => typeof globalThis.freeboard), 'undefined');

    // A real pointer stroke must reach the solver in the full window.
    await page.mouse.move(580, 320);
    await page.mouse.down();
    await page.mouse.move(740, 320, { steps: 6 });
    await page.mouse.up();
    await page.waitForFunction(() => document.querySelector('#hint').style.opacity === '0');
    await page.locator('#reset').click();
    await page.waitForFunction(() => document.querySelector('#hint').style.opacity === '1');

    // The display borrows a snapshot without advancing the live player.
    await page.locator('canvas').focus();
    assert.ok(
      await page.evaluate(async () => {
        const { showSnapshot } = await import('./play.js');
        const { DT, Pool } = await import('./fluid.js');
        const { World } = await import('./runoff.js');
        const canvas = document.querySelector('canvas');
        const next = () => new Promise(requestAnimationFrame);
        const step = World.prototype.step;
        let ticks = 0;
        World.prototype.step = function (...args) {
          ticks++;
          return step.apply(this, args);
        };
        try {
          const water = new Pool(undefined, DT / 2);
          const first = showSnapshot(water);
          const second = showSnapshot(new World());
          await next();
          await next();
          if (ticks || !canvas.inert || first.close() || !second.close()) {
            return false;
          }
          await next();
          await next();
          return ticks > 0 && !canvas.inert && document.activeElement === canvas &&
            canvas.getContext('webgl2').getError() === 0;
        } finally {
          World.prototype.step = step;
        }
      }),
    );

    await page.goto(origin + 'freeboard/?aa=0');
    assert.equal(
      await page.evaluate(async () => {
        await import('./play.js');
        return document.querySelector('canvas').getContext('webgl2').getContextAttributes().antialias;
      }),
      false,
    );

    // Historical links keep their exact query in the local lab instructions.
    const before = scripts;
    for (const query of ['?toys&aa=0', '?experiment', '?dev', '?strip']) {
      await page.goto(origin + 'freeboard/' + query);
      assert.ok(await page.locator('#archive').isVisible());
      assert.ok(!await page.locator('canvas').isVisible());
      assert.equal(
        await page.locator('#local').getAttribute('href'),
        'http://127.0.0.1:8000/freeboard/' + query,
      );
      assert.match(
        await page.locator('#archive a[href$=".zip"]').getAttribute('href'),
        /\/archive\/[a-f0-9]{40}\.zip$/,
      );
    }
    assert.equal(scripts, before);
    await page.getByRole('link', { name: 'Play Freeboard' }).click();
    await page.waitForURL(origin + 'freeboard/');
    assert.ok(await page.locator('canvas').isVisible());
    assert.deepEqual(noise, []);
    console.log('Freeboard input, figure, reset, preview and archived routes passed');
  } finally {
    await browser.close();
  }
}
check().catch((error) => {
  console.error(error);
  process.exitCode = 1;
});
