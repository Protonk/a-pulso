import assert from 'node:assert/strict';
import { NX, NY } from '../../site/freeboard/fluid.js';
import { firstSpill } from './history.js';
import { paths } from './path.js';
import { prepareSeries } from './series.js';

Deno.test('one positive twelve-switch path from each order-twelve address', () => {
  const history = firstSpill(), routes = paths(history);
  const order = prepareSeries(history).sparse()[12];
  const starts = [];
  for (const [address, value] of order.entries()) {
    if (value > 0) {
      starts.push(address);
    }
  }
  assert.equal(routes.length, 8);
  assert.deepStrictEqual(routes.map((route) => route.start), starts);
  for (const { start, steps, face, fraction } of routes) {
    assert.ok(start < NX * NY);
    assert.equal(steps.length, 16);
    assert.equal(steps[3].to, 11901);
    assert.equal(steps.filter(({ via, to }) => via !== to).length, 12);
    assert.equal(steps.at(-1).to, 12479);
    assert.equal(face, 256);
    assert.ok(fraction > 0 && fraction < order[start]);
  }
});

Deno.test('removing one switch breaks these paths while other order-twelve terms survive', () => {
  const history = firstSpill();
  history[14].exchange[12479] = 0;
  assert.throws(() => paths(history), /exchange 14/);
  assert.ok(prepareSeries(history).sparse()[12][11515] > 0);
});

Deno.test('the path needs every face move, wait and selected send', () => {
  const history = firstSpill();
  history.at(-1).exits[0].selected = 0;
  assert.throws(() => paths(history), /send/);
  history[6].face[12094] = 1;
  assert.throws(() => paths(history), /sweep 6/);
  history[0].face[11515] = 0;
  assert.throws(() => paths(history), /sweep 0/);
});
