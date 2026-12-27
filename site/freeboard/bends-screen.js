import { makeBends } from './bends.js';

// The three exposures share one brightness scale. The detector reads
// the fields themselves, even between the samples used for the picture.
function exposure(samples, channel) {
  const colours = samples.map((sample) => {
    const light = 12 + 85 * (1 - Math.exp(-sample[channel] / 7));
    return `hsl(194 80% ${light}%)`;
  });
  return `linear-gradient(to right, ${colours.join(',')})`;
}

export function bendsToy(options, signal) {
  const bends = makeBends(options);
  const screen = document.createElement('figure');
  screen.dataset.bends = '';
  screen.style.cssText = `
    position:fixed; inset:0; margin:0; background:#f6f3e9; display:grid; place-items:center;
    padding:calc(var(--pad) + 46px) var(--pad) min(3vh,var(--pad)); overflow:auto`;
  screen.innerHTML = `
    <div style="width:min(100%, 48rem); font-variant-numeric:tabular-nums">
      <svg viewBox="-5.4 -2.3 10.8 4.6" aria-label="Two bends and the masked straight run"
           style="display:block; margin:auto; height:clamp(30px,15vh,112px); max-width:100%">
        <line stroke="currentColor" stroke-width=".07" stroke-dasharray=".12 .12"/>
        <path fill="none" stroke="#008bb4" stroke-width=".14"/>
      </svg>
      <figcaption style="display:flex; justify-content:space-between; margin:min(2vh,1em) 0">
        <span></span><span></span>
      </figcaption>
    </div>`;
  const caption = screen.querySelector('figcaption');
  const strips = new Map();
  const channels = { left: 'Left aperture', right: 'Right aperture', coherent: 'Together' };
  for (const [channel, title] of Object.entries(channels)) {
    const row = document.createElement('div');
    row.style.cssText = 'display:flex; justify-content:space-between';
    const value = document.createElement('span');
    row.append(title, value);
    const image = document.createElement('div');
    image.style.cssText = 'position:relative; height:clamp(14px,8vh,72px); margin:0.4em 0 min(2vh,1em)';
    const detector = document.createElement('div');
    detector.style.cssText = `
      position:absolute; inset:-3px auto; left:var(--detector); width:2px; transform:translateX(-1px);
      background:#ff7145; box-shadow:0 0 0 1px #18426270`;
    image.append(detector);
    caption.parentNode.append(row, image);
    strips.set(channel, { image, value });
  }

  function point(sample) {
    screen.style.setProperty('--detector', `${50 + 250 * sample.x}%`);
    caption.lastElementChild.textContent = `x = ${+sample.x.toPrecision(5)}`;
    for (const [channel, strip] of strips) {
      strip.value.textContent = sample[channel].toFixed(4);
    }
    return sample;
  }

  function show(sample) {
    const g = sample.gap / 2;
    const run = screen.querySelector('line');
    run.setAttribute('x1', -g);
    run.setAttribute('x2', g);
    screen.querySelector('path').setAttribute('d', `M${-g} 0a1 1 0 0 1 0-2 M${g} 0a1 1 0 0 1 0 2`);
    caption.firstElementChild.textContent = `Gap ${+sample.gap.toPrecision(5)} R`;
    const samples = bends.scan();
    for (const [channel, strip] of strips) {
      strip.image.style.backgroundImage = exposure(samples, channel);
    }
    return point(sample);
  }

  show(bends.read());
  document.querySelector('#figure').before(screen);
  signal.addEventListener('abort', () => screen.remove(), { once: true });
  return {
    readOnly: ['read', 'scan'],
    controls: {
      read: bends.read,
      scan: bends.scan,
      gap: (value) => show(bends.gap(value)),
      at: (value) => point(bends.at(value)),
    },
  };
}
