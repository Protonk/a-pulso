# Use A pulso in your own work

At the red bead in [§2.2](../paper/A-PULSO.md#22-what-starts-the-hoop),
the surface runs backward. Release the brake and the hoop turns forward.
The hoop feels a weighted average of the two layers. Which reading
would you use to move a speck on the surface?

## Take the calculation

Copy [motion.js](../site/motion.js) and the [MIT licence](../LICENSE)
together. The module has no imports. In a JavaScript module beside it,
try the rounded velocities from the [homepage](https://protonk.github.io/a-pulso/#reuse)
in metres per second.

```js
import { contactBlend, surfaceVelocity, tilt } from './motion.js';

const upper = 0.036, lower = 0.424;
const mean = (upper + lower) / 2;
const contrast = (upper - lower) / 2;

console.log(surfaceVelocity(mean, contrast)); // about −0.28 m/s
console.log(contactBlend(tilt, mean, contrast)); // about +0.15 m/s
```

The second reading is for one bead. The whole hoop responds to all
eight. Run `node examples/freeboard/hoop.mjs` from the repository root
to [repeat the release](freeboard/hoop.mjs) with unrounded readings.

## Change the profile

How much of the answer comes from fitting two cosines to the water?
In Lean, `import Water.Surface` and check
[`Water.Surface.return_iff`](Water/Surface.lean). It gives the exact
condition for a reversal. [Add a third cosine](Water/README.md#which-way-does-the-top-go)
and the same two averages can give opposite surface currents.

For an independent experiment, [give the column more layers](../waterworks/DEPTH.md).
The OCaml calculation starts with zero mean current in every quarter.
Wait a quarter second and compare what two different contacts feel.

```sh
cd waterworks
dune exec ./depth.exe
```

[Freeboard](freeboard/) · [Waterworks](../waterworks/) · [Proof guide](../paper/) · [Statements in paper order](../paper/Check.lean)
