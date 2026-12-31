# A throw into the corner

Does a smaller discharge at the same reflected depth still give less
water over the rim when each release changes the next sweep? In the
[console workshop](https://protonk.github.io/a-pulso/freeboard/?toys)
throw water towards the near right corner in two private pools.

~~~js
const { Pool, OutletPool } = freeboard.toys;
for (const Model of [Pool, OutletPool]) {
  const pool = new Model();
  pool.hand.feed(0, 6.8, 1.8, true);
  pool.hand.feed(0.45, 9.5, 4.5);
  for (let i = 0; i < 180; i++) {
    pool.step();
  }
  console.log(Model.name, 1000 * pool.escaped);
}
~~~

Read litres over the rim by 1.5 s. Both pools count departures.
Neither follows flights or landings. Keep stepping the [OutletPool](../../site/freeboard/outlet.js)
itself to continue the experiment. The workshop's fork and live display
branches use the ordinary outlet.

## One accepted pair of sweeps

Read the depth $h$ after reflection. With crest $C=1.46$ m, write
$H=h-C$. A face at or below the crest stays closed. Above the crest
the ordinary [Pool](../../site/freeboard/fluid.js) uses $H$ directly.
The experiment freezes $c=\sqrt{gh}$ at this depth and takes just the
immediate response from [the strip](wall.md). Solve anew for the
discharge $q$ per metre and corrected head $H_*$,

$$
H_*=H-q/c,\qquad q=\sqrt{8g/27}\,[H_*]_+^{3/2}.
$$

The reflected depth stands in for the level before this release.
Adding another incoming momentum term would count the approach twice.
The pool retains its own transport, pressure, mixing and contacts.
The strip's delayed response stays in the strip. We have no derivation
of this local prescription from the full two-layer equations.

For a separate uniform-layer comparison, solve for $C<z<h$ at fixed
incident value $2\sqrt{gh}=2\sqrt{gz}+q(z)/z$, where
$q(z)=\sqrt{8g/27}\,(z-C)^{3/2}$. The right side increases with $z$.
At $z=C+H_*$ this condition would allow only
$2z\sqrt g(\sqrt h-\sqrt z)<\sqrt{gh}(h-z)$.
The uniform solution therefore gives a smaller discharge. At 20 cm
excess the three requests in m²/s are 0.152490 ordinary, 0.119824
corrected and 0.119483 uniform. This comparison fixes one column.

Each corrected face sends water at normal speed $\sqrt{2gH_*/3}$
and the tangential speed of the upper half. At a corner both faces
use the same request independently. They share a single depth budget
$\min(H,h/2)$ equally. A cap limits the emitted volume, leaving the
requested speed unchanged. If the two faces together lose depth $d$,
subtract both outgoing momentum vectors from the upper half, then
refill it once with depth $d/2$ at the lower half's velocity.

## Move the contacts while the wall is wet

Run `node examples/freeboard/outlet.mjs` for 120 and 240 Hz. Add
`--refine` for 480 and 960 Hz on the same spatial grid.
In the second trial the hand
moves again from $(9.5,4.5)$ to $(8.1,4.7)$ between 0.70 and 0.95 s.
Couple a [hoop](../../site/freeboard/hoop.js) centred at $(7.9,2.9)$
with the default drive before each tick starting at 0.50 s. Free its
shaft at 0.75 s. Both the driven and free phases see discharge.

| After the throw | Ticks/s | Ordinary (L) | Corrected (L) |
| --- | ---: | ---: | ---: |
| Hands off | 120 | 15.939 | 13.768 |
| Hands off | 240 | 11.780 | 10.312 |
| Hands off | 480 | 10.090 | 8.885 |
| Hands off | 960 | 9.325 | 8.235 |
| Hand and hoop | 120 | 2.811 | 2.532 |
| Hand and hoop | 240 | 1.413 | 1.288 |
| Hand and hoop | 480 | 0.974 | 0.893 |
| Hand and hoop | 960 | 0.801 | 0.736 |

The corrected pool spills less at each rate. In the moving trial even
the change from 480 to 960 Hz exceeds the difference between outlets.
With hands off the ordering of these two effects reverses at that
last refinement. On the 120 Hz moving trial,
104 ticks subdivide to respect the Courant limit. The same commands
act on different currents. By 1.5 s the free angular speeds differ by
about $0.000024$ rad/s.

The [check](outlet.mjs) follows both momentum components in each half
across every release, including the two faces at the corner. It records
the change in pool energy during discharge separately from hand work
and the exchange of work and angular momentum with the hoop. None of
these throws reaches the cap. A separate outlet call forces it.
