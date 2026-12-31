# A wave you can visit out of order

Open [the sealed strip](https://protonk.github.io/a-pulso/freeboard/?strip).
The wave starts with still water, 8 cm high at the ladder wall and 8 cm
low at the other. Move the slider in either direction. The white tips
travel with the surface. At 1.63 seconds try **+10**. The surface speeds
up. The energy reading falls.

Use **Reset to 1.63 s** before trying **−10**. A push pauses the
motion at the displayed date. Seeking preserves earlier and later
interventions. A new push keeps all pushes up to and including its date
and replaces any later ones. The buttons change the speed of the first
depth mode at mid-pool by 10 mm/s. Their effect extends across the
strip. Ordinary finger contact has a different footprint.

In [the console workshop](https://protonk.github.io/a-pulso/freeboard/?toys)
make your own run. Times are seconds, velocities m/s and distances metres.

~~~js
const {stripRun, sealedStrip} = freeboard.toys
const run = stripRun()
const a = run.at(1.63)
const event = run.kick(1.63, 0.01)
const b = run.at(1.63)
console.table([a,b].map(p => ({
  surface: p.surface, first: p.velocity[0], energy: p.energy
})))
console.log(event.work, b.energy - a.energy)
console.log(run.at(4).tip(2.5), run.at(0.5).tip(2.5), run.events())
~~~

Undo that push at the very same date. Then try the two pushes in
the other order.

~~~js
run.kick(1.63, -0.01)
const reversed = stripRun()
reversed.kick(1.63, -0.01)
reversed.kick(1.63, 0.01)
console.table([run,reversed].map(r => {
  const {energy,supplied,removed} = r.at(1.63)
  return {energy,supplied,removed}
}))
~~~

Both restore the wave. The work records distinguish the two
histories. For signed works $a,b$ the positive work lost in recording
their sum is exactly the [signed overlap](../../APulso/SignedOverlap.lean)
of $a$ with $-b$. See `Water.StripContact.paired_work`. The totals
record interventions only. They leave viscous decay out.

The two launches below start with the same height, energy, surface speed,
half-depth averages and work for the same change to the first mode.
Give them the same wall. Does it matter which one was launched?

~~~js
const launches = [1,-1].map(s => sealedStrip({
  height: 0, velocity: [1.56, 0.6*s, s, -0.7*s, -0.9*s]
}))
console.table(launches.map(w => ({
  start: w.at(0).height, end: w.at(1).height, ...w.firstRim(1)
})))
~~~

The rims in this test are *levels* on sealed walls. No water leaves.
The amplitudes are chosen to make contact with a level visible. Scale
both velocities and freeboard down tenfold to repeat the same comparison
with small disturbances. The result concerns the linear equations.

## What returns

Let $x$ run across the $W=5$ metre width and $z$ downwards from the
resting surface to $H=1.12$. Use the linear hydrostatic equations
$u_t=-g\eta_x+\nu u_{zz}$ and
$\eta_t=-\partial_x\int_0^H u\,dz$. At the bed impose zero horizontal
velocity and at the surface zero shear. At both ends the normal velocity
vanishes. Take $k=\pi/W$ and $r=\nu(\pi/(2H))^2=0.09$ per second.

$$
\eta=A\cos(kx),\qquad
u=\sin(kx)\sum_{j=1,3,\ldots,2n-1} U_j\cos(j\pi z/(2H)).
$$

For each odd mode the mean is $b_j=2\sin(j\pi/2)/(j\pi)$ and the
mean square is $1/2$. Orthogonal projection of the pressure acceleration
therefore gives twice the mean. The projected equations and their
energy balance are

$$
A'=-Hk\sum b_j U_j,\qquad U_j'=2gk b_j A-rj^2 U_j,
$$

$$
E=\frac{gA^2}2+\frac H4\sum U_j^2,\qquad
E'=-\frac{Hr}2\sum j^2U_j^2.
$$

$E$ is twice the horizontally averaged energy per unit density in this
linear model. Both energy and signed work have units of m³/s². A change
$J$ in the first speed costs $(H/2)J(U_1+J/2)$. At the surface every
cosine equals one. The first speed can have the opposite sign to their
sum. The two-mode version uses a projection of pressure. Fitting the
averages again after a sweep, as the ordinary pool does, gives a different law.

The field returned by `at(time)` holds $A$ in `height` and the full
retained $U$ in `velocity`. To restart, keep **both**. Multiply the
height coefficient by $\cos(kx)$ for the rise and the speed readings by
$\sin(kx)$ for signed velocities. The depth argument of `atDepth`
is $z/H$. The signed integral of the surface amplitude is `travel`.
Between any two dates the change in $\log\tan(kx/2)$ of an interior
surface point is $k$ times the difference in these integrals. Both
walls are fixed. This is an actual trajectory of the separated velocity.
Changing the horizontal shape can spoil this formula.

## How to check a reading

[The browser](../../site/freeboard/sealed.js) uses $n=64$ by default.
Set $X=\sqrt{g} A$, $Y=\sqrt{H/2} U$, $c=\sqrt{2gH}k b$, $d_j=rj^2$.
In these coordinates $2E=X^2+\|Y\|^2$ and
$X'=-c\cdot Y$, $Y_j'=c_j X-d_j Y_j$. Call this generator $L$.
The roots of

$$
\lambda+\sum_j\frac{c_j^2}{\lambda+d_j}=0
$$

give right and left eigenvectors $(1,y)$ and $(1,-y)$ with
$y_j=c_j/(\lambda+d_j)$. Use the bilinear pairing before taking real
parts. The code seeks a conjugate pair and one real root between each
adjacent pair of poles. It checks the launch reconstruction and each
eigenvector residual. Near zero it instead evaluates the exponential
and its integral by powers of $tL$ directly. Neither calculation advances
a saved state by a time step.

For a differentiable approximation with error at launch $e$ and
a uniform bound $B$ on the norm of its differential equation residual,
the normalized error through time $t$ is at most $e+t B$. For a sum of
decaying exponentials, sum the magnitudes of the coefficients times
the norms of the corresponding eigenvector residuals to get such a
bound in exact arithmetic. Browser values for these checks are
floating-point diagnostics. The small-time polynomial is separate.

**More vertical modes.** Start all extra velocities at zero. Write
$R=\sqrt{2E(0)}$ and $C^2=8gH/W^2$. In any larger finite system
$|X|\le R$. Integrating an extra row gives
$|Y_j|\le RC/(rj^3)$. Its contribution to $X'$ is bounded by
$RC^2/(rj^4)$. The odd tails of $1/j^3$ and $1/j^4$ are bounded by
$1/(4(2n)^2)$ and $1/(6(2n)^3)$ respectively. Sum over the added rows
and apply the residual estimate to the retained ones. With

$$
D=\frac{t RC^2}{6r(2n)^3},\qquad F=\frac{RC}{4r(2n)^2},
$$

the error of the retained normalized vector is at most $D$. The
errors in elevation and surface speed are bounded by $D/\sqrt g$
and $(\sqrt n D+F)/\sqrt{H/2}$. Multiply the latter by $t$ for the
integral. The `tail` field gives these real-arithmetic comparisons.
For a scheduled list of kicks, superpose the responses and add the
bounds, charging each kick at most the full elapsed time. An extra
mode already moving at launch requires a separate allowance.

**First contact.** `firstRim(until, rim = 0.34)` compares both ends
of a single uninterrupted coast to the specified rise. At each interval
midpoint add the worst possible change to either end of the interval
and the depth truncation allowance. Use the energy inequality
$|A'|^2\le 4HE(0)\sum(kb_j)^2$ for the change. A strict gap
excludes the entire interval. Otherwise inspect the earlier half
first. `earliest` ends the excluded prefix. `by` is a witness of
contact or excess. After twelve subdivisions a possible touch without
a witness can leave the answer `unresolved`. The search uses floating
point. A level crossing says nothing about how much spills, or about
the subsequent motion of an opened pool.

### Independent checks

- [Water.Strip](../Water/Strip.lean) proves the exact finite flow,
  restart, uniqueness, energy, positivity under an energy cap and
  residual estimates. [StripDepth](../Water/StripDepth.lean) and
  [StripSpeed](../Water/StripSpeed.lean) prove the weight, sums,
  extra speeds and feedback bounds. [StripContact](../Water/StripContact.lean)
  treats work, a reciprocal rotor with a prescribed lever, and actual
  trajectories. Moving bead footprints change the coupling.
- [The integer check](certify-strip.mjs) constructs the rational
  generator in physical units. For $j=2i+1$, $k b_j=2(-1)^i/(5j)$.
  Scale the matrix at 1.63 s by $2^{-15}$, enclose its exponential
  by a degree-24 polynomial with directed error allowances, then square
  fifteen times. This encloses the 64-mode first speed between −12513
  and −12512 µm/s and the surface between 11157 and 11158 µm/s.
  The separate energy estimate in `Water.Strip.truncation`
  bounds the norm of the speed error by
  $\sqrt{4t g k^2 E(0)\sum_{j>127}b_j^2/d_j}<533$ µm/s over
  added odd modes at this date. Allow eight times that for the sum
  of the retained speed errors and another 107 µm/s for the omitted
  speeds. Both signs and the sign of the work survive.
- [The rational rim check](rim.py) uses the degree-128 polynomial
  of the eight-mode exponential. At one second the matrix infinity
  norm of the exponent is below 21. Bound the omitted series from
  term 129 by a geometric series. The derivative bound covers gaps
  between samples. Every longer list adds less than 1 mm of elevation
  error through one second. The sign and rim computations are
  independently executable checks outside Lean.
- [The quadratic control](strip-harmonic.mjs) transports six products
  of the first wave and uses their fitted normal stress to drive a
  second harmonic. Its initial momentum rate agrees with the
  [ordinary pool](../../site/freeboard/fluid.js) after accounting
  for the centred spatial difference. This control uses two modes at
  fixed resting depth. It omits feedback, layer exchange and the other
  nonlinear terms.

~~~sh
node examples/freeboard/sealed.mjs
node examples/freeboard/strip-contact.mjs
node examples/freeboard/strip-run.mjs
node examples/freeboard/certify-strip.mjs
python3 examples/freeboard/rim.py
node examples/freeboard/strip-harmonic.mjs
~~~
