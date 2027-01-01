# What would a periodic breakdown make the rows do?

Start from rest. Ask for the forced velocity at $0.99$, then at
$0.999$, then at $1$. Suppose we have the fields in OpenAI's
[periodic candidate](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean#L24-L49)
at viscosity $(2\pi)^{-2}$. The first two requests succeed. The third
returns `none`. Every later request fails too.

[UnitPeriod.breakdown](../APulso/UnitBreakdown.lean) proves this
implication in Lean. It also predicts a measurable loss on finite lists
of Fourier modes before time one. The existence of the fields is an
external input. If the construction stands, the universal forced claim
in [the proposed abstract](../paper/BRASS-RING.md) is false.

## Keep the clock

Set $c=2\pi$. Write $U,P,F$ for the unit-period fields. At position
$x=cX$ use
$$
 V(t,x)=cU(t,X),\qquad Q(t,x)=c^2P(t,X),\qquad f(t,x)=cF(t,X).
$$
With the chosen viscosity [the transformed equation](../APulso/UnitPeriod.lean)
has viscosity one and the same time variable. The support assumption
makes the normal velocity vanish on one face in each direction.
[Averaging over a face](../APulso/InteriorMean.lean) removes all modes
with a tangential frequency. Incompressibility kills the normal component
of the remaining nonzero modes. This leaves the mean velocity zero.

[Fourier inversion](../APulso/PeriodicSynthesis.lean) recovers the
fields pointwise. [Extract momentum](../APulso/ProjectMomentum.lean)
before dropping the pressure gradient and projecting the force.
The equations are required only for $0<t<1$. On every shorter closed
interval continuity supplies the right derivative at zero.
[PhysicalFlow.run](../APulso/PhysicalRun.lean) gives one path on all
those intervals. The zero mode of momentum gives zero mean force,
by continuity even at $1$. The projected force is smooth through $1$.

A [joining arc](../APulso/PeriodicBreakdown.lean) would bound the speed
at every point on every shorter interval. The candidate has unbounded
speed. This argument uses neither a velocity at $1$ nor the separate
nonexistence assertion in the external theorem.

The switch-off question is still separate. If the projected force
already vanishes throughout $[r,1)$, [Run.quiet_tail](../APulso/CoastCutoff.lean)
gives a positive constant-one test at $r$, $G(u(r))=0$ and an exact
unforced lifetime of $1-r$. Compact time support alone leaves open
whether the force is off on any such interval.

## What can survive erasure?

Write $\tau=T-t$, $\rho=\sqrt{\tau}$ and fix an attained $r<T$.
As in [§1.42.17](../paper/A-PULSO.md#14217-how-much-of-the-hand-must-stay-together),
count a row only if it received **net** nonlinear work since $r$ and
has more energy now than at $r$. If both nonlinear work and the energy
derivative are negative now, take the smaller magnitude $m_p(r,t)$.
In all other cases set $m_p=0$.

Choose any $L\ge0$. On failure to join there are arbitrarily late
$t$ and a finite list $A$ at each such $t$ with
$$
 \rho\sum_{p\in A\setminus H}m_p(r,t)\ \ge\ \frac{1}{262144000}
 \qquad\text{whenever}\quad \#H\le\lfloor L/\rho\rfloor .
$$
Choose the list **before** erasing. Even the largest entries can go.
The dates may depend on $r$ and $L$.

Can we put away all the names? A [hand calculation with six faces](six-faces.md)
tests joining by averaging velocity differences from the centre of
a shrinking cube to its boundary. The cube can face any fixed direction.

Two further tests use the [squared slope](../APulso/SpatialSlope.lean)
$Y=\sum_p |p|^2|u_p|^2$, the spatial average of $|\nabla V|^2$.

* If $\rho Y\ge c_0>0$ throughout a final interval,
  [the bound](../APulso/CutLarge.lean) becomes $c_0/32000$.
  If $\rho Y\to\infty$, the scaled sum has infinite upper limit even
  after deleting a changing list $H(t)$ with $\rho\#H(t)$ bounded.
* The [terminal energy gap](../APulso/TerminalMass.lean) $D$ is the
  limiting energy minus the energy of the limiting rows. Even a
  [recurring bound](../APulso/CutGap.lean) on $\tau^2Y^3$ gives $D=0$.
  In a frequency cube of radius $N$ the terminal peak costs at most
  $(C_\delta+\delta N^3)\tau$. Outside it the cost is at most
  $Y/(N+1)^2$. Taking $N=\lfloor\sqrt{Y/\varepsilon}\rfloor$ makes
  the latter small and keeps $\tau N^3$ bounded. We can make $\delta$
  as small as needed. Conversely $D>0$ forces $\rho Y\to\infty$.

In particular a run with $0<c_0\le\rho Y\le C$ near $T$ would miss
$T$ with **zero gap**. The lower bound rules out a join and the upper
bound accounts for all the energy. This is the scale of the written
$H^1$ estimate in [Alpöge and Buckmaster, Theorem 1.1 (1.7)](https://github.com/tristanbuckmaster/navier-stokes/blob/04d6f97e4a3092e2ab0f210a319eb97b551068ee/paper/finite-time-blow-up-navier-stokes.pdf#page=3).
Applying this test requires the rate as well as a verified run.
On every miss we can [count pairs giving together](tally.md) and
[make each pair earn its credit twice](two-tallies.md). Arbitrarily
many of the same rows receive and grow on one interval, then give
and shrink on another. [Trace their transfers](transporters.md) back
to earlier receipts by all three participants, including the transporter.
We can [repeat the test on all nine branches](thirteen.md) and retire
every named input before taking the next sample.
The same rows can [pay for their entire later net export](relative-rates.md)
with earlier receipts, even when the two sides divide the rows into
different groups.
[Who paid the suppliers?](fixed-suppliers.md) We can even
[mark an earlier date](passage.md) before choosing which of those
suppliers to inspect.

With the upper bound we can also ask for
[quantitative durations and counts](receipts.md) on the list in (155).

## A stronger test on the forced swirl

Here is the extra input to [Exterior.matched_limsup](../APulso/ExteriorLoss.lean).
On $a\rho\le x\le 3a\rho/2$, $0\le z\le b\rho$, read the first velocity
component on just two faces, $y=0$ and $y=a\rho/2$. Suppose eventually
on both faces, with $r^2=x^2+y^2$,
$$
 V_1=-y(r^2)^{-1-h}H(\tau/r^2),\qquad
 a,b,h>0,\qquad H\ge m>0\text{ on }[0,1/a^2].
$$
The difference across the faces has magnitude at least $M(t)/\rho$
with $M(t)=(a/2)(4a^2)^{-1-h}m\tau^{-h}$.
[Integrating along the intervening segments](../APulso/FaceSlope.lean)
and applying Cauchy–Schwarz gives
[$\rho Y\ge bM(t)^2/(2\pi)^3$](../APulso/FaceLoss.lean).
This diverges. The infinite upper limit after erasure follows.
The value of $D$ is still open in this test.

**Identification by hand.** For the specific construction, use
[the rescaling and periodization in (10.22) and Corollary 10.6](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=124).
At our viscosity the central copy in paper units is
$\mu v(1-\sigma,\mu x,\mu y,\mu z)$ with $\mu=\lambda$ fixed and
$\sigma=\mu^2\tau$. Both cutoffs are one near the origin at late
dates, and the other copies miss the faces. In the
[variables of (3.2)](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=7)
we have $q\ge\sigma$ and $|\eta|\le b\sigma^h$, so eventually
$q=\sigma/(1-\eta^2)\le 2\sigma$. Choose $a$ so large that
$X=(\mu r)^2/(2q)\ge a^2/4>X_{\rm ext}$.
The [exact exterior field (3.5)](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=15)
then gives the displayed component with $H=\mu^{-2h}H_{\rm ext}$.
By [(10.7)](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=119)
and [Appendix A.6](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=137)
the continuous profile is positive at zero. Increase $a$ to secure
the lower bound. The abstract `CandidateProperties` allow other
fields and give no such formula.

## What about the energy in the core?

**Conditional calculation by hand.** The two faces give only a
lower bound. For the specific swirl, assume the finer estimates of
the written construction hold for the same velocity. We get $D=0$
even though $\rho Y\to\infty$.

Keep the [selected schedule](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/LocalResidualFlatness.lean#L113-L129)
and its truncation bounds when passing through
[localization](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PaperLocalization.lean#L28-L50).
The [exterior equality](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/LocalAngularGrowth.lean#L30-L68)
and the core estimates must survive the **same** fixed changes
of scale and [periodization](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean#L92-L99).
The abstract existence statement forgets these data.

Work in the central copy before rescaling. Put $A=1/2+h$,
$d=1/2-h$, $0<h<1/100$, and $R=r^2+|z|^{1/d}$, where $r$ is
cylindrical radius. We claim near the origin
$$
 |v|\lesssim(\sigma+R)^{-A},\qquad
 |\nabla v|\lesssim(\sigma+R)^{-1-2h}.
$$

* On bounded $X$, [(3.2)](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=7) gives $q\asymp\sigma+R$.
  Apply [(5.35)](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=58) separately to the slow base and
  the correction. For first derivatives choose each fixed truncation
  high enough for the remaining power of $q$ to be nonnegative.
  Then take $q$ small enough for both finite prefixes to be uncut.
  This leaves bounded tails including the derivatives of the cutoffs.
* The [finite base](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=55) costs $O(q^{-A})$ in velocity
  and $O(q^{-A-1/2})$ in its spatial derivative. Use the smooth
  Cartesian profiles through the axis. For the finite corrections
  use the [velocity classes in (9.7)–(9.9)](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=106).
  These are already velocities. In the [calculation after (9.19)](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=114)
  retain the velocity factor $Q^{-A}$ before the common estimate
  for all fields. The normalized coefficient supplies $Q^{h\alpha}$
  with $\alpha\ge1/2$, up to log powers, $Q\asymp q$ and bounded
  overlap. One spatial derivative costs $Q^{-1/2-h/2}$. The gain
  absorbs logs at order zero. At order one allow another $q^{-h}$.
* In the exterior $\sigma+R\asymp r^2$. The [heat field](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=15)
  costs $O(r^{-1-2h})$ and its derivative $O(r^{-2-2h})$, including
  the derivative of the angular direction. Away from the origin the
  field has terminal limits. The [local cutoffs](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf#page=118)
  leave the central neighborhood unchanged.

The volume where $R\le\delta$ is at most $C\delta^{1+d}$. Thus
$R^{-2A}$ is an integrable majorant for the squared velocity up to a
constant, since $1+d-2A=1/2-3h>0$. Dominated convergence gives a
strong $L^2$ limit. Fixed dilations and disjoint copies preserve the
conclusion. Parseval accounts for the entire limiting energy in the
limiting rows.

As a second check, sum the gradient estimate squared over $R\le\sigma$
and successive doubled shells. After rescaling,
$$
 Y\lesssim\tau^{-1/2-5h},\qquad
 \tau^2Y^3\lesssim\tau^{1/2-15h}\longrightarrow0.
$$
This too gives [zero gap](../APulso/CutGap.lean). And
[the high work bound](../APulso/CutTailEnergy.lean) with cutoff
one includes every nonzero key. It bounds the full matched rate by
$\sqrt{1248}\,Y^{3/2}\lesssim\tau^{-3/4-15h/2}$, integrable up to
the miss. Yet [a single late interval](tally.md#the-tally-sheet)
can carry arbitrarily much of its square.

A formal transfer would need the sharper finite velocity estimates
for the actual selected fields, along with the tail and limit arguments. The
[common loss](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/WholeDomainPhysicalStageTheorem.lean)
alone is too large for this argument. A strong $L^2$ limit supplies
no smooth switch-off state.

## Repeat the check

From the repository root, with a separate checkout of
[NavierStokesAndEuler at f9e8bc5](https://github.com/openai/NavierStokesAndEuler/tree/f9e8bc5b38b6e212696e8a30e3e91517af887bbd), run

```sh
lake build
python3 -B examples/check_periodic.py /path/to/NavierStokesAndEuler
```

[The client](../examples/check_periodic.py) checks the hashes of four
source files and reads their declarations into A pulso's version of
Lean. Add `--show` to inspect the input. `from_statement` takes
[breakdownStatement](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean#L146-L162)
as a hypothesis. `from_exterior` takes a candidate and the extra
two-face data for that same candidate. The replay checks both
implications. It leaves the external proof of existence to a
separate build and review.
