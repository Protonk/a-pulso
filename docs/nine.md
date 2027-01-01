# Did we pass nine?

Two continuously forced velocities start at rest and return to rest.
At every clock they have the same accumulated action and the same
switch-off reading. Insert one prescribed kick halfway through each run
and let each original force continue. **The two new terminal velocities
have strictly different fresh $G$.** Both runs reach the horizon and
both new readings are positive.

The distinction can survive even when the original velocities **and
forces** are zero through the kick, the forces return to zero, and each
force has zero signed impulse over the entire remaining interval.
[What a reader can be given](#what-the-reader-gets) makes the information
loss precise.

## The proposed experiment

Use [Toromi's periodic conventions](switch-off.md), unit viscosity,
$s=1/2$, $H=1$ and $a(t)=\sin^2(\pi t)$. Sustain

$$
u_x=a(t)e_z\cos x,\qquad u_y=a(t)e_z\cos y
$$

by replacing $a$ with $a'+a$ in each formula for the force. Each wave
has zero self-advection. Their original action density is $a^2$, their
fresh $G$ is $e^{-a^2/2}$, and the force size in $W_{-1}$ is $|a'+a|$.
At $s$ add $d=\varepsilon e_x\cos y$ to each velocity.

The [suffix action](../APulso/Profiles.lean) is $3/16$. Take either sign with
$0<3|\varepsilon|<e^{-3/16}$. The [replay criterion](background.md)
constructs the edited arcs $v_x,v_y$. Its comparison estimate gives
$e^{-3/16}|G(v_x(H))-1|\le 3|\varepsilon|$, hence positivity.
[The result](../APulso/Nine.lean) is

$$
0<G(v_x(H))<G(v_y(H))=\exp\!\left(-\frac{\varepsilon^2}{2e}\right).
$$

The comparison gives a quantitative lower bound under that restriction.
[Vertical scaling](../APulso/VerticalScale.lean) also proves arrival
and positivity for every amplitude in [both orientations](../APulso/VerticalReplay.lean).
The test that finds a surviving row still uses a small kick.
**The strict comparison starts a new clock at $H$.**

## Which part travels?

Both replays have horizontal velocity $h(t)=c(t)e_x\cos y$ with
$c(t)=\varepsilon e^{-(t-s)}$. In the parallel case $v_y=u_y+h$ exactly,
so $v_y(H)=h(H)$. In the transverse case $h$ transports the original
vertical wave. The vertical excess $w=(v_x-u_x-h)_z$ starts at zero and obeys

$$
\partial_t w=\Delta w-c(t)\cos y\,\partial_x w+c(t)a(t)\sin x\cos y.
$$

The danger is re-advection. A nonzero derivative at the kick
[distinguishes early times](background.md#what-the-scalar-record-misses)
but gives no guarantee at $H$. Use the [phase geometry](phase.md) and
keep all rows with wavevector $(1,m,0)$. Set
$z_m=\widehat w(1,m,0)/\varepsilon$ and $b(t)=e^{-(t-s)}a(t)/4$.
[The exact row equations](../APulso/Crossing.lean) are

$$
z'_m=-(1+m^2)z_m-i b(t)\mathbf{1}_{|m|=1}
      -\frac{i c(t)}2(z_{m-1}+z_{m+1}).
$$

The normalized mean pairing of vertical velocity with $\sin x\cos y$ is
$T(v)=-\operatorname{Im}(\widehat v_z(1,1,0)+\widehat v_z(1,-1,0))/2$
by [reality of the four rows](../APulso/Signal.lean). It vanishes on the
original transverse wave and on $h$. Put

$$
R=\int_s^H e^{2(t-H)}b(t)\,dt,\quad B=\int_s^H |b(t)|\,dt,\quad
\gamma=|\varepsilon|(H-s).
$$

For $\gamma<1$, [`Nine.test_accuracy`](../APulso/Signal.lean) gives

$$
\left|\frac{T(v_x(H))}{\varepsilon}-R\right|
\le \frac{\gamma}{1-\gamma}B.
$$

**One row suffices.** The same bound holds for $-\operatorname{Im}z_m(H)$
in place of the normalized test for either $m=\pm1$. To see why,
let $M$ be the supremum of all $|z_m|$ on the interval. It is finite by
regularity. Heat damping gives $M\le B+\gamma M$ and the indirect
contribution in any one row is at most $\gamma M$. This
[estimate for a family of damped rows](../APulso/DrivenRows.lean)
allows signed sources and requires no cutoff.

For the pulse, $R\ge e^{-1}B>B/3$ and $\gamma\le1/6$ makes the error
at most $B/5$. Thus $T(v_x(H))/\varepsilon>2B/15>0$.
[`Nine.rotate`](../APulso/Nine.lean) works for any $C^1$ excursion
from rest to rest with a nonnegative suffix of length at most $1/2$,
positive somewhere on it, and a nonzero kick inside the suffix criterion.

## From a surviving row to fresh G

**Planar comparison.** Let $p$ be a horizontal velocity independent of
$z$, with $G(p)>0$. Add any nonzero admissible vertical velocity $q$
independent of $z$. Then

$$
0<G(p+q)<G(p).
$$

[`observable_lt_of_planar`](../APulso/PlanarReading.lean) needs only
these opening data. It imposes no smallness condition on $q$.
Here $p=h(H)$ and the signed test proves $q=v_x(H)-p\ne0$.

Orthogonality at one instant would give only an initial difference in
action density. The key is **persistence**. The reference stays planar
and horizontal. [`Arc.vertical_difference`](../APulso/Vertical.lean)
keeps the difference vertical throughout every common attained interval,
even for forced arcs when the force difference is vertical and the
reference stays independent of $z$. The proof projects out the allowed
components and uses [a zero-error estimate](../APulso/ZeroError.lean)
on what remains.

Consequently the two components are orthogonal in **each Fourier row**.
Taking the sum of row norms preserves the order in $W_0$, strictly at
the opening. By continuity the excess action is positive on some short
interval. [`observable_gap_of_wiener`](../APulso/ReadingOrder.lean) turns
any such gap through a common time $r$ into

$$
G(p+q)\exp\!\big(A_{p+q}(0,r)-A_p(0,r)\big)\le G(p)
$$

where the actions are for the new unforced flows. To see why both
coasts are global, first shrink $q$ until $3W_{-1}(q)<G(p)$. The
Lipschitz bound now guarantees globality. The vertical difference
evolves linearly over the planar coast, so we can restore its full
amplitude on every attained interval.

The same argument allows any continuous vertical force $f$ through
a finite horizon. Choose $\lambda>0$ such that
$$
3\lambda\left(W_{-1}(q)+\int_0^H W_{-1}(f(t))\,dt\right)<G(p).
$$
The force budget gives the arc from $p+\lambda q$ driven by $\lambda f$
and its whole unforced future. Multiply just the vertical difference
by $1/\lambda$ before and after switch-off. [`vertical_on`](../APulso/VerticalScale.lean)
allows an arbitrary starting date. Positivity alone gives no uniform
margin for the restored field.

## What the reader gets

The pulse leaves a clue at the kick. The two original velocities there
are different. Taking $a(t)=-\lambda\sin(2\pi t)$ closes that loophole.
Both originals vanish at the kick and both forces have zero total impulse.
For $0<\lambda,|\varepsilon|\le1/32$ the [same conclusion](../APulso/Nine.lean)
holds under the strict integrated budget. But measuring impulse **only
after** the kick still reveals the direction.

For a stronger experiment take $\xi=4t-3$ and

$$
a(t)=\lambda\,\xi\,\max(0,1-\xi^2)^2,\qquad
0<\lambda\le1/32,\qquad 0<|\varepsilon|\le1/128.
$$

Now both forces and both velocities vanish through $s$ and at $H$.
On $[s,H]$ the primitive $P(t)=-\lambda(1-\xi^2)^3/24$ has $P'=a$
and vanishes at both ends. Thus $\int_s^H(a'+a)=0$.
The two lobes cancel in the impulse. In the heat response the earlier
lobe has longer to decay. Integration by parts gives

$$
R=\frac14\int_s^H e^{t-3/2}(-P(t))\,dt
  \ge\frac{\lambda}{1260}>\frac{\lambda}{2040}
  \ge \frac{\gamma}{1-\gamma}B .
$$

[`Nine.balanced_separation`](../APulso/Balanced.lean) checks these
bounds, including $\int_s^H(-P)=\lambda/105$ and $B\le\lambda/8$.
The total force cost fits the budget since
$3(\int_0^1|a'+a|+|\varepsilon|)\le3(17\lambda/2+|\varepsilon|)<1$.

Fix this kick **before** choosing a reader. Give it

- the full original velocity and force through the kick time,
- both fields at the horizon and the signed impulse from the kick to the horizon,
- the complete profiles of original accumulated action, fresh $G$ and force size $W_{-1}$.

[`Nine.same_record` and `Nine.no_reader`](../APulso/NineRecord.lean)
prove that no function of that record always returns the exact edited
fresh $G$, even restricted to positive answers. The two original forces
differ inside the suffix. This experiment leaves open how well one can
approximate the answer from additional bits. It is compatible with the
[finite memory theorem](continuous.md#a-message-before-the-question).

## Why nine?

In `swirl/notes/NINE.md` the same intermediate call of 14 changes what
is delivered. The receiver gets $(13,17)$ or $(13,16)$ and makes a fresh
move to 30 or 29. Without the intervening move both deliveries are
$(13,8)$. In `widdershins/README.md` a latch that marks a visit must
survive the trip home. Here the original return to rest carries no
distinguishing velocity. The **edited** return carries a vertical
component, and a single fresh measurement reads its presence.
Neither analogy supplies a premise of the proof.

## Reproduce the comparison

Run `lake build APulso.NineRecord` from the project root.
In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/nine.py`. The [script](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/nine.py) tries both kick signs.
For the pulse with $\varepsilon=1/8$ it finds approximately
$G(v_x(H))=0.996371$ and $G(v_y(H))=0.997130$. It doubles the Fourier
cutoff from 4 to 8 and the steps per unit time from 256 to 512, and
extends the unforced calculation from 12 to 16 time units. The decimals
are numerical illustrations. The proofs above give the strict order.

## When the direct response cancels

Can we prescribe a nontrivial excursion with both $\int_s^H a=0$ and
$R=0$ and still separate the fresh readings? **Yes.** The
[second-order response](signal-return.md) detects a surviving row
at the original frequency. For each sufficiently small nonzero kick we
can even arrange for both directly driven rows to vanish at the horizon.
