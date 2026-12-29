# Where can a difference end?

In each of two experiments the members of a pair receive exactly
the same prescription. Every occupied input coefficient stays
positive at every finite date. Across experiments we vary one
cosine amplitude over one interval and match the integral of
each coefficient.

In one experiment a difference spreads to infinitely many rows
and contracts back to six. In the other it spreads and never
contracts back. **Neither pair of full states ever merges.**

The [two-row implication](../APulso/OddPair.lean) is checked in
Lean for the scalar row equations below. The application to the
two flows, the controls and the
[comparison of discounts](discount-scale.md) are hand proofs.

For a related experiment keep the prescription fixed and reverse
one common initial sign. [Section 1.22](../paper/A-PULSO.md#122-what-does-a-difference-need-from-the-agreement)
derives the two divisions at a single row.
[The last step](../APulso/AgreementSupport.lean) checks six keys
against infinitely many at every positive date. Its rotation is
$a_j=(-1)^j z_j$ in the notation below.

## A product used twice

Work on the paper's three-dimensional torus with unit viscosity.
Let $b(t)=(1+t)e^{-2t}$ for $t\ge0$. Take the two fields
indexed by $\sigma=\pm1$,

$$
 U_\sigma =
 \frac{\sigma}{2}e^{-t}\cos y\, e_x+
 \left(e^{-t}\cos x+\frac{\sigma}{2} b(t)\sin x\cos y\right)e_z .
$$

Both solve the equation with the same prescribed term

$$
 F(t)\cos x\cos^2 y\,e_z,\qquad F(t)=e^{-t}b(t)/4.
$$

Indeed all fields are independent of $z$. Advection reduces to the
horizontal component times the $x$ derivative of the vertical one,
already divergence free. This gives
$-\sigma e^{-2t}\sin x\cos y/2+F(t)\cos x\cos^2 y$ in the
vertical equation. The first term cancels the contribution of
$\partial_t-\Delta$ because $b'+2b=e^{-2t}$.

The difference occupies two horizontal keys and four vertical keys.
What keeps it there? The product of the two terms carrying $\sigma$
is common to the two fields. Since $\cos^2 y=(1+\cos 2y)/2$,
**the same product fixes both the central row and the second
harmonic**. This gives us a way to change just one occurrence.

## One extra term common to both branches

Add $h(t)\cos x\,e_z$ to the prescription for both signs, with
$h$ smooth and supported in $[s,s+1]$, $s>0$. Keep the initial
fields. The correction to each field is vertical. Its scalar
component $V_\sigma$ satisfies

$$
 (\partial_t-\Delta)V_\sigma+
 \frac{\sigma}{2}e^{-t}\cos y\,\partial_x V_\sigma=h(t)\cos x,
 \qquad V_\sigma(0)=0.
$$

Only $x$ frequencies $\pm1$ occur. On the $+1$ line of $V_+$ put
$c_j=\widehat V_+(1,j,0)$, $z_j=(-i)^j c_j$ for $j\ge0$,
$q_j=1+j^2$ and $d=e^{-t}/4$. Reflection gives $c_{-j}=c_j$.
The rotated system is real,

$$
 \begin{aligned}
 z'_0&=-z_0+2d z_1+h/2,\\
 z'_j&=-q_j z_j+d(z_{j+1}-z_{j-1})\qquad(j\ge1).
 \end{aligned}
$$

These equations give a regular solution on every compact interval.
In the integral equations the diagonal factors $e^{-q_j(t-r)}$
are contractions on each sequence space with squared norm
$\sum_j(1+j^2)^m|c_j|^2$. Either neighbor shift is bounded there
since adjacent weights have bounded ratio. Iterating the integral
equations converges by the exponential series on every compact
interval, with uniqueness by the same estimate. This works for
every integer $m\ge0$ and yields the stated row derivatives.
In particular $z_j\to0$ at every date.

Translation by $\pi$ in $y$ takes $V_+$ to $V_-$. Thus the
**additional** difference on the positive $x$ line is $2c_j$
at odd $j$ and zero at even $j$. For odd $j\ge3$ this is the
whole difference on that row.

## Two missing rows

Outside a single countable set of dates, if $z_{n-1}=z_{n+1}=0$
for **any** $n\ge1$, then every $z_j$ and $h$ vanish there.
In particular, whenever the correction or its source is nonzero,
at least one row in every pair $(3,5),(5,7),(7,9),\ldots$ differs
between the two branches, subject to that same exception.

Compare the [overlapping windows](cloth.md#which-differences-can-end-in-the-actual-windows).
Here continued fractions enter through $\rho=1/d$. This
is the reciprocal of the positive horizontal Fourier coefficient.
Along this family $\rho'=\rho$. For each $n$ form polynomials
$P_0=0$, $P_1=1$, and for $k\ge1$,

$$
 P_{k+1}=P_{k-1}+\rho\left(\rho\,\partial_\rho P_k+
             (q_{n+k+1}-q_n)P_k\right).
$$

All coefficients are nonnegative integers. Every $P_{2r+1}\ge1$
for $\rho>0$. Dividing by $P_k$ gives a continued fraction
recurrence with positive real partial quotients,

$$
 \frac{P_{k+1}}{P_k}=
 \rho\left(q_{n+k+1}-q_n+\rho\frac{\partial_\rho P_k}{P_k}\right)
 +\frac{P_{k-1}}{P_k}.
$$

The derivative term matters. It accounts for the variation of the
coefficient already used in the preceding row.

[Section 1.23](../paper/A-PULSO.md#123-how-far-can-a-cancellation-continue)
uses this recurrence at base $n=0$. Its polynomial at row $k+1$
is $P_k$ here with that base. On a line where the source cancels,
successive vanishing derivatives at a single row force the
successive predicted values at the same point. The input $h$
below remains in the equation, so that argument alone does
not give the conclusion about these pulses.

Extend the correction by zero to negative dates, since $s>0$.
Exclude the right-isolated zeros of the $z_j$ and of all functions
$z_{n+k+1}-P_k(\rho)z_n$ for all $n,k$. This is a countable
union of countable sets. At every remaining zero of one of these
functions its derivative is zero too. We can now work at one date.

The missing neighbors give $z'_n=-q_nz_n$. The zero at $n+1$
gives $z_{n+2}=z_n$. Starting there, the row equations force

$$
 z_{n+k+1}=P_k(\rho)z_n\qquad(k\ge0).
$$

For example, take the missing rows to be $3$ and $5$. This gives
$z_6=z_4$, $z_7=20\rho z_4$ and $z_8=(1+680\rho^2)z_4$.
All three equations use the horizontal coefficient at the same point.

Indeed the residual at step $k$ vanishes, so its derivative
vanishes, and solving the row equation for the next coefficient
gives exactly the polynomial recurrence. If $z_n\ne0$, infinitely
many rows have magnitude at least $|z_n|$, contradicting decay.
Two adjacent zeros now propagate in both directions. Row zero
gives $h=0$. See `APulso.OddPair.pair_source`.

The countable exception is essential to this argument. At a single
zero the derivative can be nonzero. The source restriction also
matters. If we allow a second input $B(t)\cos x\cos 2y$, choose
any smooth $w$ compactly supported in $(s,s+1)$. Set $z_1=w$ and
$z_j=0$ for all $j\ge2$.
Then $z_0=-(w'+2w)/d$, $B=-4dw$ and
$h=2(z'_0+z_0-2dw)$ solve all the equations. The alteration at
row two stops the descent. Scaling $w$ down keeps both total
input amplitudes positive.

## Same input rows and the same totals

**A correction that ends.** Use the single smooth pulse $g_D$
constructed in [§§1.9.20–27](../paper/A-PULSO.md#1920-weights-for-the-infinite-descent).
Set $\tau=t+\log 8$, $D=s+\log 8$, and $h_1(t)=g_D(\tau)$.
Then $4e^{-\tau}=e^{-t}/2$. The paper's blue vertical solution
from zero is exactly $V_+$ by the row equations and uniqueness.
It vanishes from $s+1$ onward. Translation gives the same for $V_-$.
The integral $J$ of $h_1$ is positive by
[Erase.gold_estimate](../APulso/EraseSignal.lean). Thus there is
an open interval with $h_1\ne0$. There the two-row result gives
infinitely many simultaneous differences except on a countable set.
Afterwards the original six remain.

**A correction that persists.** Take a smooth bump $h_2$ strictly
positive inside $(s,s+1)$, zero outside, with integral $J$.
For this control every odd $j\ge3$ differs at **every** $t>s$.

To see it, put $a_j=(-1)^j z_j$ and $g_j=a_j-a_{j+1}$. For $j\ge1$,

$$
 \begin{aligned}
 a'_j&=-q_j a_j+d(g_{j-1}+g_j),\\
 g'_j&=-q_j g_j+(2j+1-d)a_{j+1}+d g_{j-1}+d a_{j+2},\\
 g'_0&=-(1+d)g_0+(1-3d)a_1+d a_2+h_2/2 .
 \end{aligned}
$$

On any compact interval from zero let $P$ and $Q$ be the suprema
of the negative parts of $a_j$ for $j\ge1$ and $g_j$ for $j\ge0$,
respectively. Both are finite. Integrate from zero with the
diagonal exponential factors. Since $d\le1/4$ and $q_j\ge2$ for
$j\ge1$, the first equation gives $P\le Q/4$. The last gives
$g_0\ge-P$. For the middle use $(2j+1)/q_j\le3/2$ and
$d/q_j\le1/8$. Thus $Q\le3P/2+Q/8\le Q/2$.
All entries are nonnegative. Integration now gives $g_0>0$ after
the bump starts, then $g_j,a_j>0$ in succession for every $j\ge1$
on that same open half-line. This also proves that the closing
pulse must take both signs.

Multiply both pulses by the same sufficiently small positive
constant. Since $F/2$ has a positive minimum on their support,
$F/2+h$ stays strictly positive in both experiments. So does
the unchanged coefficient $F/2$ of $\cos x\cos 2y$. All occupied
input keys retain their phases, and their integrals match on the
pulse interval. The corrections scale linearly. The experiment
can be placed arbitrarily far along the decaying pair.

## What actually ends?

For **any** such central pulse, the following are equivalent.

1. At the end of the pulse both fields equal their respective
   original fields.
2. At every later date the two fields differ on only finitely many keys.
3. On an uncountable set of later dates the two fields differ on
   only finitely many keys.

Forward uniqueness gives 2 from 1, and 2 implies 3. Under 3 take
one of those dates outside the exceptional set. Two high odd
rows vanish, so the whole correction vanishes. From the pulse's
end onward each branch and its original receive the same input.
[Backward uniqueness](../APulso/LossArc.lean) carries their
agreement back to that end.

Thus finite support on uncountably many later dates settles the
fate of the entire correction. One isolated date remains open.
The two branches themselves still have opposite
horizontal coefficients. On any common attained continuation,
including one with zero input, [full equality is preserved in both
directions](../APulso/FeedbackReplay.lean).

The horizontal coefficient supplies $\rho$ wherever the row
calculation is made. We still prescribe the two pulse shapes and
use the differential equation along the arcs. This example gives
no internal rule selecting a pulse, and no conclusion about
global regularity for arbitrary data.

This example leaves a sharper question. Can a smooth closing pulse
have only finitely many changes of sign, or must its signs keep
alternating arbitrarily close to the end?
