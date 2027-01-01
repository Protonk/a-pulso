# What can a periodic flow hide from its own translations?

Move a periodic velocity field one full turn. It agrees with itself
exactly. Stop part way round and compare. Can successively finer
comparisons grow without bound in finite time while their accumulated
cost stays finite?

For an unforced coast from a single datum, the cost bound is automatic.
Unbounded growth on a finite horizon is equivalent to a finite maximal
lifetime. We can say when and where to look for that growth. Whether a
flow can sustain it remains open.

## What the comparison measures

Use the $2\pi$ torus, unit viscosity and a mean-zero, real, divergence-free
$H^5$ datum $a$ in [Toromi](https://github.com/Protonk/toromi/tree/21497d2c5f175259ac7baea1776362e619e45592/formal).
Write $u(t)$ for its unforced solution at attained times. With normalized
volume let

$$
E(v)=\sum_k |v_k|^2,\qquad Y(v)=\sum_k |k|^2 |v_k|^2 .
$$

Write $E(t),Y(t)$ for the same quantities along the coast. The balance
law gives $E(b)-E(t)=2\int_b^t Y(s)\,ds$ for $0\le b\le t$ attained.

Let $\tau_i(x)$ translate by $2\pi x$ along coordinate $i$. Begin with
$[0/1,1/1]$. At each round split **every** interval
$[p/q,r/s]$ at its mediant $(p+r)/(q+s)$. For the partition
$\mathcal P_n$ after $n$ rounds set

$$
Q_n(v)=\frac{1}{(2\pi)^2}
 \sum_{i=1}^3\sum_{[x,y]\in\mathcal P_n}
 \frac{\|\tau_i(y)v-\tau_i(x)v\|_2^2}{y-x}.
$$

What did the new point reveal? For a parent $[x,y]$ with mediant $m$,
the increase in its summand before normalization is exactly

$$
\|(q+s)\tau_i(m)v-q\tau_i(x)v-s\tau_i(y)v\|_2^2 .
$$

The two children have widths $1/(q(q+s))$ and $1/((q+s)s)$.
Expanding the squares gives the identity. Periodicity gives $Q_0=0$.
Thus every later reading is a sum of discrepancies introduced by the
successive splits.

[The tree](../APulso/Brocot.lean) implements this calculation on each
Fourier row. A leaf of width $h$ contributes
$hz^2\operatorname{sinc}^2(zh/2)$ with $z=2\pi k_i$ and
$\operatorname{sinc}(x)=\sin(x)/x$ continued at zero. Summing over the
leaves and axes and dividing by $(2\pi)^2$ gives the weight $w_n(k)$
in $Q_n(v)=\sum_k w_n(k)|v_k|^2$.

[The spectrum estimates](../APulso/BrocotSpectrum.lean) give

$$
0=Q_0(v)\le Q_1(v)\le\cdots\uparrow Y(v),\qquad
E(t)+2\int_0^t Q_n(u(s))\,ds\le E(0).
$$

At every fixed depth the weights are bounded independently of $k$.
So $Q_n$ stays bounded for the entire coast at that depth. Conversely
at depth $2M$ the widest leaf has width at most $1/(1+2M)$.
Inside the frequency cube $|k|_\infty\le M$, the half-angle then has
magnitude at most $\pi/2$, giving $4w_{2M}(k)\ge |k|^2$.
A finite depth still reads infinitely many rows.

[`unbounded_iff`](../APulso/BrocotWork.lean) says $G(a)=0$ exactly
when some finite $H$ admits arbitrarily large $Q_n(u(t))$ at attained
$t<H$, with both $t$ and $n$ free. For positive $G$ the coast is global
and $Y$ is bounded on each compact interval. For zero $G$ the argument
below forces large readings at prescribed depths.

## What a photograph loses

For $m\ge1$ and $s=\pm1$ consider

$$
v_s^{(m)}=(2\cos y,\ 0,\ \cos x+s\cos(x+my+m\pi/2)).
$$

Both coasts are global. They start with the same power in every row,
so **every depth agrees**. Now multiply both velocities for $m=1$ by
$16$. In units $P=\pi^2Q_1/4$, the first split counts each row once for
each odd coordinate of its frequency. The two coasts begin as follows.

| Sign | $P(0)$ | $P'(0^+)$ |
| --- | ---: | ---: |
| $+1$ | 896 | $-6400$ |
| $-1$ | 896 | $1792$ |

[`root_rate` and `opposite`](../APulso/PhaseRoot.lean) give the rates
and the strict inequalities for all sufficiently small positive times.
A known initial tree leaves even the direction of its first change
undecided.

One can keep relative phases by multiplying components **before**
averaging over a common spatial origin. In Fourier coordinates each
surviving product is closed, meaning its frequencies sum to zero.
Even handing over every such product separately up to a fixed order
has a limit.

Return to the unscaled pair. Any product sensitive to $s$ must have
an odd number of factors from the oblique pair $\pm(1,m,0)$. Their
signed count is then nonzero. Closing requires at least one axial
$x$ factor and at least $m$ axial $y$ factors. All products through
order $m+1$ agree. At order $m+2$ a [witness](../APulso/PhaseWords.lean)
is the product of the vertical coefficients at $(1,m,0)$ and $(-1,0,0)$
and $m$ copies of the horizontal coefficient at $(0,-1,0)$.
Its value is $s\,i^m/4$.

The flow itself puts that sign back into a quadratic reading. The
vertical coefficients $z_j$ at $(1,j,0)$ obey

$$
z'_j=-(1+j^2)z_j-i e^{-t}(z_{j-1}+z_{j+1}).
$$

Initially $z_0=1/2$, $z_m=s\,i^m/2$ and all other $z_j=0$.
It takes at least $m$ differentiations to carry the difference from row
$m$ to row zero. At order $m$ the only shortest path contributes
$(-i)^m i^m=1$. In the difference of central powers use

$$
|z_0^+|^2-|z_0^-|^2
=\operatorname{Re}\big((z_0^+-z_0^-)\overline{(z_0^++z_0^-)}\big).
$$

The second factor starts at one. The power difference has zero right
derivatives below order $m$ and derivative one at order $m$.
[`first_gap`, `separate` and `no_reader`](../APulso/PhaseDelay.lean)
show that for any fixed order of initial closed products, at every
sufficiently small positive delay even a reader chosen for that delay
cannot recover this one power on all global coasts. Both examples are
regular forever. The obstruction concerns prediction of a reading,
and leaves open estimates on its growth.

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/brocot.py`. The
[example](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/brocot.py) differentiates the equation using real
coordinates $2i^{-j}z_j$. Each differentiation can travel only one row,
so no truncation error enters these derivatives. It also finds an
order-$m$ gap of $-2^m$ in the unscaled pair's $P$ for $1\le m\le12$.
The all-orders result above concerns the central power.

## A window strictly before the horizon

Fix $H>0$. An attained snapshot can sometimes certify enough further
time without predicting any later power. For a comparison field $v$
put $F(v)=\Delta v+B(v,v)$, where $B$ is the projected negative
advection. Write $W_i(f)=\sum_{k\ne0}|k|^i |f_k|$ and $X=W_{-1}$.
[`frozen_coast`](../APulso/Freeze.lean) gives a restart test from $a$.
For $h\ge0$,

$$
3X(a-v)+h\big(3X(F(v))+W_0(v)^2\big)<1
\quad\Longrightarrow\quad h\text{ is attained from }a.
$$

Hold $v$ fixed for comparison. Its residual is $-F(v)$. Apply residual
comparison to the constant terminal test one, which asks only for
arrival. The weight is at least $1-hW_0(v)^2$ and the initial discrepancy
and residual together cost at most $3X(a-v)+3hX(F(v))$.

For integers $1\le N\le M$ take $v$ to be the part of $a$ in the
frequency cube of radius $N$. [`coast`](../APulso/BrocotCoast.lean)
specializes the test to

$$
Q_{2M}(a)\le N/16384,\qquad Y(a)\le M/4096
\quad\Longrightarrow\quad 1/N^2\text{ is attained from }a.
$$

Indeed, the first inequality bounds the part of $Y$ through radius $M$
by $N/4096$. By [counting lattice shells](../APulso/BrocotLattice.lean),
$\sum_{|k|_\infty>L}|k|^{-4}\le26/L$ for $L\ge1$. Cauchy–Schwarz
therefore charges at most $\sqrt{26/4096}\le1/12$ in $X$ for the rows
between $N$ and $M$ and again for those beyond $M$. Inside $N$ the same
estimates give $W_1(v)\le N^2/8$ and $W_0(v)^2\le N^2/100$. Using
$X(F(v))\le W_1(v)+W_0(v)^2/2$ leaves the restart price at most
$1/2+2/5<1$.

Choose $M=N^2$. The window and the reading inside it are

$$
[a_N,b_N]=[H-N^{-2},H-(2N^2)^{-1}],\qquad
R_N(t)=\min\{1,16384\,Q_{2N^2}(u(t))/N\}.
$$

Let $S_N=2N^2\int_{a_N}^{b_N}R_N(t)\,dt$ be the window average.
Use only completed windows with $a_N\ge0$ and $b_N$ attained. If $H$
is missed, a successful restart anywhere in this window would give a
contradiction. At each instant either $R_N=1$ or $Y>N^2/4096$.
Average this alternative and use the balance law to get

$$
1\le S_N+4096\big(E(a_N)-E(b_N)\big).
$$

Consequently **one completed window with a strict reverse inequality
certifies arrival at $H$**. Conversely, if $H$ is attained, then $Y$
is bounded up to $H$, so $S_N$ and the energy drop both tend to zero.
Such a window must exist. This equivalence uses an integral over the
window. It requires no assumption that every time before $H$ is attained.

Suppose now that the entire strict past $[0,H)$ is attained. Even if
$H$ is missed, the energy drop tends to zero since $E$ is nonnegative
and decreasing. Thus $S_N\to1$ at a finite maximal endpoint and
$S_N\to0$ at an attained horizon. No value of the velocity at a missing
endpoint appears in the test.

See [`certificate_iff`, `endpoint_iff` and `smooth_test`](../APulso/BrocotWindow.lean).
In particular, proving the zero limit for every spatially smooth datum
and every $H$ with full strict past would be equivalent to $G(a)>0$ for
every Toromi state. Any finite failure could be restarted at a positive
time with spatially smooth data. Arrival at one $H$ on its own says
nothing about whether the remaining unforced future there is global.

## One clock and the remaining obstruction

Take $N=2^j$. Choose one offset $r\in(1/2,1]$ and keep it for the
entire experiment. Visit $t_j=H-r/4^j$, ignoring early negative dates.

**For each datum, almost every offset works simultaneously for every
positive $H$ with full strict past.** If $H$ is attained,
$R_{2^j}(t_j)\to0$. If $H$ is the finite maximal endpoint, then
$R_{2^j}(t_j)=1$ on **every sufficiently late visit**.

To see why, integrate $4^{-j}Y(t_j)$ over $r$. This is precisely the
integral of $Y$ over the corresponding window. The windows are disjoint.
Their total cost is bounded by $E(0)/2$, so for almost every offset

$$
\sum_{j\ \mathrm{late}}4^{-j}Y(t_j)<\infty .
$$

Eventually the second restart condition holds at every visit. At a
missed horizon the first condition must therefore fail. For an attained
horizon every offset works by boundedness of $Y$. There is at most one
missed horizon with full strict past for a given datum, which explains
the simultaneous quantifier in [`one_clock`](../APulso/BrocotClock.lean).
This supplies neither a particular offset for all data nor a finite
test for failure.

The clock also specifies how much the nonlinearity would have to
accomplish. Fix any depth $d$, let $n\ge d$ and put $w=w_n-w_d$.
For attained $0\le b\le t$ write

$$
\mathcal W_{d,n}(b,t)=2\int_b^t\sum_k w(k)
\left(\operatorname{Re}\langle u_k,B_k(u,u)\rangle
       -|k|^2|u_k|^2\right)\,ds .
$$

This is signed. It includes diffusion. By the [weighted balance
law](../APulso/BrocotRate.lean) and [`work_eq`](../APulso/BrocotWork.lean)
it equals $(Q_n-Q_d)(u(t))-(Q_n-Q_d)(u(b))$.

At a finite stop, for almost every fixed offset, for **each** fixed
$d$ and $c<1/16384$, [`shrinking_work`](../APulso/BrocotClock.lean)
gives, for all sufficiently large $j$,

$$
\mathcal W_{d,\,2\cdot16^j}(t_j,t_{2j})>c\,4^j.
$$

Both ends of the interval move. At the first visit even the full
$Y(t_j)$ is $o(4^j)$. At the second visit saturation forces
$Q_{2\cdot16^j}(u(t_{2j}))\ge4^j/16384$. The contribution at any fixed
depth $d$ stays bounded throughout. This is why the increase has to occur
in the later refinements of the **same** flow.

The unresolved step is to exclude that repeated signed increase, or
produce an actual solution sustaining it. Integrability alone leaves
room for it. The scalar function $(H-t)^{-1/2}$ is integrable and already
has size $4^j/\sqrt r$ at $t_{2j}$. It is only a comparison of scales.
A useful next estimate would give a positive-measure set of offsets
with arbitrarily late violations of the work bound for a fixed $d$
and $0<c<1/16384$. It would have to exploit something about the evolution
of the interacting rows beyond the total cost.

## What one instant adds

[§1.13 of the paper](../paper/A-PULSO.md#113-while-a-transfer-is-still-in-progress)
uses the same restart estimate with the full squared slope. At a
hypothetical finite endpoint $H$, [`late_rise`](../APulso/BrocotRise.lean)
locates rapid growth strictly inside the unforced lifetime, in
$[H-1/(2N),H-1/N^2)$ for every sufficiently large $N$.

At that instant choose a symmetric list of at most $N$ keys.
[`late_responses`](../APulso/TailRise.lean) makes two comparisons.
Erasing the list leaves a large positive weighted sum of nonlinear
work among the remaining rows. Alternatively keep the list as
observers. If the sum of the key lengths on it is at most $N$,
there is a growing row outside it whose removal with its conjugate
has almost all its signed effect elsewhere. The fraction to be
missed is fixed before choosing the instant. Both comparisons
recompute the equation at the same state after the indicated edit.

The sign is important. In [`recoil`](../APulso/Recoil.lean) a growing
pair depresses its donor's rate. The next row already changes
velocity, but its squared amplitude separates only at second order.
The remaining question is whether the late rise must also include
one growing row helping another grow at that instant.

## What reached the growing row?

[§1.14](../paper/A-PULSO.md#114-what-passes-through-a-growing-row)
changes the experiment. Move just the pair at $k$ by a multiple
of its instantaneous velocity derivative. The other rates are
affine in that multiple. Their slopes sum to
$-2(|B_k|^2-|k|^2w_k)$, with $B_k$ the nonlinear input.
The incoming magnitude settles the total even when the observer
cannot resolve a single direction.

The two [shear launches](../APulso/ShearMatch.lean) agree on those
magnitudes at every row and on the opening gains after every common
deletion. Only one has a growing pair whose motion helps another
growing pair. [Recomputing the incoming magnitude](../APulso/ShearEffect.lean)
after removing the destination settles that sign in this geometry.

At a hypothetical finite stop, [choose many growing keys](../APulso/LateSpread.lean)
at one attained time, then choose the observers. For each such key
no list of $N$ observers captures much of the effect. Moreover, there
are [observers outside the list](../APulso/ThroughOthers.lean) whose
rates are lowered even when their own pair is removed from the
calculation of what reaches $k$. This operation leaves earlier
history in the velocity. The sign of the effect and the growth
of the observer are separate questions.

[§1.15](../paper/A-PULSO.md#115-what-must-shrink-for-the-slope-to-rise)
separates the work a row gives up from the effect of its presence
on a particular neighbour. In a [global launch](../APulso/DonorExample.lean)
the squared slope rises while every helper of a growing row shrinks.
Can this continue? Write $F$ for the total rate of negative nonlinear
work taken in absolute value. Discard all rows that have only shrunk
since a fixed earlier date and any bounded number of exceptions.
At a finite unforced stop the remaining rate would still admit a
[continuous lower bound](../APulso/DrawdownTail.lean) with unbounded
square integral.
At [common late times](../APulso/LateSupply.lean) many growing rows
also require many helpers that have grown since that date.
Does one of these helpers give up work at the same time?

## Direct help

[§1.16](../paper/A-PULSO.md#116-when-does-a-donor-help-a-growing-row)
compares the gross work sent with the net losses $F$. Their difference
$\Theta$ is the sum, row by row, of the smaller of the two amounts
received and sent. If growing rows receive more net work than this,
[some donor helps one of them](../APulso/WorkTotals.lean).
The test uses all the ordered terms in the equation but needs no
choice of a particular helper or recipient.

At [equality in a shear](../APulso/ShearRelay.lean) no donor helps
any growing row. That absence lasts only an instant. At an empty
row the effect of removing a donor is initially zero. If the
removal reduces the incoming magnitude, the intact flow
[shows direct help immediately](../APulso/EmptyRecipient.lean).

At a hypothetical finite stop, if $Y\Theta$ has an integrable
majorant on a final interval, [many growing rows each have many
donors among their helpers](../APulso/LateDonors.lean) in every
sufficiently late window. The instant comes from an increase in
[a finite band](../APulso/BandWindow.lean). We have no general
estimate supplying this majorant.

## An occupied recipient

[§1.17](../paper/A-PULSO.md#117-must-the-recipient-be-empty) keeps
a nonzero coefficient at zero gain. The [two rates](../APulso/RecipientRate.lean)
have the same linear loss. The input gap still suffices
[at balance](../APulso/BalancedRecipient.lean) if it exceeds both
products involving the old velocity and the changing inputs.
[Over an interval](../APulso/RecipientWindow.lean) both readings
can even start negative.

In the cosine shear, [reflected changes](../APulso/CentreProfile.lean)
can leave the recipient's entire velocity unchanged while changing
whether *any* donor helps it. Fix a finite order. At that order
[a change of phase](../APulso/HelpChoice.lean) chooses either sign
with all launch magnitudes fixed. The lower derivatives of help
vanish. The [cost](../APulso/HelpCost.lean) of either sign in the
vertical field can be arbitrarily small if the central velocity
can shrink too.

[Common dates](../APulso/HelpDates.lean) carry this comparison
inside a single coast. Fix a finite number of dates. One reference
launch and one interval suffice. Specify how close to that launch
to stay and how early to look. Choose the dates. Every list of
answers to “does any donor help row 0?” is now possible, each in
a single coast with the same central velocity and initial row
magnitudes. Even the [erasure gap](../APulso/HelpGap.lean) stays
above six throughout the interval. [Losing help](../APulso/HelpLoss.lean)
requires a sufficiently negative pairing of the recipient with
the rate of change of the removed input.

## A decision without its direction

Keep the shear. The central value and its first two right derivatives
are $1,4i,-5-10i$. Suppose the left pair has zero effect $D$ at launch,
its work is at most $-4$ and its removal does not lengthen the input.
Under [one stock bound](../APulso/DecisionStock.lean),
$\sum_j (1+j^2)^{5/2}|c_j|\le20\cdot 5^{5/2}$,
[the coast](../APulso/DecisionCoast.lean) satisfies
$2D''(0)+15D'(0)\le-1/4$. A donor helps just after launch exactly
when $D'(0)>0$. [Two launches](../APulso/DecisionExamples.lean)
give opposite answers with identical central velocity histories and
the same magnitude at every initial key.

[One short interval](../APulso/ContactWindow.lean) works for all
these coasts. Once $D$ is nonpositive at a positive date, it keeps
falling there. [Choose any sufficiently early date](../APulso/DecisionDate.lean).
It can be the sole crossing in the interval. The observations do
not fix the date.

For a larger finite allowance, the [compactness argument](../APulso/StockCompact.lean)
reduces failure of a uniform finite test on a closed class of sequences
to one sequence with every launch derivative zero. [Infinite-order
silence](../APulso/ContactSilence.lean) forces the marked effect to
vanish at every positive time. The argument includes the launch itself.

## How many dates of balance?

Fix $|c_j(0)|\le B$ separately for each vertical row. A weighted
stock bound of $B$ suffices. Write $Z_j=e^t c_j$, $M=e^2B$ and
$\ell=\lim Z_0(t)$. The [one-date test](../APulso/ContactLimit.lean)
$|Z_0(s)|^2-4M^2e^{-s}\ge\delta>0$ puts the launch in a compact
family with $|\ell|^2\ge\delta$. The date can vary with the launch.

In this family $e^{4t}D(t)\le12M^2-\delta t$. On the bounded interval
before this forces a negative sign, [a finite cover and Rolle's theorem](../APulso/ContactCount.lean)
give a uniform finite count of distinct zeros. [The actual coasts](../APulso/DecisionHistory.lean)
inherit the count at all attained dates. Agreement with just the real
part of the five-row recipient on a positive open interval suffices
with $\delta=9/16$. [Scaling the vertical motion](../APulso/SmallSigns.lean)
shows why a stock allowance alone cannot work.

At $\ell=0$ [two coasts](../APulso/VanishingCentre.lean) share a
moving recipient while the marked effects have opposite signs. For
launches supported on rows $-1,0,1$, [five readings](../APulso/ThreeRows.lean)
of the effect through order four suffice to detect any motion of
the recipient, including this case. In the [lab checkout](../paper/README.md#older-calculations),
[try wider launches](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/contact.py)
with `python3 -B examples/contact.py`. Only the launch is finitely
supported in this calculation.

Run `lake build APulso` to check the linked Lean modules.
