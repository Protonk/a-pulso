# One wind and exact dates

Give the observer a clock and $m$ distinct positive dates. Can someone
preparing the flow make the meter read **any** prescribed signs at
those exact dates, while its leading amplitude $L$ vanishes? Even with
the wind set before the observer chooses $m$?

**Yes. Only the initial vertical profile needs to change with the
message.** We can also prescribe relative magnitudes, including exact
zeros. Conversely, in the same finite family the observer can
reconstruct the profile from $L$ and the $m$ exact signed readings.

## The order of choices

1. Fix a budget $B>0$. Choose the horizontal velocity
   $u_x=-2r e^{-t}\sin y$, $u_y=0$. One explicit choice is
   $r=(1-e^{-B})/12$. More generally we allow $0<|r|<1/4$ with
   $6|r|<\min(B,1-e^{-B})$.
2. Choose **any** finite schedule $0<d_1<\cdots<d_m$.
3. Set one response scale $c>0$ for this schedule.
4. For every target $q\in[-1,1]^m$ there is a **unique** real vector
   $b=(b_0,\ldots,b_m)$ in the following experiment.

Kick from rest once at time zero to launch the wind and

$$
u_z(x,y,0)=-4\cos x\sum_{j=0}^m (2j+1)b_j\sin((2j+1)y).
$$

The entire subsequent motion is an unforced coast with viscosity one
on the $2\pi$ torus. The wind evolves by heat and transports the
vertical profile without receiving feedback. Pair the vertical
velocity with $\sin x$ in normalized volume to get $S(t)$. Write
$C(t)=e^t S(t)$ and $L=\lim_{t\to\infty}C(t)$. The guarantees are

$$
S(0)=L=0,\qquad C(d_i)=c q_i,\qquad
3W_{-1}(u(0))<B,\qquad G(u(0))>e^{-B}.
$$

The last two inequalities bound the kick price and guarantee global
existence with coast action below $B$. The raw meter reads
$e^{-d_i}c q_i$. The cancellation concerns a single signed Fourier
measurement. The rest of the flow can still be moving.

See [`explicit_dates`](../APulso/ReleasePrice.lean),
[`at_dates` and `identify_exact`](../APulso/ExactDates.lean)
and [`FixedRecord`](../APulso/FixedScale.lean).
Identification holds for any two global releases in this family,
even when $L$ is nonzero. The smallness bounds are sufficient.
The proof works directly with Toromi's flow, independently of the
analytic hypotheses in [the general eventual-sign argument](late-sign.md).

## Why does every choice of dates work?

The earlier proof gave [a choice of dates in open windows](late-sign.md#keep-one-wind-for-all-lengths-and-windows).
It left open the possibility that an unlucky set of exact dates
would give a singular matrix. We rule that out by **counting zeros**.

Write $z_j(t)=\widehat u_z(1,j,0)$, so $S=-\operatorname{Im}z_0$.
These rows are imaginary and $z_{-j}=(-1)^j z_j$. They obey

$$
z_j'=-(1+j^2)z_j+r e^{-t}(z_{j-1}-z_{j+1}).
$$

It is enough to follow $v_j=\operatorname{Im}z_j$ for $j\ge0$.
The coefficient of $v_{j+1}$ is everywhere nonzero, with a factor
of two in row zero. The argument uses three facts.

**1. We can fit the first rows at every instant.** Let column $k$
start as the unit vector in row $k$ on the half-line. Denote its
evolved entries by $U_{ik}(t)$. These [auxiliary columns](../APulso/AuxiliaryRows.lean)
include even indices and zero. They are obtained by normalizing the
rows of genuine small releases. Only odd columns enter the experiment.

Every leading square block through $J$ is invertible. Indeed, a
null vector at time $T$ gives a solution with high rows zero initially
and low rows zero at $T$. Weight by $e^{(1+J^2+1/2)t}$ and take the
supremum $M$ over all rows on $[0,T]$. Each heat rate is at least
$1/2$ away from that exponent. Integrating the low rows backwards
and high rows forwards costs at most a factor two. The coupling has
mass $2|r|$, hence $M\le 4|r|M$ and $M=0$. This
[estimate across the gap](../APulso/CurrentReturn.lean) keeps the
infinite tail in the equation.

**2. A stationary coefficient gives a zero in the next fit.**
At each time solve

$$
\sum_{k=0}^J U_{ik}(t)a_k^{J}(t)=v_i(t)
\quad(0\le i\le J),\qquad f_J(t)=a_J^J(t).
$$

Differentiate. For $i<J$ all neighbors already agree, so
$\sum_k U_{ik}(a_k^J)'=0$. If $f_J'=0$, invert the smaller block
to see that **every** coefficient is stationary. The equation at $J$
now forces agreement at $J+1$, since that neighbor has nonzero
coefficient. Appending a zero solves the next fit. Thus

$$
f_J'(t)=0\ \Longrightarrow\ f_{J+1}(t)=0.
$$

[`Frame.transfer`](../APulso/RowMatch.lean) isolates this step for
a general [tridiagonal evolution](../APulso/RowFit.lean).

**3. The endpoints supply extra zeros.** At release $f_J(0)=v_J(0)$,
so every even fit starts at zero. Also $f_0=v_0/U_{00}$.
The [reference column bound](../APulso/SplitRows.lean)
$e^t U_{00}(t)\ge 1-4|r|>0$ makes $f_0$ tend to zero when $L=0$.

Suppose $S$ has $m$ distinct positive zeros. Count the gaps from
zero through those dates and out to infinity. Rolle's theorem gives
$m+1$ positive zeros of $f_1$. In the last gap either another zero
occurs or the function turns back toward its zero limit, attaining
an interior extremum. Each further pair of steps loses only one
zero because the even fit supplies another at release. In particular
[every odd fit through $2m+1$ has a positive zero](../APulso/RowRolle.lean).

But at the highest initially occupied row $J$, the fit is exact for
all time with the original coefficients. Hence $f_J$ is a nonzero
constant. This contradiction proves [`zero_test`](../APulso/SineZeros.lean).

## What has to be free?

**The shape of the initial vertical velocity.** Form a matrix whose
columns measure $L,C(d_1),\ldots,C(d_m)$ for each of the first $m+1$
odd modes in turn. Use a common small normalization to ensure all
those coasts exist. A null vector would give a linear combination of
currents with $L=0$ and $m$ positive zeros. The zero count forces
all its initial entries to vanish, so the
[matrix is invertible](../APulso/ExactTable.lean). Cancelling $L$
spends one degree of freedom. We can use the $m$ readings as the
remaining $m$ coordinates. In particular, specifying zeros at $m-1$ dates
and a positive value at the last gives a profile invisible at all
those earlier inspections.

The count is sharp within these successive odd modes. With $m\ge1$
and $L=0$, a nonzero profile on the first $m+1$ modes has at most
$m-1$ distinct positive zeros. Alternating signs at $m$ dates force
one in each gap, exhausting that allowance. Using only the first
$m$ modes makes even that **sign** request impossible.
See [`release_zero` and `too_few`](../APulso/OddCount.lean).

**The response scale, if the schedules are unrestricted.** Solve the
linear system for each unit target with $L=0$. Take linear combinations
and shrink them all by one factor $c$. The [price estimate](../APulso/ReleasePrice.lean)

$$
3W_{-1}(u(0))\le 6|r|+12\sum_j |b_j|
$$

makes it enough to bound the sum of the coefficient norms of these
coordinate solutions. This works for the entire target cube.
The target can be chosen last.

In fact, fix $m,B,r$ as above. For a family of schedules,
[`scale_iff`](../APulso/ExactScale.lean) says that **one positive
$c$ works for every schedule and every target if and only if the
closure of the family is compact inside the open ordered region**.
Equivalently, the dates are bounded above, uniformly away from zero
and uniformly separated from one another.

* On such a [compact set](../APulso/CompactScale.lean) the inverse
  matrix varies continuously, so its coefficient bounds are uniform.
* For necessity, the [price and frequency bound](../APulso/ReleaseEnergy.lean)
  gives a common initial energy cap $K$. A unit target requires
  $c\le Kd_i$ because the meter starts at zero. Opposite targets
  require $2c\le K(d_j-d_i)$ for $i<j$. Finally $L=0$ and the
  floor on $G$ force $C(t)$ uniformly to zero as $t\to\infty$.
  See [`schedule_margins`](../APulso/ScaleNecessity.lean).

For two dates after a positive delay there is also a bound independent
of the input frequencies. With $G\ge e^{-B}$, any first-shell meter
satisfying $C(s)=c$, $C(t)=-c$ at $0<s<t$ obeys

$$
2|c|\le \frac{2Be^s}{e^{2s}-1}(1-e^{s-t}).
$$

[`SlowMode.scale_turn`](../APulso/ScaleBounds.lean) holds even
without $L=0$. Arbitrarily close dates are distinguishable in our
family with exact data. A fixed positive error tolerance changes
the experiment.

## Try it

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/exact_dates.py`. The [script](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/exact_dates.py)
uses $r=1/16$, $B=1$ and modes $1,3,5$. It limits $\sum |b_j|$
to $1/64$ using the sum of the $\ell^1$ norms of the two inverse
columns for the dated readings. This is one sufficient calibration.

| First date | Second date | Computed $c$ for all targets |
| --- | --- | --- |
| 0.4 | 1.2 | $9.76\times10^{-15}$ |
| 0.4 | 0.48 | $6.80\times10^{-15}$ |
| 0.4 | 0.408 | $8.22\times10^{-16}$ |
| 0.4 | 0.4008 | $8.38\times10^{-17}$ |

The calculation tracks $e^t v_j$ by number of interactions with the
wind. At each finite order it integrates terms $t^d e^{-kt}$ with
rational coefficients. The constant term gives that order's
contribution to $L$. It fits at order 15 and compares $L$ and the
two readings at order 19 using 50-digit decimal arithmetic. This is a
numerical consistency check. Exact cancellation in the theorem uses
the true inverse. Rounding the coefficients can leave a small $L$
that eventually decides the sign.

After `lake build` inspect the proofs with

```sh
lake env lean --stdin <<'EOF'
import APulso
open APulso APulso.Slice
#check Current.across_gap
#check Exact.Frame.transfer
#check Exact.Transfer.odd_zero
#check Exact.zero_test
#check Late.table_det
#check Late.identify_exact
#print Late.FixedRecord
#check Late.explicit_dates
#check Late.too_few
#check Late.scale_iff
#check SlowMode.scale_turn
#print axioms Late.explicit_dates
#print axioms Late.too_few
#print axioms Late.scale_iff
EOF
```

## How fast does the scale disappear?

For $d_i=T+h s_i$ with $T>0$ and fixed distinct offsets, the supremum
of admissible common scales is **of order $h^{m-1}$**. The fit
argument counts zeros with multiplicity. In particular one can trade
$m$ distinct readings for the value and $m-1$ successive derivatives
at a single instant. [When the dates become one](coalescing.md)
gives the proof and the limiting shape of the required profile.
