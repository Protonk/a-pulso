# When the dates become one

At dates $T-h,T,T+h$ ask for three readings of the same size,
with signs $+,-,+$. A fixed budget forces their size down as
$h\downarrow0$. The two gaps individually would allow order $h$.
What happens when we ask the meter to go down and back up?

In the [fixed sine wind experiment](exact-dates.md) the answer is
order $h^2$ for a scale that works for every three-entry target.
In general, each additional date costs another power of $h$.

## The scale

Fix $B>0$, $T>0$ and $m=n+1\ge1$ distinct real offsets $s_i$. Fix
the wind $u_x=-2r e^{-t}\sin y$ with $0<|r|<1/4$ and
$6|r|<\min(B,1-e^{-B})$. Launch the wind and

$$
u_z(x,y,0)=-4\cos x\sum_{j=0}^m(2j+1)b_j\sin((2j+1)y)
$$

in one kick from rest, then coast. Use $S(t)=\langle u_z(t),\sin x\rangle$,
$C(t)=e^t S(t)$ and $L=\lim_{t\to\infty} C(t)$. For $h>0$ put
$d_i=T+h s_i$. All dates are positive for sufficiently small $h$.
The offsets may have either sign or include zero.

Let $c_*(h)$ be the supremum of all $c>0$ such that **for every**
$y\in[-1,1]^m$ there exists an initial vector $b$ with

$$
3W_{-1}(u(0))<B,\qquad G(u(0))>e^{-B},\qquad
L=0,\qquad C(d_i)=c y_i.
$$

Then

$$
\boxed{\quad c_*(h)=\Theta(h^{m-1})\quad(h\downarrow0).\quad}
$$

[`scale_bounds`](../APulso/DateScale.lean) gives positive constants
$\alpha,\beta$ independent of $h$ and $y$. For all sufficiently small
$h>0$ the scale $\alpha h^n$ works, and every scale that works is at
most $\beta h^n$. [`scale_order`](../APulso/DateScale.lean) takes the
supremum. The strict budget tests need not include the supremum.
The constants can depend on the offsets, the clock, the number of
modes, the wind and the budget.

## What does a repeated date mean?

With $L$ known, the value and derivatives of $S$ through order $m-1$
at $T$ uniquely determine $b$. [Every release in this family is global](../APulso/BandGlobal.lean).
More generally use any list of $m$ positive dates in increasing order
with repetitions allowed. In each block of $p$ equal dates read
$S,S',\ldots,S^{(p-1)}$ there. [`identify_mixed`](../APulso/DateIdentification.lean)
allows all such mixtures. A second copy of the same value would add
no information.

We can also finish the experiment at a finite clock. Use $m+1$ positive
dates with the same rule for repetitions. [`identify_finite` and
`identify_at_time`](../APulso/DateIdentification.lean) recover the
coefficients without $L$, even when all the dates coincide. In the
latter case the last observation is $S^{(m)}(T)$.

Withhold $L$ and specify just $m$ readings. Even if each reading can
use any derivative order at any positive date, these give only $m$
linear equations in $m+1$ unknowns. A nonzero null vector can be
scaled to fit both strict budget constraints and still gives the same
answers as zero vertical input. [`miss_one_fewer`](../APulso/DateIdentification.lean)
checks this for every such list fixed in advance.

Here is the reason. Take a difference of two currents with matching
data. At a $p$-fold zero, the tridiagonal equations force the first
$p$ rows to vanish. Indeed, differentiating the equation of row $j$
solves for the next row since its coefficient is nonzero. Each step
uses up one derivative. [`RowJets`](../APulso/RowJets.lean) also
proves the required smoothness on the open positive half-line.

Fit the first $j+1$ rows by the first $j+1$ evolved unit columns,
as in the [distinct-date argument](exact-dates.md#why-does-every-choice-of-dates-work).
Write $f_j$ for the last fitted coefficient. The zero rows imply
$f_0=\cdots=f_{p-1}=0$ at this date. Ordinary gaps between zeros give
zeros of the next fit by Rolle's theorem. A block of $p$ equal dates
now contributes $p-1$ copies of the same date to the next fit, using
the remaining zero rows. In the first step we prepend the zero at
release. We have $m+1$ positive gaps counted with repetitions if
we start with $m+1$ dates. With only $m$ dates the common limiting
amplitude supplies a final gap to infinity. Either way we obtain
$m+1$ entries at level one. This would force a zero in the highest occupied fit,
which is a nonzero constant. See [the counting argument](../APulso/RowRolle.lean)
and [`zero_test_with_repeats`](../APulso/SineZeros.lean).

In particular the matrix $J$ of the linear measurements

$$
L,\quad \left(C^{(k)}(T)/k!\right)_{k=0}^n
$$

is invertible. Multiplication by
$e^t$ preserves zero multiplicities. [`jet_det`](../APulso/DateJet.lean)
forms the columns using a common small normalization of the basis
experiments. Below we express the matrix in physical $b$ coordinates,
dividing out this normalization.

## What survives the collapse?

Let $V_{ik}=s_i^k$ for $0\le k\le n$. Given a dated vector $w$,
$V^{-1}w$ gives the coefficients of its interpolating polynomial at
the offsets. For $w_i=C(T+h s_i)$ Taylor's theorem gives

$$
h^{-k}(V^{-1}w)_k\longrightarrow C^{(k)}(T)/k!.
$$

Keep $L$ as the first row and apply this invertible change to the
other rows of the observation matrix. The resulting matrix converges
to $J$, so its inverse converges to $J^{-1}$. For $w=h^n y$ the same
change sends the dated targets to $h^{n-k}(V^{-1}y)_k$.
Only the last entry can survive. Thus the linear map $P_h$ from $y$
to the coefficients required for $L=0$ and $C(d_i)=h^n y_i$ satisfies

$$
P_h y\longrightarrow (V^{-1}y)_n\, J^{-1} e_{\rm last}.
$$

This is a nonzero rank-one limit. For $s=(-1,0,1)$ the scalar is
$(y_1-2y_2+y_3)/2$. Two target lists with the same second difference
approach the same initial profile at this scale. A linear target
approaches zero. See [`weights_limit`](../APulso/DateTaylor.lean),
[`scaled_iff`](../APulso/DateMatrix.lean) and
[`design_limit` and `design_coordinates`](../APulso/DateRelease.lean).

The linear calculation determines candidate inputs before testing
the budget. The [budget comparison](../APulso/ReleaseBox.lean)
contains a whole cube $\max_j|b_j|\le\delta$ inside the admissible
set, and every admissible input has $\max_j|b_j|\le B$.
The entries of $P_h$ stay bounded, so $\alpha P_h y$ fits inside
the small cube for every unit-cube target if $\alpha>0$ is small.
Conversely some entry of $P_h$ stays bounded away from zero. Ask
for its column by choosing one unit coordinate target. At scale $c$
the required input is $c/h^n$ times that column, and the bound $B$
forces $c/h^n$ to stay bounded. This proves both estimates using
the same wind and the same family of profiles.

## Reproduce

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/exact_dates.py`. The final calculation uses
$T=0.4$, $r=1/16$ and modes $1,3,5,7$. It chooses a sufficient scale
by bounding $\sum_j |b_j|$ by $1/64$ over the target cube.

| $h$ | Scale | Scale divided by $h^2$ | Relative error in the limiting matrix approximation |
| --- | --- | --- | --- |
| $10^{-1}$ | $6.805\times10^{-22}$ | $6.805\times10^{-20}$ | $0.160$ |
| $10^{-3}$ | $6.690\times10^{-26}$ | $6.690\times10^{-20}$ | $0.00146$ |
| $10^{-5}$ | $6.690\times10^{-30}$ | $6.690\times10^{-20}$ | $0.0000146$ |

The [script](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/exact_dates.py) fits with 23 wind interactions
and tests the solutions with 27. It compares $P_h$ against a separate
calculation using derivatives at $T$, taking the sum of absolute
entry errors divided by the sum of absolute limiting entries.
These numbers illustrate one calibration. The comparison theorem
for $c_*$ gives the exponent and leaves the optimal factor open.

After `lake build` run

```sh
lake env lean --stdin <<'EOF'
import APulso
open APulso APulso.Slice
#check Exact.zero_test_with_repeats
#check Late.identify_mixed
#check Late.identify_finite
#check Late.identify_at_time
#check Late.release_global
#check Late.miss_one_fewer
#check Late.jet_det
#check Coalescing.weights_limit
#check Late.design_coordinates
#check Late.design_iff
#print Late.commonScales
#check Late.scale_bounds
#check Late.scale_order
#print axioms Late.identify_mixed
#print axioms Late.scale_order
EOF
```

## What sets the constant?

Does $c_*(h)/h^{m-1}$ converge? The limiting inverse singles out one
line in the initial data. Start by asking how far one can move on
that line while satisfying both strict tests, and whether nearby
directions have the same limiting allowance.
