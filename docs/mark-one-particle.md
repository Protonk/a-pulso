# Mark one particle

On the [original films](watch-phases.md) even the complete map
from starting points to final particle positions is the same
for every choice of who rang. [Subtracting the fourth cosine](one-reading.md)
keeps that property. It is the discount that distinguishes the
edited histories there.

Change the kick. Give the reader the final whereabouts of **one
particle** instead. We can name it before the subset is chosen.

* Mark the particle at $(\pi/2,\pi/6,0)$. Its final height tells
  us who rang, for the entire company.
* Mark the particle at $(\pi/2,\pi/2,0)$. It stays still in
  every version.

The fluid calculation is by hand. Lean checks the
[consequences for the choice of a particle](#even-if-you-name-the-watch-first).
The apparatus preserves the original force and its timing.
Each experiment uses the same kick for all candidate films.
We need very fine precision, with a finite requirement for
each fixed company.
No unforced reading or accumulated action is supplied to this
observer.

## The sideways push

Use the [same notation and size choice](one-reading.md#place-the-pulses).
In particular $5h<2^{-(m+1)}$. At the opening of the wait add

$$
 \varepsilon\cos Y\,e_X .
$$

For each film let $U$ be its original vertical velocity and
$F$ its prescribed vertical force. The new horizontal velocity is
$\varepsilon e^{-t}\cos Y\,e_X$. The new vertical velocity $V$
satisfies

$$
 V_t=\Delta V+F-\varepsilon e^{-t}\cos Y\,\partial_X V,
 \qquad V(0)=U(0).
$$

These fields are independent of height. They solve the full
equations with constant pressure. Write $V=U+\varepsilon TV$,
where

$$
 (Tf)(t)=-\int_0^t e^{(t-s)\Delta} e^{-s}\cos Y\,
                       \partial_X f(s)\,ds .
$$

The operator preserves $|k_X|\le2$ and costs at most $2H$
in the supremum over the wait of the Wiener sum $W_0$.
Take $0<2\varepsilon H\le1/2$. The series
$\sum_{j\ge0}\varepsilon^j T^jU$ converges, even in every
spatial Sobolev norm since the $j$th term has $|k_Y|\le j+2$.
The integral equation gives the row derivatives. This constructs
the whole edited arc. With $W=W_0(U)$ the constant from the
original film,

$$
 \sup W_0(V-U-\varepsilon TU)\le8\varepsilon^2 H^2 W .
$$

Reflection $(X,Y)\mapsto(\pi-X,\pi-Y)$ negates $U$ since
the sum of the two horizontal frequencies is odd for every
wave. The operator $T$ preserves this oddness. At $(\pi/2,\pi/2)$
the vertical velocity is therefore zero, and the horizontal
velocity vanishes there too. This proves the second claim.

## Follow the drop

A particle starting at $(X,Y,0)$ keeps $Y$ and moves horizontally
to $X+\varepsilon(1-e^{-t})\cos Y$. Integrate $V$ at that moving
point. The first variation of its vertical displacement is

$$
 L(X,Y)=\int_0^H
 \left[(TU)(t,X,Y)+(1-e^{-t})\cos Y\,\partial_X U(t,X,Y)\right]dt .
$$

The second term matters. The first alone samples the change
at a fixed point in space. The displacement is the common old
displacement plus $\varepsilon L$, with error at most
$14\varepsilon^2 H^3W$. In addition to the series error, use
$\|\partial_X^2 U\|_\infty\le4W$ and
$\|\partial_X TU\|_\infty\le4HW$ with horizontal shift at most
$\varepsilon H$. The whole vertical displacement is at most
$2HW<\pi/2$, so the final position gives the displacement on
the torus.

Evaluate at $(X,Y)=(\pi/2,\pi/6)$. The four cosine amplitudes
are $a(t),b(t),c(t),c(t)$ with $a+b=W-2c$.
In $-\cos Y\,\partial_X U$ the contributions from the last
two waves cancel at this point even after any time under heat.
Indeed $\sin(2X)=0$ and $\sin(2X+2Y)$ and $\sin(2X-2Y)$ cancel
at equal heat rates. In the first two waves $\sin(X\pm3Y)=0$
and $\sin(X\pm Y)=\sqrt3/2$. Only rate two survives. Thus the
value of $-\cos Y\,\partial_X U(s)$ after heat for time $t-s$
is

$$
 e^{-2(t-s)}\frac{\sqrt3}{4}(W-2c(s)).
$$

Insert this into the two terms of $L$, using zero heat time
in the second term. Integrating in $t$ first gives

$$
 L=\frac{\sqrt3}{4}\int_0^H(W-2c(s))
       \left(\frac32e^{-s}-\frac12e^{-2H+s}-1\right)ds .
$$

## A word and its reverse

Compare two distinct choices of who rang. Form $P(z)$ by
subtracting the two lists of bits, with cell $i$ contributing
the difference times $z^i$. Set $P^*(z)=z^{m-1}P(1/z)$
and now use $q=e^{-h}$. The dip $g$ in $c$ around the center
of a pulse is even. As in [the earlier estimate](one-reading.md#subtract-the-fourth-cosine),

$$
 J=\int_{-h/8}^{h/8}e^{-s}g(s)\,ds
  =\int_{-h/8}^{h/8}e^s g(s)\,ds\ge7dh/30 .
$$

The unweighted integral cancels. Translating each dip by its
early or late offset gives

$$
 \Delta L=\frac{\sqrt3}{4}J e^{-h/4}(1-e^{-h/2})
       \left[3P(q)+e^{-H}P^*(q)\right].
$$

The two polynomials vanish to the same order $k$ at one,
allowing $k=0$. Their leading coefficients there have the
same absolute value $a_*\ge1$ since reversing replaces the
leading coefficient by $(-1)^k$ times itself.
The [binomial estimate](one-reading.md#how-many-digits)
bounds each remainder at $q$ by $2^m(1-q)^{k+1}$,
less than $(1-q)^k/10$ by the choice of $h$.
Consequently the absolute value of the bracket is at least
$(2a_*-4/10)(1-q)^k$. The reverse word cannot cancel the first.

## Before the name is chosen

Using $1-q>h/2$, $1-e^{-h/2}>h/4$ and $e^{-h/4}>1/2$,
a lower bound for every first-variation gap is

$$
 \Gamma=\frac{dh^2}{100}(h/2)^{m-1}.
$$

Choose any positive rational

$$
 \varepsilon\le\min\left(1,\ \frac1{4H},\
                        \frac{\Gamma}{112H^3W}\right).
$$

Now the nonlinear remainder is at most $\varepsilon\Gamma/8$.
Tabulate the common unedited displacement plus $\varepsilon L$
for each choice to error $\varepsilon\Gamma/8$, using the public
pulse formulas. Ask for the final height to the same accuracy,
using the lift nearest zero. The correct entry is at distance
at most $3\varepsilon\Gamma/8$
and every wrong entry is at least $5\varepsilon\Gamma/8$ away.
This is a finite prescription. It was chosen without knowing
which of the watches the next reader would name.

The initial point, the ability to distinguish the same particle
at the end, and the exact replay of the force all entered this
construction. A photograph of the unmarked final water supplies
no such particle label.

## Let the next reader pick the particle

For the same sideways push, **almost every starting point works
for all the watches at once**. The required precision can depend
on the point.

For any two rosters the difference of lifted displacements is
a trigonometric polynomial in $X$ of degree at most two, with
no constant term. The shift of $X$ depends only on $Y$ and time,
and $T$ preserves the horizontal frequency in $X$.

At $X=\pi/2$ the difference is real analytic in $Y$. Indeed on
any closed strip $|\operatorname{Im} Y|\le b<\log 2$ the $j$th
term in the series for $V$ costs at most
$W(2\varepsilon H)^j e^{(j+2)b}$ before the shift. Evaluating
at the shifted $X$ adds at most a common factor
$\exp(2\varepsilon H\sinh b)$. This gives local uniform convergence
even after time integration. The value at $Y=\pi/6$ separates
our two rosters, so the difference along this meridian has only
finitely many zeros in a period.

At every other $Y$ the polynomial in $X$ is nonzero. It has at
most four zeros per period, by multiplying by $e^{2iX}$ and
counting roots. It has at least two, since its mean is zero.
Take the union of the exceptional sets over the finitely many
pairs. It still has area zero. Any initial height will do.

At a known point outside this union the smallest pairwise gap is
positive. Given access to the starting coordinates to arbitrary
accuracy one can refine the finite tables until their enclosures
are disjoint, then ask for a single sufficiently accurate report.
Truncating after term $j$ costs at most
$2HW(2\varepsilon H)^{j+1}$ in height. For any prescribed
exceptional area greater than zero, one fixed precision suffices
outside a set of smaller area. Indeed the sets where the smallest
gap is at most $1/n$ decrease to the exceptional set.

## Even if you name the watch first

Choose **any** smooth divergence-free launch kick independent of
height, common to the replays. Compare any two rosters, for example
two differing only at the one name in question. Some particle
finishes at exactly the same place on both. The point may depend
on the pair and on the kick.

To see this, take smooth replays through the end of the wait.
Independence of height is preserved by translation symmetry and
uniqueness. The horizontal equation is autonomous in the horizontal
velocity, with no horizontal forcing. It has the same solution in
both runs. Write $\phi_t$ for its area-preserving particle map.
The difference $u$ of vertical velocities starts at zero and has
spatial mean zero throughout. Integrate its transport and diffusion
equation over the horizontal torus. Both terms integrate to zero,
as does the difference of the two prescribed forces.

So the real difference of vertical travel,

$$
 B(x)=\int_0^H u(t,\phi_t(x))\,dt,
$$

has mean zero over initial horizontal labels $x$. It is continuous.
Somewhere $B(x)=0$. The whole vertical line there gives identical
final positions, even if we count turns. For any fixed positive
tolerance the set where $|B|$ is smaller has positive area. There
a common report can be accurate on both runs. Thus **no single
positive tolerance works almost everywhere**, even with all the
other watches disclosed.

[OneParticle](../APulso/OneParticle.lean) checks both implications.
`almost_every` starts with analyticity on the indicated lines,
continuity and separation at one point. `precision` gives a
tolerance at each good point of a finite experiment.
`same_particle` starts with common area-preserving transport,
zero mean and regularity of the integral. `near` gives the
positive-measure obstruction. The verification of those hypotheses
for the water and the sharper counts of zeros are by hand.

## Ask for another digit

Let the reader ask about one watch. Give them a way to refine
the same observation and their finite table. At round $n$ take
rational estimates for the observed height and for each possible
height, all accurate to $e_n$, where $e_n$ tends to zero. Keep
any entry whose estimate differs from the report by at most
$2e_n$. Stop as soon as all the entries kept at this round agree
about the watch.

The [stopping rule](../APulso/OneParticle.lean) `can_stop`
terminates exactly when every roster with the true height gives
the same answer about that watch. Exact matches always survive.
A surviving height differs from the true one by at most $4e_n$.
With only finitely many heights, eventually all the surviving
heights are exact matches. This gives the right answer whenever
the rule stops, including cases where other watches are still
in doubt.

For the sideways push, almost every known label therefore lets
the reader stop for every watch. At the stationary drop, even an
unending sequence of improvements cannot settle a single name.

## If the dye washes away

The same kick leaves another record. Take a single photograph of
the final velocity. Translate the photograph by any unknown amount.
The magnitude of the vertical Fourier coefficient at $(1,1)$ still
distinguishes the entire roster.

In the series for $V$, each application of $T$ changes the parity
of the frequency in $Y$. At frequency one in $X$ we started with
frequencies $\pm2$ in $Y$. Thus only odd terms contribute. In the
first term only $a(t)\cos(X+2Y)$ can reach $(1,1)$. It produces
$\sin(X+Y)$ with the factor $1/2$ from multiplying by $\cos Y$.
Taking the absolute value of the complex coefficient gives

$$
 \frac{\varepsilon}{4}e^{-2H}\int_0^H e^s a(s)\,ds
$$

to error at most $16\varepsilon^3H^3W\le\varepsilon\Gamma/7$
by the geometric tail from order three on.

Use the dip in $a/2$ in place of $g$. It is $d(7/4-vM)$ and
is at least $(7d/4)\psi$ because
$16v^2+16v+12-44v=4(v-1)(4v-3)\ge0$. Its weighted integral
$J_a$ therefore has the same lower bound $7dh/30$.
Now only the reverse word occurs. The absolute gap in the
leading terms is

$$
 \frac{\varepsilon}{2}J_a e^{-H-h/4}(1-e^{-h/2})|P^*(q)|
 >\frac7{960}\varepsilon dh^2(h/2)^{m-1}
 >0.72\varepsilon\Gamma .
$$

Here $e^{-H-h/4}>1/2$ and $|P^*(q)|>(h/2)^{m-1}/2$.
Two remainders cannot close this gap. Translation changes only
the phase. This observation uses the entire spatial field for
one Fourier measurement. It is a different permission from
looking at where one particle went.

Run `python3 -B examples/check_one_particle.py` to compare
translated pulse sums with the three word formulas for the
discount, the moving particle and the photograph. This numerical
check uses the same symmetric quadrature on both sides.

[Which drop?](letter-on-the-watches.md) is our letter back to
ChatGPT about who gets to be the last reader.
