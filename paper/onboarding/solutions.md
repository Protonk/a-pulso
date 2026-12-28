# Solutions to the further questions

These are worked mathematical extensions for the [exercises](further.md).
The [Lean statement guide](../Check.lean) covers the printed steps.
Where an extension has its own Lean proof, the solution links to it.

## What can all the terminal tests recover?

**Hint.** Set the test equal to one at the state with the larger
weight. How far can you lower the other test value?

The constant one gives $K_h1(a)\ge p-E>0$, proving arrival.
Set $\delta=\min(3x,1)$. The exact maximum is

$$
 |p-q|+\min(p,q)\delta.
$$

For instance, if $p\ge q$, write
$p\phi(v)-q\phi(u)=(p-q)\phi(v)+q(\phi(v)-\phi(u))$.
The absolute value is at most $p-q+q\delta$. The test

$$
 \phi(z)=\max(0,1-3W_{-1}(z-v))
$$

attains this bound. It has values $1$ at $v$ and $1-\delta$ at
$u$. The reverse triangle inequality and clipping give stability.
When $q>p$ interchange the states and the weights.

With $E<p$ the maximum cannot have $\delta=1$, since it would
then equal $\max(p,q)$. Thus $x<1/3$. The coefficient of $3x$
in the maximum is the **smaller** weight. In (2) it is always $p$.

Take $p=3/5$, $q=1/2$, $x=1/10$ and $E=13/50$. Such a distance
is possible, for example between rest and $(1/10)e_y\cos x_1$, where
$x_1$ is the first spatial coordinate. The maximum is $1/4$,
below $E$, while $|p-q|+3px=7/25>E$. This is a counterexample to
the implication between inequalities for weighted states. We make
no claim about a trajectory realizing these data.

## Which run reached the kick?

**Hint.** Which change would you make first if you started with the
reference? At the moment you price a kick, which earlier choices
have you changed?

First use (3) with the entire edited list as the test at $h$.
This costs at most $wE$. The remaining comparison starts twice from
$V(h)$ with weight $wp(h)$. Write $R$ for a reference kick and $A$
for an edited one, whether or not the instruction is reached.
Let $D_i$ be the distance between the two increments at position $i$.

For two differences compare $RR$ to $RA$, then $RA$ to $AA$.
In the first comparison both runs use the reference up to kick two.
If it is reached with total weight $w_2$, the cost is at most
$3w_2D_2$ by stability of the common tail. If it is missed, both
extended replies vanish. In the second comparison everything after
kick one is the same list of instructions. Stability gives a cost
at most $3wp(h)D_1$ even if that list succeeds on only one side.

For three differences each row below pays for one change.

| Comparison | Known prefix | Allowance |
| --- | --- | --- |
| $RRR$ to $RRA$ | The reference fails before kick three. | $0$ |
| $RRA$ to $RAA$ | Both reach kick two with weight $w_2$. | $3w_2D_2$ |
| $RAA$ to $AAA$ | Both start at $V(h)$. | $3wp(h)D_1$ |

Failure of $RRR$ tells us nothing by itself about whether $RAA$
reaches kick three. The change at kick two can matter to arrival.
The bound including the first comparison of coasts is
$wE+3wp(h)D_1+3w_2D_2$.

In general, change the reference kicks from last to first. Every
comparison has a reference prefix and an edited suffix. Add
$3w_iD_i$ for each differing kick reached by the reference.
An unreached kick contributes nothing because both compared runs
have already stopped. There is no discount to measure there.

[Prices.lean](Prices.lean) checks the finite argument. Read
`Prices.bound` in the opposite direction, replacing the earliest
edited kick by the reference kick first. `Prices.after_comparison`
uses the supplied bound (3), and `missed_second_kick` isolates
the case of a failed reference prefix.

## What happens at eight?

**Hint.** Which intervals still satisfy the strict hypothesis?

At equality the full chord bound permits a positive maximum of size
$M_H$, and the distance bound permits a separation of exactly $L/2$.
The conclusion nevertheless holds.

On every proper prefix of positive length $K(b-s)^2<8$. §1.9.7
applies there because we have the bounds on every shorter prefix as
well. A negative $F(b)$ would force silence through $b$, a
contradiction. Thus $F\ge0$ before $H$, so continuity and
$F(H)\le0$ give $F(H)=0$.

If $M=M_H>0$, the positive maximum occurs at some interior $x$.
At that point the chord bound gives

$$
 M=F(x)\le KM(x-s)(H-x)/2\le KML^2/8=M.
$$

The convex function $Q(t)=F(t)+KM(t-s)^2/2$ therefore meets its
endpoint chord at an interior point. It must coincide with that chord
throughout. Indeed, any point strictly below the chord could be joined
to the opposite endpoint to put $Q(x)$ strictly below the chord.
Consequently $F(t)=KM(t-s)(H-t)/2$, whose initial slope is
$KML/2>0$. This contradicts the clamped start. Hence $M=0$.

## Can a changed coefficient pass through zero?

**Hint.** Bound $|F(t)|$ for every $t\le1/4$ using the same
$M_{1/4}$, then take a maximum.

The sign argument of §1.9.8 gives

$$
 C(t)=a(t)/2-16e^{-2t}F(t)<a(t)/2
$$

at each $0<t\le1/2$. Apply it on the prefix ending at $t$.
Each such prefix contains some positive input and $19t^2<8$.

At $H=1/4$ let $M=M_H$. On $[0,H]$ the maximum of
$a(t)=t^2(1/3-t)^2$ is $1/1296$, attained at $1/6$. From
$|1-8p^2|\le7$, $|R_2|\le6M$ and the equation for $F''$,

$$
 |F''|\le19M+1/5184.
$$

The initial value and slope vanish. Applying the supporting parabola
at zero to $F$ and $-F$ gives, throughout the interval,

$$
 |F(t)|\le(19M+1/5184)t^2/2\le(19M+1/5184)/32.
$$

Taking the maximum gives $13M\le1/5184$, or $M\le1/67392$.
Since $e^{1/2}>3/2$, the coefficient satisfies

$$
 0<\frac1{4608}-\frac{32}{3\cdot67392}
 < C(1/4)<\frac1{4608}.
$$

This **size estimate** supplies the missing nonzero vertical field.
It gives $0<G(v^X(1/4))<G(h(1/4))$. Gold is also strictly below
the shear at this date. These two inequalities do not order the
two edited readings.

At $1/3$ the strict drop gives $C(1/3)<0$. The coefficient of
this single replay is continuous, so there is a date
$t_*\in(1/4,1/3)$ with $C(t_*)=0$. At that date the original
blue coefficient $a(t_*)/2$ is still positive.

This witnesses a changed coefficient whose total value is zero.
The other vertical rows have yet to be tested. Vanishing of this
one coefficient alone cannot establish equality of the whole
field with the shear or equality of their fresh readings.

## What if only evenness survives?

**Hint.** Where does the remaining reflection send $B$?

Evenness still supplies the pair $r,-r$ inside $B$. The determinant
$\sin(2r)$ and continuity give $L=0$ throughout $B$.

Take $L(r)=\max(0,-\cos r)$. It is continuous, even and periodic.
On $B$ we have $\cos r\ge0$, with equality at both endpoints.
Hence $L=0$ and $U=0$ throughout the observed window for every $d$.
Yet $L$ is positive on $(\pi/2,3\pi/2)$. The missing identity
$L(\pi-r)=\overline{L(r)}$ would have forced zero there.

## Can the threshold depend on the test?

**First hint.** If a common threshold failed, could one fixed test
detect a discrepancy on infinitely many of the offending pairs?

**Second hint.** Given pairs at distance at least $\delta$, does
some open ball of radius $\delta/4$ contain infinitely many endpoints
from one side? Try both cases.

**Third hint.** Suppose each such ball meets only finitely many
pairs. After retaining $j$ pairs, draw balls around both endpoints
of every retained pair. How many indices has this ruled out? Which
two cross-distances must you protect when adding the next pair?

### One test for infinitely many pairs

Use the distance $d(x,y)=\min(1,3X(x-y))$. Truncation preserves
the triangle inequality. A stable test is exactly a $[0,1]$-valued
function that is $1$-Lipschitz for $d$.

Take a sequence of pairs $(x_n,y_n)$ with $d(x_n,y_n)\ge\delta>0$.
Keep infinitely many pairs so that **every** retained $x_i$ is at
least $\delta/4$ from **every** retained $y_j$.

* If a ball of radius $\delta/4$ contains infinitely many $x_n$,
  keep those pairs. Their $y_n$ are at least $3\delta/4$ from the
  centre, so the two sets are at least $\delta/2$ apart. The
  same reasoning works with the sides exchanged.
* Otherwise each such ball contains endpoints from only finitely
  many pairs. Having chosen finitely many pairs, exclude the balls
  around **both** endpoints of each. Choose a later pair with both
  endpoints outside the excluded balls. This keeps a later $x_i$
  away from an earlier $y_j$ as well as the other way around.

Set $\psi(z)=\inf_i d(z,x_i)$ over the retained left endpoints.
The triangle inequality makes this a stable test. It reads zero
on every retained $x_i$ and at least $\delta/4$ on every retained
$y_j$. No compactness of the state space was used.

### Why bad replies supply the pairs

If (10) fails, there is an $\varepsilon>0$ and a sequence of
accelerations tending to infinity with errors at least $\varepsilon$.
The starting state, date and offending test $\phi$ can all vary.
Discard a finite prefix so the error for one is below $\varepsilon/2$.
Now both endpoints must exist. If one were missing, the error on
any stable test could be at most the error on one.

Write the forced and unforced replies as $q\phi(x)$ and $p\phi(y)$.
For any stable test $f$, the two quantities
$$
 |q f(x)-p f(y)|,\qquad p|f(x)-f(y)|
$$
differ by at most $|q-p|$. Indeed the signed expressions before
taking absolute values differ by $(q-p)f(x)$. Use this first with
the offending test. We get $p|\phi(x)-\phi(y)|\ge\varepsilon/2$,
so both $p$ and $d(x,y)$ are at least $\delta=\varepsilon/2$.
The bad replies supplied their own discount floor.

Use the single test $\psi$ just constructed. On infinitely many pairs
$$
  \delta^2/4\ \le\ p|\psi(x)-\psi(y)|
    \ \le\ |q\psi(x)-p\psi(y)|+|q-p|.
$$
The right side tends to zero by the two fixed tests $\psi$ and one.
This contradiction recovers (10). In particular the printed argument
of §1.12.7 can now choose its test after observing the forced endpoint.

Taking a maximum of finitely many thresholds could never finish
this proof on its own. The new argument proves existence of a
common threshold without giving a rate. Uniformity in states and
dates was part of the promise throughout.

Lean checks [the selection of one test](../../APulso/SeparatedPairs.lean)
and [the upgrade for forced and unforced replies](../../APulso/UniformTests.lean).
The latter applies in particular to real accelerations tending to infinity.
