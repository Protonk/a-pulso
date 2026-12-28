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

**First hint.** Bound the error by $\max(p,q)$. Subtract
$|q-p|$ from that maximum. Which discount have you found?
For the distance estimate, add and subtract $p\phi(x)$.

**Second hint.** In the ball case draw a path from $x_j$ to $y_j$
via the centre and **another** retained $x_i$. Which two lengths
are each below $\delta/4$? Try this with either side in the ball.

**Third hint.** Suppose no such ball works on either side. After
keeping $j$ pairs, exclude the open balls around both endpoints
of each. How many indices can these $2j$ balls rule out?
Which two cross-distances does this protect?

**Fourth hint.** One reply vanishes. In the other, use the
discount bound from the first problem and the cross-distance
bound from the second. What error will this one test detect?

### The two examples

On the discrete space every function into $[0,1]$ is stable.
In the first example put one on all the $y$'s and zero elsewhere.
The discrepancy is always one. Checking each single-point test
missed a fixed test that breaks the promise.

In the second example $d(x_n,y_n)=1$ but $y_n=x_{n+1}$.
Distance to the whole set of first points gives zero on both
sides. Keep just the odd indices. The retained first points have
odd subscripts and their partners have even ones. Now the same
distance construction separates every retained pair.

### What a large error costs

If (10) fails, choose accelerations tending to infinity with errors
at least $\varepsilon>0$. The state, date and offending test may
all vary. Discard a finite prefix so that the error on the constant
test one is below $\delta=\varepsilon/2$. Both endpoints must exist.
If either were missing, the constant test would already give the
largest possible error at that date.

Write the two replies as $q\phi(x)$ and $p\phi(y)$, with $x$ always
the forced endpoint. Use $d(x,y)=\min(1,3X(x-y))$. Truncation
preserves the triangle inequality. A stable test is exactly a
$[0,1]$-valued function that is $1$-Lipschitz for $d$.

In the numerical example the smaller discount exceeds $0.4-0.2=0.2$.
It can be arbitrarily close to $0.2$. In general both replies lie
between zero and $\max(p,q)$. The larger discount
is therefore at least $\varepsilon$. Since $|q-p|<\delta$, even
the smaller discount exceeds $\delta$. For the offending test,
$$
 \varepsilon\le |q\phi(x)-p\phi(y)|
 \le |q-p|\phi(x)+p|\phi(x)-\phi(y)|
 \le |q-p|+d(x,y).
$$
Thus $d(x,y)>\delta$ as well. Dropping the discount difference
would fail even at $x=y$ with the constant test one.

### One test for infinitely many pairs

Keep infinitely many pairs so that **every** retained $x_i$ is at
least $\delta/4$ from **every** retained $y_j$.

* If an open ball about $z$ of radius $\delta/4$ contains infinitely
  many $x_i$, keep those pairs. Each partner $y_j$ lies more than
  $3\delta/4$ from $z$. Every retained $x_i$ is within $\delta/4$
  of $z$, so $d(x_i,y_j)>\delta/2$. The same argument works if
  infinitely many $y_j$ lie in one ball.
* Otherwise each such ball meets only finitely many pairs. Exclude
  the balls around both endpoints of every pair kept so far.
  Only finitely many indices are ruled out. Pick a later pair with
  both endpoints outside the balls. This protects $d(x_i,y_j)$
  and $d(y_i,x_j)$ for each old $i$ and new $j$, including equality
  at the boundary.

In the numerical check the partner $0.91$ is $0.51$ from its own
first point, $0.41$ from the centre and only $0.31$ from $0.6$.
The bound $3\delta/4=0.375$
works for the centre. Getting to a different point in the ball
can cost another radius, leaving $\delta/2=0.25$ guaranteed.

Set $\psi(z)=\inf_i d(z,x_i)$ over the retained forced endpoints.
It already takes values in $[0,1]$. Taking the infimum in
$d(z,x_i)\le d(z,z')+d(z',x_i)$ and swapping $z,z'$ gives the
Lipschitz bound without any rescaling. On every retained
pair its replies satisfy
$$
 q_j\psi(x_j)=0,\qquad p_j\psi(y_j)\ge\delta^2/4 .
$$
The zero is exact. We already used the discount comparison to get
the lower bound on $p_j$. Now the threshold for this **one** test
at error $\delta^2/4$ contradicts the arbitrarily late discrepancies.
We chose the set from the whole sequence, but use the same set at
every retained index.

The finite maximum argument alone could not finish the proof.
This construction recovers (10) without giving a rate.
Uniformity in states and dates was part of the promise throughout.

Lean checks [the selection of one test](../../APulso/SeparatedPairs.lean)
and [the upgrade for forced and unforced replies](../../APulso/UniformTests.lean).
The latter applies in particular to real accelerations tending to infinity.
