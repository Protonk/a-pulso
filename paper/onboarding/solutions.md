# Solutions to the further questions

These are worked mathematical extensions for the [exercises](further.md).
The [Lean statement guide](../Check.lean) covers the printed steps.
It does not certify the extensions below.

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

## What happens at eight?

**Hint.** Which intervals still satisfy the strict hypothesis?

At equality the full chord bound permits a positive maximum of size
$M_H$, and the distance bound permits a separation of exactly $L/2$.
The conclusion nevertheless holds.

On every proper prefix of positive length $K(b-s)^2<8$. Page 106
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

The sign argument of page 107 gives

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

## Which conclusions survive a change of hypotheses?

**Hint.** Can two edits give exactly the same change at the
central key? Which reflection takes you out of $B$?

1. Write $v$ for the **total** edited vertical field. If $v=0$,
   the reading is $G(h)$. Otherwise $0<G(h+v)<G(h)$. Thus
   $0<G(h+v)\le G(h)$. The original coefficient is $1$. Both
   $v=0$ and $v=e_z\sin x\cos y$ give the same change of $-1$
   at $(1,0,0)$, since the latter field has transverse
   frequencies $\pm1$. The first edit gives equality and the
   second strict inequality. These are fields at one date. The
   question of reaching them under a particular drive is separate.
2. Evenness still supplies the pair $r,-r$ inside $B$. The
   determinant $\sin(2r)$ and continuity give $L=0$ throughout
   $B$. The amplitude can be nonzero throughout the interior of
   the complementary half. For example,
   $L(r)=\max(0,-\cos r)$ is continuous, even and periodic. It
   vanishes on $B$ including the endpoints and is positive on
   $(\pi/2,3\pi/2)$. The missing reflection would have forced
   $L(\pi-r)=\overline{L(r)}$ there.
