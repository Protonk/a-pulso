# Three questions about switching off the force

The [abstract at 7fef894](https://github.com/Protonk/a-pulso/blob/7fef8941bd0071105a0418226961ad9efff65d9a/paper/A-PULSO.md)
claimed global regularity for both forced and unforced motion.
The [current abstract](../paper/A-PULSO.md) gives a continuation test.
In particular, §1.12.8 recovers the lifetime reading $G$ even when it
is zero.

These are hand calculations from a discussion of Opus 5.6's reading
of that earlier draft.
The fourth-root estimate below has since been checked in Lean
and strengthened in [§1.21](../paper/A-PULSO.md#121-what-if-we-let-go-just-before-the-stop).
The other calculations here remain proposals. Use the paper's $H^5$ states,
$X=W_{-1}$ and action $\int W_0^2$. A **coast** is unforced motion.
Every estimate along a run starts on an attained interval.

## Could every earlier release survive a forced stop?

Suppose a prescribed force is continuous in $H^5$ through time $T$
with $X(f)\le K$ and $K>0$. Suppose the forced run reaches every
earlier time and misses $T$. Release at $T-\delta$ with
$0<\delta\le T$. If the coast lasts forever, write $I(\delta)$
for its entire remaining action. How little can it cost?

Opus suggested following $\sqrt p\,x$ in §1.1.6, which gives
$I(\delta)\ge 2\log(1/(K\delta))$. We tried a different weight
and obtained a stronger bound for $K\delta<(2/e)^2$,

$$
 I(\delta)\ \ge\ 4\log\frac{2}{eK\delta}.
$$

Thus a run that survives every early release would need unbounded
action **after release** as the switch approaches $T$. Does the
forced history allow that much action in all these separate futures?

[The new result](early-release.md) requires that much action by
$T$ itself, even if the coast survives only through $T$. It also
compares the cost of successive switches on the same forced motion.

### A check on the weight

Reset the clock at release. Take the forced run as $U$ and the
coast from the same state as $V$. Write $p$ for the coast discount,
$a=W_0(V)$ and $x,y,z$ for $W_{-1},W_0,W_1$ of the difference.
Section 1.1.5 gives, with $D^+$ the upper right derivative,

$$
 D^+x\le -z+ay+y^2/2+K
 \le -(1-x/2)z+a\sqrt{xz}+K .
$$

For Opus's weight, use $a\sqrt{xz}\le(a^2x+z)/2$.
This gives $D^+(\sqrt p\,x)\le\sqrt p(K-(1-x)z/2)$.
If $K\delta<e^{-I(\delta)/2}$ then integration up to first
contact with one keeps $x\le K\delta e^{I(\delta)/2}<1$ and
bounds $\int z$ uniformly, giving continuation as below.

For the second weight, while $x<2$ set $c=1-x/2$ and $F(x)=xe^{-x/2}$.
Completing the square bounds $-cz+a\sqrt{xz}$ by $a^2x/(4c)$.
Since $F'(x)=ce^{-x/2}$ and $p'=-a^2p$,

$$
 D^+\big(p^{1/4}F(x)\big)\le p^{1/4}K.
$$

If $K\delta<(2/e)e^{-I(\delta)/4}$, then $x(0)=0$ and
$p\ge e^{-I(\delta)}$ keep $F(x)$ uniformly below $F(2)=2/e$
up to any first contact with 2. Hence $x\le\theta<2$ throughout.
With $c_0=1-\theta/2>0$, use
$a\sqrt{xz}\le c_0 z/2+a^2\theta/(2c_0)$ in the original inequality.
Integration as in §1.1.5 bounds $\int z$ uniformly on every prefix, and
$y^2\le\theta z$ bounds $\int y^2$. Since $W_0(U)\le a+y$, the
forced discount has a positive lower bound. Uniqueness and
§1.3.16 now give attainment of $T$, a contradiction.

This estimates **attainment**. It leaves open how much we can
improve the joint estimate in (2) for the discount difference
and the endpoint distance.

## How long must we watch to decide positivity?

Opus pointed out a deadline. Set $E(u)=\|u\|_0^2$, $Y(u)=\|u\|_1^2$.
For initial state $a$ take

$$
 B(a)=1+\tfrac12\log\big(\max\{1,2.1E(a)\}\big).
$$

**Reaching $B(a)$ unforced is equivalent to lasting forever.**
First extend the argument of §1.1.7 to $b=X(u(0))<2$.
Before first contact with any number strictly between $b$ and 2,
the inequality there and $W_0^2\le XW_1$ make $X$ nonincreasing.
This excludes contact. Integrating again gives
$\int W_1\le b/(1-b/2)$, hence action at most $b^2/(1-b/2)$.
Section 1.1.2 gives continuation.

Now assume the coast reaches $B=B(a)$. Write $E(t),Y(t)$ for
the values along it. By §1.13.8,
$E'=-2Y\le-2E$, so $E(B-1)\le1/2.1$. On the last unit of time
$\int_{B-1}^B Y\le1/4.2$. Somewhere there $Y\le1/4.2$.
The **unrounded** lattice bound of §1.1.4 gives
$X^2\le(2519/150)Y\le2519/630<4$. Restart at that instant.

In the [accelerated experiment](acceleration.md) of §1.12 we can
therefore ask just about the date $B(a)$. By (10),

$$
 \lim_{\lambda\to\infty} T^{g_\lambda}_{0,B(a)}1(a)
 =K_{B(a)}1(a),\qquad
 K_{B(a)}1(a)>0\ \Longleftrightarrow\ G(a)>0 .
$$

The accelerated runs still need a **common positive floor** at
that date along arbitrarily large accelerations. Success at one
acceleration cannot decide the question. This test gives the sign
of $G$ and leaves its exact value to §1.12.8.

## What can we hide above a frequency cutoff?

Start from $A e_z\cos x$ with $A=40$. Section 1.1.8 gives total
action $A^2/2=800$. In Opus's example set $s^2=128$, $s>0$, and
add only high frequencies,

$$
 r_n^\sigma=s(n\sin x\cos ny,-\cos x\sin ny,\sigma n\cos ny),
 \qquad \sigma=\pm1 .
$$

We added the second sign as a control. Each field is divergence
free. Both signs give $X(r_n^\sigma)=2s$ and the same length in
every row. All these coasts are global by §§1.7.2 and 1.11.2.
Yet their limiting total actions are

| Initial change | Limiting action |
| --- | ---: |
| $\sigma=+1$ | $256+8^2/2=288$ |
| No change | $800$ |
| $\sigma=-1$ | $256+72^2/2=2848$ |

### Where the difference goes

Adapt the reference from §§1.5.4–5 on $0\le t\le1/n$, with
$\lambda=e^{-n^2t}$ and $b=-\sigma s^2/4$,

$$
 V(t)=\lambda r_n^\sigma+
       [A+b(1-\lambda^2)]e_z\cos x .
$$

The horizontal part has a stream function proportional to
$\sin x\sin ny$. Its Laplacian is a multiple of itself, so horizontal
self-advection is a gradient. The vertical part of the projected
nonlinearity of the ripple alone is

$$
 -\sigma n^2s^2\cos x\sin^2(ny)e_z .
$$

Its low term is $2n^2 b e_z\cos x$, just what the derivative of
the reference needs after multiplication by $\lambda^2$. The
remaining term has $X=O(n)$ before that multiplication because its
keys have length at least $2n$.

The horizontal heat rate differs from $n^2$ by one. The slow
wave has bounded amplitude, and §1.1.4 bounds the mixed term
in $X$ by $O(n\lambda)$. Thus the whole residual costs
$O(\int_0^{1/n}(1+n\lambda+n\lambda^2)\,dt)=O(1/n)$.
The endpoint tends in $X$ to $(A+b)e_z\cos x$ and the reference
action tends to $2s^2$, since
$W_0(r_n^\sigma)=s(n+\sqrt{1+n^2})$. Apply §1.1.3 and take the
logarithm of the positive limiting reading. The total action
tends to $2s^2+(A+b)^2/2$.

Alternating the two signs gives **no limit** for the reading,
even with the size of the ripple fixed. A prescription for the
phases matters. How small can we make the action by adding waves
above a given cutoff while keeping every slow row fixed? Can
several pairs share a wave to lower the cost?
