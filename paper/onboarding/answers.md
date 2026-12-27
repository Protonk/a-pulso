# Worked answers for the proof pages

Use the hints independently of the solutions. A reader who finds a
different argument should be able to say which facts it uses and
where each quantity is defined. The links point to the formal
results used in the paper. The exercises also ask for deductions
from those results.

## §1.2.4

**Hint.** Up to which time can you compare the two motions? What
would have to happen to the discount at a finite maximal time?

On the common interval $x(0)\le E/3=1/10$. At a first contact
with $1/3$, the left side of (1) would be at least $p(t)\ge3/5$,
but the right side is at most $3/10$. Thus (1) continues to apply.
It gives $q(t)\ge p(t)-E\ge3/10$. Breakdown at or before $h$
would force $q$ to approach zero. Hence $h<T_a$, and

$$
 |q(h)-3/5|+(9/5)x(h)\le3/10.
$$

In particular $3/10\le q(h)\le9/10$ and $0\le x(h)\le1/6$.

At $E=3/5$, $x(0)\le1/5$ still starts the comparison. A contact
where $p(t)=E$ no longer gives a contradiction. Even without contact,
$q(t)\ge p(h)-E=0$ permits the discount to tend to zero. The
criterion leaves arrival undecided.

See [the coast guarantee](../../APulso/TrackCoast.lean).

## §1.2.5

**Hint.** After contact, what interval contains both reports?

At first contact $|p-q|+p\ge\max(p,q)$, so both weights are at
most $E$. If $x(0)>1/3$ we already have $E>1$. Subsequent
discounted tests, including the failure convention, lie in $[0,E]$.
Two numbers in this interval differ by at most $E$.

Without contact and with $T_a\le h$, let $t$ approach $T_a$ from
below in (1). Then $p(h)\le p(t)\le E+q(t)$ and $q(t)\to0$.
Thus the reference report is at most $E$ and the other report is
zero. This includes $T_a=h$ without using a state at $T_a$.

Given $K_hG(a)=0$, use the stable test $\phi=1$.

| $K_h1(a)$ | Did the coast arrive? | What does the zero in the first test mean? |
| --- | --- | --- |
| $0$ | No | The extension on failure. There is no endpoint reading. |
| Positive | Yes | $G(S_h a)=0$. The unforced future from the attained state has finite lifetime. |

These are conditional interpretations. They give no example of
finite-time breakdown.

See [the terminal tests](../../APulso/Payoff.lean).

## §1.2.6

**Hint.** Choose a single test before you compare the two kicks.
Which motion is certain to reach the join?

Start with $\phi(u)=J_C(u+d)$. It is stable by translation.
The coast from the arriving state can serve as a reference of
zero residual when only one of two coasts arrives. When neither
arrives, both extended values are zero. Thus each coast preserves
stability, including inside $C$.

Apply (3) to $\phi$ and multiply by $w$. Then use stability at the
two states obtained by kicking the reference.

$$
 \begin{aligned}
 |R_a-wp(h)J_C(V(h)+d)|&\le wE,\\
 |wp(h)J_C(V(h)+d)-R_V|&\le3wp(h)D.
 \end{aligned}
$$

Hence $B=w(E+3p(h)D)$ works for every $C$. We never evaluated a
kick at a missing endpoint. If $R_V>B$, then $R_a\ge R_V-B>0$.
Every requested instruction in the first experiment succeeded.
Its final state has positive $G$ and therefore a global unforced future.

See [stability and residual comparison for a list](../../APulso/Payoff.lean).

## §1.9.6

**Hint.** Name the endpoint of the prefix on which the maximum is
taken. Where is the earliest point from which the tangent can be used?

If $F(c)\le0$ and $M_c>0$, take $b=c$. The negative peak
$x\in[s,c]$ and the tangent at $u=s$ give $x-s>L/2$, impossible.
Thus $F(c)\ge0$, and equality forces the entire prefix to be zero.
Both zero and a positive value can occur, for instance with $F=0$
and $F(t)=(t-s)^2$ respectively.

For the second question take $b=17/20$. If $M_b>0$, the peak
satisfies $F(x)=-M_b<0$. Since $F\ge0$ throughout $[0,3/10]$,
we have $x>3/10$. Thus $u=3/10$ precedes the peak and both the
value and the slope there are nonnegative. The bound
$6(x-u)^2\ge2$ contradicts $0<x-u\le17/20-3/10=11/20$, since
$6(11/20)^2<2$.
Thus $F$ vanishes through $17/20$. The weaker $x-u>1/2$ alone
would allow a peak in the last twentieth of this prefix.

See [the chord and the distance bound](../../APulso/Clamped.lean).

## §1.9.7

**Hint.** For each application, write the maximum multiplying $K$.
What happens to the direction of the bound when that maximum grows?

The proof uses the prefixes ending at $c$, at the first
$b\in[c,H]$ with $F(b)\le0$, and at $H$. These endpoints can
coincide. The bounds for all endpoints in $[c,H]$ suffice, provided
each bound holds on its entire prefix starting at $s$.

The final maximum alone does not suffice. Take $F(t)=-t^2$.
Then $F(0)=F'(0)=0$, $M_H=1/4$ and $F''=-2\ge-19/4$, yet
$F(1/2)=-1/4$. At $c=1/4$ the required inequality would be
$-2\ge-19/16$, which fails. This blocks the very first use of
the shorter prefix.

See [the proof by prefixes](../../APulso/Clamped.lean).

## §1.9.8

**Hint.** At which key does the original blue wave have its
coefficient? What is the value at that key in the shear?

The profile and its derivative vanish at the two ends of its
support. It is nonnegative and positive at $1/6$, before both
dates. The two values of $19H^2$ are $19/16$ and $19/4$, both
below eight. If $F$ vanished on a whole prefix, $Y_H\le6M_H$
would force $R_2=0$ there. The equation for $F''$ would give
$a=0$ before $H$, contradicting $a(1/6)>0$. Thus $F(H)>0$.

At $(1,0,0)$ blue's edited real vertical coefficient is
$C(H)=a(H)/2+4\operatorname{Re}z_0(H)=a(H)/2-16p(H)^2F(H)$.
At $1/4$ the profile has value $(1/4)^2(1/12)^2=1/2304$.

| Date | Original blue | Edited blue | Edited gold | Shear |
| --- | --- | --- | --- | --- |
| $1/4$ | $1/4608$ | $C(1/4)<1/4608$ | $0$ | $0$ |
| $1/2$ | $0$ | $C(1/2)<0$ | $0$ | $0$ |

Gold carries its vertical wave at $(0,\pm1,0)$. At $1/4$ it has
a nonzero vertical part, so $0<G(v^Y)<G(h)$. Substituting $C=0$
passes the inequality $C<1/4608$. This inequality alone cannot
certify a nonzero vertical field in blue. We have $0<G(v^X)\le G(h)$
by considering whether the vertical part vanishes. These comparisons
give no order between blue and gold.

At $1/2$ the substitution fails. Blue has a nonzero vertical part
and gold equals the shear. Therefore
$0<G(v^X)<G(v^Y)=G(h)=\exp(-8/e)$ at that date.

**Check at $1/4$.** Take the two total vertical fields

$$
 v_1=0,\qquad v_2=e_z\sin x\cos y.
$$

The second has keys $(\pm1,\pm1,0)$. Both fields have coefficient
zero at $(1,0,0)$, a change of $-1/4608$ from the original wave.
Yet $G(h+v_1)=G(h)$ and $0<G(h+v_2)<G(h)$ because $v_2$ is
nonzero and independent of height. Thus the weak upper bound is
sharp given only the coefficient drop and the allowed keys.

The [further questions](further.md) revisit the earlier date with
more information. See [the coefficient and survival theorems](../../APulso/ThreadSeparation.lean)
and [strict comparison](../../APulso/PlanarReading.lean).

## §1.9.9

**Hint.** Write each speed as a real linear function of the two
components of $L(r)$. On a window where you have just one equation,
try making $e^{i(r+d\cos r)}L(r)$ purely imaginary.

Put $x_r=r+d\cos r$. Since $-B=B$, both $r$ and $-r$ are visible
on this window. Write $L(r)=L(-r)=a+ib$ by evenness.
For $0<r<\pi/2$ the two reports give

$$
 \begin{pmatrix}
 \cos x_r&-\sin x_r\\
 \cos x_{-r}&-\sin x_{-r}
 \end{pmatrix}
 \binom{a}{b}=0.
$$

The determinant is $\sin(x_r-x_{-r})=\sin(2r)\ne0$. This proves
vanishing at both labels. Continuity fills in $0$ and $\pm\pi/2$.
We now know $L=0$ on $B$. Evenness takes us back into $B$.
To cover the other half use
$L(\pi-r)=\overline{L(r)}$, since $\pi-B=[\pi/2,3\pi/2]$.
Together the halves cover a period.

On $A$ the reflection $r\mapsto\pi-r$ stays inside the window.
It gives $U(\pi-r)=-U(r)$, so a reported zero just repeats itself.
For any real $d$, take

$$
 L(r)=(|\sin r|+i\cos r)e^{-id\cos r}.
$$

This continuous, even, periodic function has modulus one. Replacing
$r$ by $\pi-r$ preserves $|\sin r|$ and negates $\cos r$, giving
exactly $\overline{L(r)}$. On $A$, $|\sin r|+i\cos r=i e^{-ir}$,
so $e^{ix_r}L(r)=i$ and the whole window is silent. Yet
$U(-\pi/4)=2$. This example answers the question about continuous
amplitudes. Whether a replay could produce such an amplitude is a
separate question.

See [the reflected labels in the proof](../../APulso/ThreadTrace.lean).
The two windows are an exercise in using those symmetries.

## §1.9.10

**Hint.** What replaces $4z_m$ in the Fourier series on page 108
when the original wave is still present? Which quantity is sampled?

At $a(H)=2$ the original wave contributes $1$ to row zero. The
amplitude for the **total** vertical field is therefore

$$
 L(y)=\sum_m c_m e^{imy}=1+\sum_m 4z_m(H)e^{imy}.
$$

The other longitudinal band supplies the conjugate, since the
field is real. Thus $U(r)=2\operatorname{Re}(e^{ix_r}L(r))$.
The identity $(-1)^m c_m=\overline{c_m}$ gives

$$
 L(\pi-r)=\sum_m(-1)^m c_m e^{-imr}=\overline{L(r)}.
$$

Since $x_{\pi-r}=\pi-x_r$, we have

$$
 e^{ix_{\pi-r}}L(\pi-r)=-\overline{e^{ix_r}L(r)},
 \qquad U(\pi-r)=-U(r).
$$

The zero speeds on $B$ therefore give zero speeds on $\pi-B$.
Together these cover the whole diagonal. This step uses only
one reflection. The second test on page 109 now gives the shear,
so every $c_m$ vanishes and the fresh reading is
$G(h(H))=\exp(-8e^{2(s-H)})$. In particular,

$$
 0=c_0=\frac{a(H)}2+4z_0(H)=1+4z_0(H),
 \qquad z_0(H)=-\frac14.
$$

This conclusion is conditional on the report. It concerns velocity
at $H$. The change in height is an integral of earlier speeds. For
example, if there is time before the kick, adding a smooth bump to
$a$ supported between the start and $s$ leaves the velocity at $s$
and the subsequent drive unchanged. Before the kick label $0$
has $x=0$, so its height at $s$ changes by the integral of the bump.
The subsequent speeds are independent of height, so this shift
persists at $H$.

With zero kick the replay is the original motion. The excess is
zero, $h=0$ and $d=0$. The total vertical velocity is $2\cos x$,
so label $0$ has vertical speed $2$. This nonzero field gives
$0<G(v(H))<G(0)=G(h(H))$. The total coefficients and the speed
test still apply. Dividing the excess by the kick amplitude would
be undefined.

See [the three terminal tests](../../APulso/TwoThreads.lean).
