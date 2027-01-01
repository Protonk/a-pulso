# Worked answers for the workshop

Use the hints independently of the solutions. A reader who finds a
different argument should be able to say which facts it uses and
where each quantity is defined. The links point to the formal
results used in the paper. The exercises also ask for deductions
from those results.

## §1.1.1

**Hint.** What does the clock prescribe? What depends on the
velocity just after the change?

Repeat the force values. At $s$ the replay already differs on the
outgoing side of the jump. The Laplacian and transport term depend
on the new state. Continue the equation from that state, check
arrival at $H$ on this run and only then ask about the unforced
future of its endpoint. Arrival on the original run alone gives
no such certificate for the edit. That observation does not exhibit
a singular solution.

## §1.1.2

**Hint.** Which factor starts its clock at $H$? Which factor started
at time zero? What does a blank record say about the state at $H$?

Both fresh readings are $3/5$. The discounts are $1/2$ and $1/4$,
so the discounted readings are $3/10$ and $3/20$. The value
$G(b)$ answers the question starting at $H$.

A blank supplies no velocity or fresh reading. In particular it
does not supply rest, whose fresh reading is one. With arrival
independently certified, a genuine fresh zero means that the unforced
future from that state has finite lifetime. This is a conditional
interpretation. It provides no example of such a state.

**Try a change.** Replace the two copies of $b$ by equal velocities
at one location. A single value does not determine a field. Compare
rest with $e_z\sin x$ at $x=0$. Both give zero there and §1.1.2
gives different fresh readings.

**If the reader asks about exactly one point**, compare rest with
$
 (\cos y-\cos z,\ \sin z,\ 2\cos y-(1+\cos y)\cos x).
$
Each component has zero mean and is independent of its own
coordinate, so this smooth field is admissible. A zero forces
$z=0$ or $\pi$ and $\cos y=\cos z$. The last component is $-2$
in the $\pi$ case. At $z=y=0$ it vanishes only for $x=0$ on the
torus. Knowing the value at one location is a different premise
from knowing there is exactly one coincidence.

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

**A proposal to pass on.** “My endpoint gives $q(h)=3/10$ and
$x(h)=1/6$.” Each number is in its interval. Together they cost
$3/10+3/10=3/5$ against a price of $3/10$. Either extreme uses
the entire allowance.

At $E=3/5$, $x(0)\le1/5$ still starts the comparison. A contact
where $p(t)=E$ no longer gives a contradiction. Even before $h$
the facts supplied allow $p(t)=p(h)$. Without contact,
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

**Try a change.** Allow a second kick to differ. If only the edit
reaches that kick, does its price enter the bound? Try
[which run reached the kick](further.md#which-run-reached-the-kick)
before opening the [worked argument](solutions.md#which-run-reached-the-kick).

See [stability and residual comparison for a list](../../APulso/Payoff.lean).

## §1.6.4

**Hint.** Write the index of the cut and its clock time on
separate lines. What is the velocity at the end of the new coast?

The cut is fourth and the date is $H-h$. Changing $h$ could move
that date. The proof needs only that $2h\le H$ and that the earlier
construction can supply the desired family. It does not show that
the chosen values of $h$ actually vary. The prefix contributes zero
action and ends at rest. The replay therefore begins the old schedule
from the same state with the same discount. All families finish at $H$.

## §1.6.5

**Hint.** Write down the complete input to the reader for the two
returns. Could the midpoint serve both? As $\tau$ approaches $H$
from below, evaluate the exponent first, then its exponential.

Two of $2^n+1$ histories share a word. They have identical public
data too. The earlier construction gives one question on which the
answers differ by more than $2\varepsilon$. That question may be
chosen after the collision. With the same input the reader must
return the same number. The two acceptable intervals are disjoint.
At separation exactly $2\varepsilon$ they share the midpoint,
which would serve both. Two different questions would allow two
different answers.

For each width use the new positive ceiling $\min(\tau,H-\tau)$
to fit $2h$. During the wait the separation is controlled by
§1.5.7 and $1-g_R(s)\ge1-g_R(H-\tau)>2\varepsilon$, leaving
room for the two errors $\beta$. The fixed error
$R^2e^{-4H}/100000$ is no larger than any such $\varepsilon$.
As $\tau$ approaches $H$ from below, the time left tends to zero
but $e^{-4(H-\tau)}$ tends to one. The displayed $\varepsilon$
therefore tends to $R^2/100000$. At $\tau=H$ there is no room for
the final coast and the reader already knows both summands of the
edited endpoint $b+d$.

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

**Hint.** What replaces $4z_m$ in the Fourier series in §1.9.9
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
one reflection. The second test in §1.9.10 now gives the shear,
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

See [the three terminal tests](../../APulso/TracerPair.lean).

## §1.9.11

**Hint.** Reflect the observed set before deciding whether you have
missed an interval.

Write $Rr=\pi-r$. The union of $B$ and $R(B)$ is the whole period.
For $r$ in the second half use $Z_r=-Z_{Rr}$. Removing the two
endpoints leaves a dense union, so continuity completes the frame.
The two endpoint labels of $B$ are fixed by reflection on the circle.
Their lifted heights have to be zero.

But $R(A)=A$. Take a nonzero tent $g$ supported strictly inside
$(-\pi/2,0)$. The records $0$ and $g-g\circ R$ agree on $A$.
The second obeys the reflection law, vanishes at both ends of the
period and is nonzero at the peak of the tent. After removing the
middle third of $B$, put the tent inside $(-\pi/6,\pi/6)$ instead.

In general the necessary and sufficient condition is density of
$S\cup R(S)$ in $I$. Reflection and continuity prove sufficiency.
For necessity take a missed open interval and shrink it away from
the endpoints and the fixed points until it is disjoint from its
reflection. The same tent argument applies. This tests the information
in the symmetry and continuity alone.

See [the coverage criterion and invisible records](../../APulso/ThreadWindow.lean).

## §1.10.1

**Hint.** Differentiate the sum of the two reflected heights.

The derivative vanishes, so the sum stays at its value at the push.
For each pair whose partner is hidden, supplying that sum recovers
the partner by subtraction. Without the sum one can change initial
heights inside the hidden half by a continuous bump. All observed
heights and all speeds stay the same.

Now assume opposite push heights and keep only speeds and the one
height at zero. Compare zero initial heights with the tent difference
for $A$ in the preceding answer. Both initial assignments are opposite
and both vanish at label zero. The same speeds move the two sets of
tracers, preserving their initial difference. Even the whole height
trace at zero would miss it.

See [the pair sum](../../APulso/TracerPair.lean) and
[free placements](../../APulso/ThreadHistory.lean).

## §1.10.2

**Hint.** Before the push, what is the horizontal position of the
particle and how much of the vertical velocity does it sample?

The particle stays at $(r,r)$ horizontally, so the initial height
for the replay is $C_b\cos r$, where $C_b=\int_0^s b(u)\,du$.
Reflect the observed speeds to all labels and integrate them
from $s$ to obtain $D_r(t)$. Thus

$$
 Z_r(t)=C_b\cos r+D_r(t),\qquad
 C_b=\frac{Z_q(\tau)-D_q(\tau)}{\cos q}\quad(\cos q\ne0).
$$

Any clock works. A height error $\delta$ produces an error
$\delta\cos r/\cos q$ at $r$. Its greatest magnitude in each
frame is $|\delta|/|\cos q|$, attained at zero.

To see the failure when $\cos q=0$, take $b=0$ and compare it
with $c(t)=t^2(s-t)^2$ on $[0,s]$, zero elsewhere. The double
zeros make $c$ continuously differentiable and make $c'+c$ vanish
at both joins. Both velocities are zero initially and immediately
before the same push. From then on they have the same force and
the same replay velocity. But $C_c>0$, so their heights differ at
zero and agree at $q$. If the original profile is known, compute
$C_b$ directly. No height observation is needed.

See [the reconstruction and sharp error](../../APulso/ThreadHistory.lean).

## §1.10.3

**Hint.** Separate data at the join from the integral up to the join.

The speeds determine the same $D$ in both movies. Equal integrals
therefore give equal positions, including the known horizontal
coordinates. Equal values and derivatives at the push allow different
integrals. The profiles $0$ and $c$ above agree to first order at
the push and give different heights. [Changing the earlier
profile](../../APulso/ThreadPrefix.lean) can realize any difference
of integrals.

## §1.10.4

**Hint.** Move the earlier integral by exactly one turn.

Apply §1.10.4 with $L=2\pi$ to any original profile. At every
clock label zero moves by one whole turn, while $\pi/3$ moves by
$2\pi\cos(\pi/3)=\pi$. All speeds are unchanged. Thus even the
positions on the torus can differ elsewhere despite agreement of
the entire circular trace at zero.

See [the shift of the whole movie](../../APulso/ThreadHistory.lean).

## §1.10.5

**Hint.** After subtracting the known increments on the circle,
what would changing the earlier integral by $2\pi$ do at $\pi/4$?

With only $q$, shift the integral by $L=2\pi/\cos q$ if the
cosine is nonzero. If it vanishes, take $L=1$. The whole circular
trace agrees while the lifted height at zero changes.

With labels zero and $\pi/4$ we know the residues of $C_b$ and
$C_b/\sqrt{2}$. A difference of two solutions would be $2\pi n$
and would satisfy $n/\sqrt{2}=m$ for integers $n,m$. Irrationality
forces $n=0$. This is exact uniqueness. To test stability take
large $n$ for which $n/\sqrt{2}$ is very close to an integer.
§1.10.7 constructs such $n$ by putting fractional parts in short intervals.
The shift $2\pi n$ preserves the first residue, changes the second
arbitrarily little and changes the lifted height at zero without bound.

See [the circular experiments](../../APulso/ThreadTurns.lean).

## §1.10.6

**Hint.** Change the earlier integral by $99$ turns. At the other
label, how far short or long of $70$ turns are you?

Apply §1.10.4 with $L=198\pi$. At zero the circular trace is
identical, but $198\pi>198(31/10)>600$. Put $x=99/\sqrt{2}$.
Since $x^2-70^2=1/2$ and $x>70$,

$$
 0<x-70=\frac{1}{2(x+70)}<\frac1{280}.
$$

The second difference exceeds $70$ turns by less than
$2\pi/280<1/40$ radian. It is strictly positive after subtracting
those turns, so exact readings distinguish the profiles.

See [the worked Lean solution](NinetyNine.lean). The same velocity
path appears in both replay hypotheses.

## §1.10.7

**Hint.** An interval shorter than a full turn avoids coincident
readings. How short must it be for the difference of any two
representatives to give the shorter arc length?

Choose $\cos q=1/K$ with $K=\max(1,2M/\pi)$. Subtract the known
increment on the circle. The possible representatives $C_b/K$ lie
in $[-\pi/2,\pi/2]$. Take the principal representative and multiply
by $K$ to recover the integral, then use §1.10.3.

For two such movies, $d=|C_b-C_c|/K$ because the possible
representatives are at most $\pi$ apart. The largest height
difference is $|C_b-C_c|=Kd$ at label zero. To test any other
marker, start with one replay and use §1.10.4 twice to realize
$C_b=M$ and $C_c=-M$. Their lifted difference at zero is $2M$,
but their circular distance at any marker is at most both $2M$
and $\pi$. Every uniform factor must therefore be at least $1$
and at least $2M/\pi$.

**Check your distance.** For $M=3\pi/4$ and $q=0$ the allowed
interval has width $3\pi/2<2\pi$, so exact recovery works. At the
extremes the two arcs have lengths $3\pi/2$ and $\pi/2$. The
ratio is $3$. This is the worst case for this marker. If the
lifted difference at zero is $x\le\pi$, then $d=x$. For
$\pi<x\le3\pi/2$, we have $d=2\pi-x\ge\pi/2$ and $x\le3d$.
A marker with $\cos q=2/3$ improves the factor to $3/2$.

See [the optimal placement](../../APulso/ThreadRange.lean) and
[§§1.10.8–9](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-fit-possible-readings-into-semicircle).

## §1.12.7

**Hint.** Which endpoint do you know before you choose the acceleration?
What does your test report there? Which discount multiplies the other reply?

### Two ways to ask

Write $b=S_ta$ and $m(v)=\min(1,3X(v-b))$. The printed test uses the
forced endpoint $c$. Under the changed promise the threshold for
that test could exceed the acceleration that produced $c$.
We already know $b$ and can write down $m$ in advance.

**One and distance.** Fix $\alpha>0$ and use $1$ and $m$ with
$r=(\eta/2)\min(1,\alpha)$. The first test gives arrival with
$q>p-r\ge\eta/2$. The second gives $q\,m(c)<r$. Hence
$m(c)<\min(1,\alpha)$, ruling out the cap and giving $3X(c-b)<\alpha$.

**Distance and nearness.** Can we use the original error allowance?
Take $r=\min\{\alpha,\eta\min(1,\alpha)\}$. Pair $m$ with $1-m$.
Both are stable. Their unforced replies are $0$ and $p$.
The forced reply for nearness is greater than $p-r\ge0$.
A missing endpoint gives zero even for nearness, so we have arrival.
Put $d=m(c)$. We know
$$
 qd<r,\qquad q(1-d)>p-r.
$$
For $q\ge p$ the first gives $pd<r$. For $q<p$ the second gives
$p(1-d)>p-r$, again $pd<r$. Since $r\le p\min(1,\alpha)$,
the cap is excluded and $3X(c-b)<\alpha$.
Add the test with one to obtain $|q-p|<\alpha$ as well.

The [checked argument](Centre.lean) starts with those two replies and
recovers an attained forced run and the weighted distance bound.
Both constructions choose tests for a fixed $b$. For two fixed
coasts take the larger of their thresholds. The same works for
any finite list. The finite maximum argument ends here. Ask the
[question about all coasts](further.md#can-the-threshold-depend-on-the-test)
before opening the solution.

### A proposal to pass on

“I used one and distance. For $r<p$ I know $q>p-r$ and $q\,m(c)<r$.
So $X(c-b)<r/[3(p-r)]$.”

Try the two inequalities alone with $p=1$, $r=3/4$, $q=3/10$ and
$X(c-b)=2$. The errors are $7/10$ and $3/10$. The claimed upper bound
is $1$. Every distance at least $1/3$ gives the same second reply.
At $r=p/2$, however, $q>p-r=r$ and the cap would violate the strict
error bound. These numbers test the inference without assuming a
fluid realization.

## §1.12.8

**Hint.** Name the two records you are comparing. What happens with
$t$ fixed and $\lambda$ increasing? Which infimum uses just one
$\lambda$ and asks about every $t$?

Use only the constant one. Write $v_\lambda(t)$ and $u(t)$ for the
two replies at a fixed starting state. A single threshold for one
gives $u(t)-\varepsilon/2\le v_\lambda(t)\le u(t)+\varepsilon/2$
on the whole half-line. Taking infima bounds $F_\lambda$ between
$G-\varepsilon/2$ and $G+\varepsilon/2$. The error is strictly below
$\varepsilon$. We never had to choose a minimizing date. The same
threshold works for every state.

With a separate threshold for each date, fix $t$. For every
$\lambda\ge t$ the observed prefix includes $t$, so passing to the
limit gives $u(t)\ge1/2$. Now take the infimum to get $G\ge1/2$.

For the other direction take $u(t)=1$ and
$v_\lambda(t)=\exp[-\max(0,t-\lambda)^2]$. Every finite film shown
is identical to the reference through its cutoff. Each individual
forced record eventually approaches zero, so $F_\lambda=0$ for all
$\lambda$. These numerical records test the inference. The printed
argument for actual flows has uniformity over dates.

## §1.13.7

**Hint.** Two seconds remain. Would a guarantee of more than
one second suffice to reach the horizon? What about a guarantee
of more than two?

At $t=H-N^{-2}$ the remaining time to the horizon is exactly
$N^{-2}$. If $Y(t)\le N/16384$, the estimate gives a coast lasting
strictly longer than that, contradicting maximality of $H$. Thus
$Y(H-N^{-2})>N/16384$ for all sufficiently large integers $N$.
In general the guarantee $T>m^{-2}$ covers $h$ whenever
$m^{-2}\ge h$, or $m\le 1/\sqrt h$. Rounding up can shorten the
guarantee too far.

The sampled readings alone give unboundedness on every terminal interval.
The restart estimate gives more. Fix $N$ and apply it again at
**any** attained $r$ with $H-N^{-2}\le r<H$. A coast lasting more
than $N^{-2}$ would reach $H$ from there too. Thus $Y(r)>N/16384$
throughout that interval. Given any target, take $N$ large enough
that $N/16384$ exceeds it. This proves $Y(r)\to\infty$.
Meanwhile $E$ is nonnegative and nonincreasing, so it has a finite
limit. A limit of this one number alone does not establish
convergence of the velocity field.

## §1.13.8

**Hint.** A lower bound on $Y$ throughout $[b,t]$ would spend how
much energy? For the final step, differentiate a difference of
$Y$ and a multiple of $2s-E(s)$.

As $N\to\infty$, both endpoints $b,t$ approach $H$, so
$E(b)-E(t)\to0$. If $Y\ge N/32768$ on all of $[b,t]$, then
$E(b)-E(t)=2\int_b^tY\ge (t-b)N/16384$. For $N\ge4$,
$t-b\ge1/(4N)$, giving a fixed positive energy drop, a
contradiction. Choose $r$ with $Y(r)<N/32768$. At $t$, §1.13.7
gives $Y(t)>N/16384$, so the rise is strictly larger than
$N/32768$. Since $r\ge b$,
$$
2(t-r)+E(r)-E(t)
\le 2(t-b)+E(b)-E(t)\longrightarrow0.
$$
For large $N$ the rise exceeds $CN$ times this expression.
Therefore $Y-CN(2s-E(s))$ increases from $r$ to $t$. Its
right derivative is positive at some $s\in[r,t)$. Subtract the
line joining the endpoint values. If the minimum of the remainder
is negative, a minimizer lies inside. If it is zero, take $r$.
The right derivative there is nonnegative, so adding back the
line gives at least its positive slope. A straight line attains
equality everywhere. Since $E'=-2Y$ and
$Y'=2(P-D)$, this says $2(P-D)-2CN(1+Y)>0$. The point lies in
$[b,t)$, strictly before the high reading at $t$. This distinction
matters even for a polynomial. On $[0,1]$, $3x-2x^2$ rises from
zero to one, yet its derivative at one is $-1$.

## §1.13.9

**Hint.** Sum the upper bound only over rows with positive $g_k$.
What happens to the sum when you include nonpositive terms?

At the derivative witness $s$ from §1.13.8, with $s<t$,
$$
CN(1+Y)<P-D=\sum_k|k|^2g_k.
$$
Each positive summand is at most $EY$ and each nonpositive
summand can only lower the total. If there are $m$ positive rows,
then $0<P-D\le mEY$. In particular $EY>0$ since both factors
are nonnegative and a finite sum of zeros cannot be positive. Thus
$$
m>\frac{CN(1+Y)}{EY}.
$$
At these dates $E,Y>0$ and $E\le E(0)$, so the lower bound is
at least $CN/E(0)$. It exceeds one for $N>E(0)/C$, without
a separate lower bound on $Y(s)$. The count concerns one
instant only. It says nothing about whether those rows
were growing earlier or will keep growing later.

## §1.19.15

**Hint.** Follow the shorter path from row $-2$ to one of the
two factors in $D$. Which term in the equation for that factor
would your partner drop?

At zero $c_{-2}=0$, so the truncated calculation still gives $d_1$.
But $c_{-2}'(0)=-i c_{-1}(0)$. It enters $c_{-1}''(0)$ and hence
$d_2$. For example, take $a=w=1$, $b=0$. The missing contribution
to $d_2$ is $-[a,w]=-1$. The [five readings](../../APulso/ThreeRows.lean)
keep these paths through initially empty rows.

## §1.19.16

**Hint.** Start with $a=1$. Can the initial left input point
directly against the recipient?

Take $a=1$, $w=-1$, $b=0$. Then $D(0)=-1$ while $D'(0)=3$.
Continuity keeps the effect negative for a short time. The
[combination](../../APulso/ThreeRows.lean) detects motion without
identifying the first nonzero sign. If the first four readings are
zero, the fifth alone gives $26(|a|^2+|b|^2)/7$.

## §1.20.1

**Hint.** Add the two outer columns in each launch. Which factor
of two comes from the definition of $g$ and which from Taylor's
formula?

The two readings start at $200,100$ and their derivatives are
$2(-600)=-1200$ and $2(-200)=-400$ in both launches. Either
neighbour alone distinguishes the signs by its first derivative.
For the middle the difference of second derivatives of the squared
amplitude is $2(8000)$. Thus the difference is
$8000t^2+o(t^2)$, positive for sufficiently small positive times.
This calculation gives only a local ordering.

The positive launch minus the negative launch gives $2000(b-a)$
on the changed meter. Exactly the equal weights hide the sign.
With weights $1,5$ the readings are $1400$ and $-6600$.
These are gains, with one copy of each neighbour.

## §1.20.2

**Hint.** Which terms of $D$ disappear? Include the conjugate.

The production drop is $8000\sigma$. The loss drop is
$2\cdot 2^2\cdot100=800$. Thus the first meter reads
$2(8000\sigma-800)$, giving $14400$ or $-17600$ respectively.
Halve its reading and add the sum of the deleted
$\lambda_k^2|u_k|^2$ to recover the second meter.

## §1.20.3

**Hint.** Which sum telescopes? How often does the same pair enter
the signed sum?

The restored experiments give $3P=24000$ since each pair appears
twice in $6P$ and its two deletion readings agree. The successive
drops telescope to $P-0=8000$. Filing the restored readings twice
gives $48000$. The launch has finite support and empty rows
contribute zero.

For infinite sums, cancellation can bound a difference even
when the pieces diverge (subtract two copies of $1$ at each
index). The observer weight has its own absolute bound using
$\|u\|_3\sqrt E$ and summability of $x_k$. Subtraction from the
absolutely summable difference now controls the other weight too.

## §1.20.4

**Hint.** Which two gaps are you comparing? The two unit jumps
share one shear coefficient.

Here $d=3,e=5$, so $3+8c=0$ gives $c=-3/8$. At the last row
$w_z=5/8$ and $\mathcal R_z=2(5-3)=4$. Both readings are nonzero
there, even though $P=2(3+5-3)=10>0$. The second outer condition
would require $c=-5/8$. Taking $a_1=1$ gives both unit transfers
and $a_2=3i/8$ gives $\operatorname{Re}(i(-i a_2)i)=-3/8$.
Include conjugates and set the other shear coefficients to zero.

## §1.20.5

**Hint.** Compare the cubic work with the quadratic loss in each
row before summing. Which launch changes when $M$ changes?

At $r=163$, $g_7=r^2(r/2-50)>0$, whereas $g_5=-26r^2$ and
$\mathcal R_5=96r^3$. Every growing key has positive work and
hence zero redistribution here. The proposed sum is zero.
Meanwhile $P-D=(48\cdot163-7552)r^2=272r^2>1+214r^2$.
The evidence concerns launch dates across a family of global
coasts. It gives no recurrence assertion along one coast.

## §1.20.6

**Hint.** Bound the sum of amplitudes on any list of the
prescribed size first. What is the threshold on that sum?

Choose $L=2$, $B=2E(a)$. At the selected date every list of
at most $2N$ keys has $X^2\le 2NE(a)$ and hence $A<6P/4$,
which bounds even the absolute value of the signed contribution.
For $N^2$ keys the same reasoning only gives $N^2E(a)$, so it
cannot furnish the required fixed $B$ from the size alone.
An independent bound $X^2\le BN$ with $B$ fixed in advance
suffices even for an infinite list.

## §1.20.7

**Hint.** Draw each individual zero set. Then intersect their
interiors.

The zero sets are $[s-1/n,s+1/n]$. Their interiors all contain
$s$ and intersect in just $\{s\}$. For ten readings take the
smallest of the ten radii and use an open interval of that radius.
The example tests the inference from continuity and avoidance of
boundaries. A common interval for infinitely many rows needs
another argument. These scalar functions are model readings,
with no assertion that a coast realises them. Revisit this
after §1.20.16. For the coast, analyticity gives the entire
interval $(0,H)$ for every zero at the selected date.

## §1.20.8

**Hint.** Count the keys on the list immediately before requesting
another pair. What does conjugation preserve?

With $0,2,4,6,8$ exclusions we get five different pairs. Each
witness has nonzero amplitude, hence nonzero key, and its opposite
has the same amplitude history and deletion reading. This certifies
ten signed keys. The theorem supplies the same $b,s$ for every
list. Each pair has a growth date before $s$, possibly different
from another pair's. As far as §1.20.8 goes, zero work at $s$
is an additional hypothesis. Were it to hold for a finite
collection, intersecting their intervals would give a common
interval of shrinking with positive redistribution.

After §1.20.16, ask again. None of these witnesses can have
zero work at this particular $s$. Each grew earlier.

## §1.20.9

**Hint.** Start with all remaining keys. How much room is there
between their contribution at zero tolerance and $6P/(2L)$?

Call the gap $h>0$. Choose a finite list so the remaining tail of
$\sum |\mathcal R_k|$ is less than $h/2$. On the list choose
$\delta>0$ smaller than all the positive ratios $|w_k|/c_k$
with both entries positive. If there are none, any positive
$\delta$ works on the list. Zero scales admit only exact zeros.
The list now contributes at most the zero-tolerance sum. Even
with the tail the bound holds for the entire remaining set,
hence for every subset by nonnegativity.

If the remaining absolute sum is at least $6P/(2L)$, choose
$c_k=|w_k|/\delta$ after hearing $\delta>0$ and take the whole
remaining set. Every key passes. The analyticity proposed here
and proved in §1.20.16 leaves no key to set aside, so at this
positive-production date the absolute sum is at least $6P$.
Analyticity still leaves this freedom to rescale.

## §1.20.10

**Hint.** Evaluate $(0,m,0)\cdot u_p$ before summing anything.

The flow has zero $y$ component, so the factor vanishes for
every input and every $m$. All these rows evolve by heat from
the same initial coefficients. They give identical records.
Deleting the horizontal shear leaves zero production in both
coasts. The signed drop in the positive launch is $8000$ and
in the negative launch it is $-8000$. Continuity preserves
both signs for some common positive time. Neither the duration
nor an ordering forever follows from that argument. See the
[two shear histories](../../APulso/WindWork.lean).

## §1.20.11

**Hint.** Compare the supremum of the sum with the sum of the
individual suprema. When does each pulse peak?

The largest simultaneous sum is $1$, attained at the peak of
the first pulse. Only one pulse is nonzero at a time. A common
bound must have entry at least $1/n$ for every $n$, so its
sum diverges. These are scalar test signals. For the coast the
$H^2$ bound on the nonlinear input provides $|k|^{-2}$ and
integrating the heat factor provides another $|k|^{-2}$.
This gives [a summable bound](../../APulso/TimeCoast.lean)
even after taking a supremum in time separately for each key.

## §1.20.12

**Hint.** How can you make the integrand constant along the ray?

Take a unit vector $e$ and
$f_k(s)=|k|e^{i(1-s)\tau |k|^2}e$. The exponentials cancel,
so the integral including its prefactor has length $\tau|k|$.
At $z=i\tau$ the inequality $|z|^2<2R\Re z$ is impossible.
This defeats the estimate for arbitrary inputs on that ray.
For a fluid example one would have to obtain the chosen inputs
from the coupled convolution along a solution. No such
realisation has been shown.

## §1.20.13

**Hint.** Evaluate $m+\eta p^2$ at $p=2m$.

The value is at most $m+4\eta m^2\le2m$. The nonnegative
bounds therefore still increase to a summable sequence by
the [majorant argument](../../APulso/TimeMajorant.lean).
This iteration takes place on scalar sequences. It imposes
no monotonicity on the complex velocities, and a bounded
sequence need not converge. We still need to control differences
between the velocity iterates.

## §1.20.14

**Hint.** Keep $z$ fixed inside the disc. What is $z f(sz)$?

It is $1/s$. The truncated expression is $\log(1/\theta)$ and
has no finite limit. Existence of a primitive only supplies
the difference at two interior points. For the function
on the page, boundedness controls the missing piece uniformly
by $2RC_k\theta$. The [ray calculation](../../APulso/TimeContinuationStep.lean)
uses this bound before taking the limit.

## §1.20.15

**Hint.** Track the factor $2\eta\sum M_p$. In $z$ coordinates,
what date is the centre of the disc?

At $1/4$ the bound gives at most $1$, which does not ensure
contraction. At $1/5$ it gives at most $4/5$, which suffices
for both geometric limits. This comparison does not show
divergence at $1/4$.

With $b=t$ the date corresponds to $z=0$, a boundary point.
Use $b=t-R$ with $R$ chosen after the prefix bound and small
enough to keep $[t-R,t+R]$ inside the prefix. The date then
corresponds to $z=R$. The given coast satisfies the same real
integral equation, so the contraction drives the discrepancy
from this particular coast to zero. Compare the [two uses of
the estimate](../../APulso/TimeContinuation.lean).

## §1.20.16

**Hint.** Give each rational date its own linear function.
For the launch reading, compare the work with the gain at zero.

Let $f_q(t)=t-q$ for rational $q\in(0,H)$. Each zero is
isolated for its own function. The union is countable and
dense. Every subinterval has both exceptional and ordinary
dates. This tests the inference from countability alone.

The launch reading gives $w_k(0)\ge g_k(0)>0$. If work
vanished on an interior interval it would vanish throughout
$(0,H)$ by analyticity. Continuity of work at zero rules
this out. No analytic extension through launch is needed.
See [zeros of the work](../../APulso/WorkZeros.lean).

## §1.20.17

**Hint.** Suppose there were only $N$ successful keys and
put exactly those keys on the list. In a separate trial take
$c_k=|w_k(s)|/\delta$.

The bound holds for every list at the chosen tolerance, so
the proposed list still leaves a witness outside. There must
be at least $N+1$ signed keys meeting the three conditions.
A preselected key can itself be placed on the list since $N\ge1$.
Different keys may have grown at different dates. The scales
in the hint admit every key into $Z_\delta$ for the announced
$\delta>0$, defeating this test if that choice is allowed.
The [joint estimate](../../APulso/VisibleWork.lean) gives
a tolerance after choosing one date and the scales. It gives
no common positive lower bound on tolerances at later dates.

## §1.20.18

**Hint.** Compute both endpoint values of $f$. For the second
experiment compare the two discount factors before choosing $U(b)$.

Here $f(b)=1/2$ and $f(s)=1$. Take level $3/4$. After a first
crossing the function might fall through zero. After the last
crossing it stays positive, which supplies the bound on $U(z)$
through the visit. A rising value of $f$ alone would not supply it.

Keep $U(s)=2$ and the same discount, and take $U(b)=8$.
The full rate leaves $8/16=1/2<1$ while the slower one leaves
$8/4=2$. The signed integral with factor two still exceeds one.
The two numbers test the implication between endpoint inequalities.
They supply no fluid trajectory.

## §1.20.19

**Hint.** Cancel common factors before using the numbers.
Which pair of sequences enters each Cauchy–Schwarz bound?
At which date do you add the squared entries?

The ratio of the energy estimate to the slope estimate is
$m^2 E(b)/Y(b)=300/15=20$. With separate earlier dates, neither
squared sum need be bounded by its largest value at a single
date. For example, put a one at $(j,j)$ and zeros elsewhere
in a table of $n$ rows and $n$ earlier dates. Every column has
squared sum one. Reading each row at its own peak costs $n$.
This tests the summation step alone.

## §1.20.20

**Hint.** Fix the date and the scales. Put the remaining choices in
order. Inverting a positive number reverses inequalities.

One tolerance works for every allowed list and window at that
visit. Either choice may affect the key, and the earlier time
of positive work may depend on the key. The proof gives no
common tolerance across visits.

With $m=\lfloor c\sqrt N\rfloor$, the lag $2/m^2$ is at least
$2/(c^2N)$, with equality only when $c\sqrt N$ is integral. For
$c\sqrt N\ge2$ we have $m\ge c\sqrt N/2$, giving the upper bound
$8/(c^2N)$. To pay from the energy term alone we need
$$
104(2L)^2m^3 E(b)\le N
\quad\Longleftrightarrow\quad
E(b)\le \frac{N}{416L^2\lfloor c\sqrt N\rfloor^3}.
$$
The right side is of order $N^{-1/2}$. For example,
$E(b)\le 1/(416L^2c^3\sqrt N)$ would suffice since
$m\le c\sqrt N$. The fixed bound $E(b)\le E(0)$ gives no such
decay. This is the price of this particular estimate. Whether
the shorter window always exists remains open.

## §1.42.1

**Hint.** Which run would need the ace if the ten came?

A–2–3 and 10–J–Q–K give 46. Moving the ace high would strand
the two and three. The ten is worth more on its face, but
the four alone raises the best score to 54. With both, play
2–3–4 and 10–J–Q–K–A for 64. Compare
[`Ace.seven` and `Ace.continuations`](../../APulso/Ace.lean).

## §1.42.2

**Hint.** Keep a finger on the empty position at the cut
while you move the other hole. Does it have to move yet?

One end of the full suit is empty. Taking out the four adds
a second vacancy. With the four out, low is compulsory. With
the jack out, high is compulsory. At each of the six missing
ranks from five to ten both placements work. The switch can
occur at any of seven transitions. No one of them is forced.
In the longer walk, missing three and missing queen each rule
out both placements. Compare [`Ace.must_change` and
`Ace.choose_change`](../../APulso/Ace.lean).

## §1.42.3

**Hint.** Add across a row before throwing away a negative value.

With I, all three totals are zero. Dividing earns ten.
With II, A keeps five, B gives five and C breaks even. Dividing
earns five. C contributes the same in each case. A supplies the
difference because its second entry in I undoes its first.
A constant square has no effect on [the score](../../APulso/CutSplit.lean).
It would disqualify A in the [four tests](../../APulso/CutPeak.lean)
of §1.42.6.

## §1.42.4

**Hint.** Leave two readings in place and move a third to
a new label each time.

Use $3,-5$ on the first two labels. Put $2$ on label $n+2$
at step $n\ge1$, zero elsewhere. Each list sums to zero and
the absolute sum is ten. At every fixed label after the first
two the limit is zero. The row limits have signed sum $-2$
and absolute sum eight. With thirteen labels a limit commutes
with both sums, so neither discrepancy could occur. This tests
the bookkeeping of [the two limits](../../APulso/CutShort.lean).
Constructing such readings by a motion is a separate question.

## §2.1

**Hint.** Is escaped volume a measurement of the current? At what
other waits have you actually observed a spill?

The clock runs from the start of the first stroke. The two dry
trials agree about the accumulated loss at $3.5$ seconds. Ask for
a different reading inside the pool at the same instant. For
example, in [the lab edition](../README.md#older-calculations)
open [the local console pool](http://127.0.0.1:8000/freeboard/?toys) and
run the following after the reader chooses a measurement.

~~~js
[0.75, 1.35, 1.36, 1.75].map(delay => {
  const run = freeboard.toys.returnStroke(delay, 3.5);
  const { escaped, energy } = run.pool.inspect();
  run.close();
  return { delay, litres: 1000 * escaped, energy };
})
~~~

The energy readings in the two dry trials are about $0.826$ and
$1.524$. One difference suffices to rule out identical water.
At $1.36$ seconds the loss is about $8.49$ litres, a little less
than $8.62$ at $1.35$. That check establishes the comparison for
one extra wait. The original three waits do not give a local
maximum or a monotonicity law.

## §2.2

**Hint.** Mark the moment of release, the first tick and the time
of the printed reading on a line. What part of the water does each
bead meet?

The two averages refer to water in the upper and lower halves of
one column through the pool at the red bead. The surface velocity
there is negative. All eight beads exchange momentum with patches
in both layers. One surface sample does not settle even the sign
of the torque. The still-water control stays at rest. In the
printed trial the hoop is at rest at release and moves forward
half a second later. A prediction about its first motion needs
an earlier measurement.

After the reader asks for times, try
[two releases from rest](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/toys.md#two-releases-from-rest).
Times below are relative to release. Speeds are in rad/s.

| Hold | Release | One tick ($1/120$ s) | $0.5$ s |
| --- | ---: | ---: | ---: |
| $0.25$ s | 0 | +0.034 | +0.308 |
| $0.50$ s | 0 | +0.019 | +0.226 |

Same initial water and bead positions, different times resisting
stationary beads. The shorter hold gives the faster turn at both
sampled times. Two readings do not establish what happened at
every intervening tick, or what another hold would do.

## §2.3

**Hint.** Which of the two terms survives longer? Could the entire
initial reading come from that term?

The positive contribution decays more slowly in the saved column.
The negative contribution initially outweighs it. As the two
shrink, their sum changes sign. A second column can start at the
same speed with a negative slow contribution and zero fast
contribution. It stays negative at every finite time.

In the [lab edition](../README.md#older-calculations), set
`const toys = freeboard.toys` and follow the [hoop trial](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/toys.md#get-the-water-to-turn-the-hoop)
through `const red = wheel.sample()[0]`. Use the saved depth.
Choose the mean and half-difference so the fitted curve has just
the slow contribution. Verify the match at time zero before using
the later readings.

~~~js
{
  const m = 2 * red.surface / Math.PI;
  const slowOnly = { h: red.h, m, s: (Math.SQRT2 - 1) * m };
  console.table([red, slowOnly].map(sample => {
    const start = toys.coast(sample, 0);
    return { surface: start.surface, fast: start.b, later: toys.coast(sample, 2).surface };
  }));
}
~~~

Both start at about $-0.282$ m/s. The two-second readings are
about $+0.074$ and $-0.235$ m/s. Each call uses a saved profile
in isolation. A claim about the live pool would need a measurement
there, where water can move sideways and beads can exert forces.

**Keep the two layer averages instead.** For the two profiles at
the end of §2.3 subtract the first velocity from the second.
The difference starts at $3q\cos 3x+5q\cos 5x$ with $q=3/17$.
After a local time $\tau$ integrate each decayed cosine from
zero to $\pi/2$ and divide by $\pi/2$. The mean difference is
$$
       \frac{2q}{\pi}(e^{-25\tau}-e^{-9\tau}).
$$
It is negative at **every** positive time. An exact reading can
distinguish the profiles even before the first surface reverses.
The gap tends to zero both as $\tau$ decreases to zero and as
$\tau$ grows without bound. With a positive error allowance the
possible readings overlap near both ends.

**Try a change.** Can the magnitude of the sum grow while both
terms shrink? Take slow contribution $+1$ and fast contribution
$-1.282$ so the same surface speed is seen initially. In this
model both terms decay exponentially. When the slow factor has
fallen to $1/2$ the fast factor is $1/512$.
The new speed $1/2-1.282/512$ is larger in magnitude than
$-0.282$. This example concerns the isolated profile.

**When did the magnitude grow?** Take a profile with
slow and fast contributions $-0.324,+0.042$ m/s. The initial sum is
$-0.282$. At two seconds the magnitude is smaller. Is that how
it started? Try an observation before one second.

~~~js
{
  const slow = -0.324, fast = 0.042;
  const m = 2 * (slow - fast / 3) / Math.PI;
  const s = 2 * Math.SQRT2 * (slow + fast / 3) / Math.PI - m;
  const sample = { h: red.h, m, s };
  console.table([0, 0.3, 1, 2].map(t => {
    const { a, b, surface } = toys.coast(sample, t);
    return { t, a, b, surface };
  }));
}
~~~

At the saved depth the readings in m/s are $-0.28200$, $-0.28242$,
$-0.27723$, $-0.26171$. Both contributions shrank between the first
two measurements. Their sum grew in magnitude.

For an analytic check, with slow rate $k>0$ the two terms are
$a e^{-kt}$ and $b e^{-9kt}$. Their sum starts with derivative
$-k(a+9b)=-0.054k$. A later reading on its own misses that initial
change. The [column formulas](../../examples/Water/Station.lean)
recover the two contributions from the mean and half-difference
used in the code. At a fixed depth those two numbers suffice for
this isolated model. Other profiles can have the same averages.

The numerical replays of the original pool trials are also in
[check.mjs](../../examples/freeboard/check.mjs) and
[hoop.mjs](../../examples/freeboard/hoop.mjs).

## §2.4

**Hint.** Label each sum with a pair of locations and a time.
Which of these change between the first two measurements?

One row in, both tiles are ordinary. Their sum is $+0.007$ mm/s.
The columns have exchanged water with their neighbours during the
stroke. Repeat with ordinary glaze everywhere, keeping the stroke
and the observation time fixed. Both sums vanish to roundoff in
the [control](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/scuff.mjs).

The live sums are from two pairs at one time. The [reconstruction](../../examples/Water/README.md#two-opposite-columns)
uses one isolated pair at two times. We arranged opposite initial
profiles, identical fixed depths and two known, different rates.
An equal initial sum of zero alone would not establish those conditions.

## §2.5

**Hint.** Which readings come before the sweep along the long side?
Which come after it?

One common value in the two lists allows equal pushes. Swapping
sides reverses the sign of their difference. The first two runs
have disjoint lists. The aligned taps give a control with matching
lists.

In the last trial the first sweep carries about $0.00153$ m²/s,
yet the surface finishes within $10^{-12}$ m/s of zero. It moves
at about $+0.00636$ m/s a tick later. Turning the current in the
next row leaves the records unchanged. The settings $+0.25$ and
$-0.25$ give opposite signs even at tick five. Compare the
[three edited runs](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/decision.mjs).

## §2.6

**Hint.** Compare a first nonzero sample with a first sample over
a fixed speed. Check the other component of velocity at distance eleven.

At distance twelve, the tick count agrees and the elapsed time to
the [first nonzero sample](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/arrival.mjs)
falls by a factor of eight. The wait for 1 mm/s falls only from
0.150 to 0.125 seconds. The first trace is very small on the
finest clock. These times do not establish a physical propagation
speed. At distance eleven, on tick eleven the left station has
negative velocity along the strip while both transverse layer
velocities are zero.

## §2.7

**Hint.** First average $-1,3$, then average $1,1$. On the second
path, think of the whole list as readings of one polynomial.

Both pairs average to 1. Their products have opposite signs.
On the second path the seven speeds after rescaling give seven
absolute values of one cubic. Its square has degree at most six.
Any two cubics fitting these data have identical squares, so one
is the other or its negative. Zero samples never require a sign.
A common reversal changes neither the speeds nor the final product.
The [two pool runs](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/crossing.mjs) also
check the common clock assumption between the sample dates.

## §2.8

**Hint.** Write the new tip positions as $a+u$ and $b+v$. How far
has their midpoint moved? Where was the third displacement sampled?

Save the two tips and the independent speck at each tick. Subtract
the average of the two tip positions from the speck position.
The initial difference vanishes. In the [replay](../../examples/freeboard/traces.mjs)
the final difference has length about $0.028$ mm. Under the stated
rounding rule it lies between $0.0275$ and $0.0285$ mm. Even the
lower bound is positive. The speck has left the midpoint. It fails
the $0.02$ mm test and passes the $0.04$ mm test.

These are pool coordinates. To test visibility, measure at the
intended display scale and specify how a viewer could distinguish
the marks. The rounding interval describes the reported simulation
value. It gives no bound on the error from the choice of time step.

The new midpoint moves by $(u+v)/2$. Along a line, displacements
$1,3$ at the tips and $2$ at the speck all differ but preserve
the midpoint. A speck displacement of $4$ breaks the agreement.
Skipping the drawing leaves the two simulated tip positions intact
as long as the mark survives. The renderer reconstructs the join
from them. No third trajectory was present until we added one.

## §2.9

**Hint.** At the surface add all the speeds. In the energy,
which square changes when you push?

From $11.16$ mm/s we get $21.16$ with **+10** and $1.16$ with
**−10**. The first mode starts at about $-12.51$ mm/s. Its
magnitude falls in the first trial and grows in the second.
Energy falls with **+10** and rises with **−10**.

For a nonzero push, $(U_1+J)^2=U_1^2$ gives $J=-2U_1$, about
$25.02$ mm/s. With **+30** the first speed ends at about
$17.49$ mm/s, so energy grows. The [longer lists](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/sealed.md)
have $U_1<-11.97$ mm/s. This leaves both sides of $-15$ mm/s
possible on that evidence alone. At $-15$ the push of $30$
would break even.

## §2.10

**Hint.** How does the entire solution of a linear homogeneous
system change when you halve its initial data? Bound the largest
possible rise by putting all the initial energy into elevation.

A reading with $|A|\ge0.34$ m witnesses a touch or a crossing.
A dry last reading leaves the earlier dates open. The
[enclosure](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/rim.py) bounds the motion
between readings too. For at least eight modes the minus row
reaches the line between $0.66$ and $0.68$ seconds. The plus
row stays below it through one second.

With half speeds, $A(0)=0$ and
$$
 |A(t)|\le\sqrt{2E(0)/g}
 =\sqrt{\frac{1.12}{8(9.81)}
 (1.56^2+0.6^2+1+0.7^2+0.9^2)}<0.270\ {\rm m}.
$$
Both miss the original lines. With the lines lowered too,
$A(t)$ and the target heights have all halved. The first
encounter time for the minus row and the miss for the plus
row carry over.

## §2.11

**Hint.** Compare $(P-q)/c$ with $P/c$. Does closing the
outlet now undo the releases before sample $190$?

At sample $240$ both flows vanish. The plus row has collected
nothing and the minus row about $188.22$ ml per metre. At
sample $190$ the [minus trial](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/wall.mjs)
still gives about $0.001367$ m²/s.

Closing the outlet at the same arrival raises the level by
$q/c$, about $0.413$ mm. The sealed wave stands $0.424$ mm
above the open one. About $0.011$ mm remains unexplained by
the present flow. At $P=ch$ any $q\ge0$ leaves the surface
at or below the crest, so the outfall law gives zero.

## §2.12

**Hint.** Convert the old drop to metres before dividing.
Which term in the quotient contains that drop?

At launch the discharge vanishes and the quotient is undefined.
The lab console prints null. At ten microseconds the [two readings](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/opening.mjs)
are about $0.33509$ and $0.00082$ s/m. At first opening
the limit for all horizontal waves is $1/c$. For each fixed
horizontal list the limit is zero.

The old release adds $10^{-4}/10^{-6}=100$ s/m by itself.
At first opening the integral of earlier releases starts from
zero and is $O(t^{5/2})$. Resetting the clock at a reopening
leaves a history that can already lower the surface there.

## §2.13

**Hint.** Express $2W/c$ in sample intervals. Subtract the
release sample number from the observation sample number.

The trip takes about $3.022$ seconds, or $725.2$ intervals.
By sample $190$ even a signal sent at launch could not have
returned. A signal sent at $190$ can first return at about
$190+725.2=915.2$ sample intervals after launch, between
samples $915$ and $916$.

By $916$ there have been $726$ intervals since $190$ and only
$724$ since $192$. The first release can contribute by this
route. The second is too recent. The weir is dry at $916$
while the returning disturbance lowers the surface by about
$0.359$ mm. The discharged water stays outside.

## §2.14

**Hint.** Put the two distances end to end. Where does the
second one finish, and how old must the release be to get there?

At $20$ Hz, moving from five stations to fifty brings the
estimate from $174.30$ to $187.89$ ml per metre, close to
the outlet's $187.90$. Both use the same dated releases.

The two paths cover $[0,2W]$. Integrating $-T'$ gives
$V(t)-T(2W)$, leaving $T(2W)$ uncounted. For $t\le2W/c$
all the dates used in $T(2W)$ are at or before launch,
so the missing amount is zero. Even in the first second the
[raised crest trial](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/wall.mjs) at
$60$ Hz gives two zero counts. The surface clears the crest
between samples $47$ and $48$.

## §2.15

**Hint.** The response is linear. What does exchanging the
runs do to each factor of $e_i(Ke)_i$?

Six squares and five opposite pairs give $6w_0-5w_{40}$
for weights $w$ at the indicated delays. The [short sum](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/wall.mjs)
is about $-0.880$. Adding the four pairs at two trips, then
three, two and one at longer delays brings it to $+0.248$.

Both $e$ and its drop change sign. Each product stays the same.
The two root mean squares in the comparison are unchanged too.
The alternating list sums to zero, so the term involving the
square of that sum vanishes. The short sum still fails strict
positivity. The estimate uses the whole history.

## §2.16

**Hint.** Compare outlets within each row and clocks down each
column. In the refill, add the two new momenta before substituting.

At $120$ and $240$ Hz the differences between outlets are
$15.939-13.768=2.171$ and $11.780-10.312=1.468$ litres.
Halving the tick reduces the ordinary spill by $4.159$ litres
and the other spill by $3.456$. Both changes exceed either
outlet difference in this trial. These four readings leave
the accuracy of the corner law open.

The lower half supplies $Bl/d=0.01$ m²/s. This replaces
exactly what left the upper half, so $A'=0.20$ and $B'=0.49$.
Their sum has fallen from $0.70$ to $0.69$ m²/s. In general
$A'+B'=A+B-p$, which lets us check the loss even when the
upper reading stays fixed.

## §2.17

**Hint.** Track the height at the tip as well as its position.
For the packet, multiply each velocity by the volume it carries.

At ticks $67$ and $83$ record the tip's $y$ coordinate and its
height above rest. Locate the highest cell along the far half of
column $93$ at each tick. In [the collision](../../examples/freeboard/traces.mjs)
the tip moves away from the far wall while the maximum in column
$93$ moves towards it. The rise at the tip falls from about $96$
to $2$ mm. The tip can leave a ridge and stay bright.

The [packet](../../site/freeboard/runoff.js) keeps $4$ mL and
a sideways velocity of $(-3+3)/4=0$ m/s. Two releases with
zero sideways velocity give the same result. Keep the outward
speeds and heads unchanged. The packet alone cannot distinguish
the two histories.

## §2.18

**Hint.** The hoop acts first. For the gate distinguish what the
sensor reports from what the experiment orders the rim to do.

Keep the hoop push at tick $84$. In [the recorded continuation](../../waterworks/impulse_test.js)
the edited spill is $4.260$ mL smaller at tick $90$, then
$7.072$ mL larger at tick $91$. The excess reaches $666.119$ mL
at tick $180$. A prediction needs a deadline.

Without the dose let the sensor at lane $85$ control the gate.
It stays closed. Now impose the original openings without dye.
The [same discharge](../../waterworks/contrast.ml) returns at
lane $90$. In this trial the dose triggered the opening even
though none of the trigger dye appeared in that discharge.
