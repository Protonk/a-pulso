# Which side of the cut paid?

[§1.5.1](../paper/A-PULSO.md#151-recover-exactly-the-velocity-and-the-action)
says “We impose no computational restriction on the reader.”
Try keeping the questions in that section and giving the reader a
stopping rule.

There is a surprise. **Any finite set of one-kick replies from
a cut with positive past action, strictly within their error bars,
also fits a cut with no past action at all.** The water can arrive
carrying a wave that will pay the bill just afterwards.

Give the reader one upper bound on the present velocity and they
can find out how much was paid before the cut. They can recover
the velocity as well, to any specified accuracy in $W_{-1}$.
The setting of [this watch](water-clock.md) supplies such a bound.

Lean checks [the limit for each program](../APulso/AcrossCut.lean#L100-L126)
and [the same replies to a finite list](../APulso/AcrossCut.lean#L128-L148).
The explicit price, the argument about a reader who stops and the
recovery algorithm below are hand arguments. For another question
about handing an earlier date to a stranger, see
[the last reader](last-reader.md). We can also [try two cuts
without their dates](age-at-the-cut.md).

## What is on the table?

At an attained cut the velocity is $u$ and the action spent so far
is $A$. Put $p=e^{-A}$. Ask about an admissible kick $d$. The
answer is

$$
 R(d)=pG(u+d).
$$

Here $G$ is the [unforced observable](switch-off.md). The exact
table has unique maximum $p$ at $-u$. This identifies the pair
$(u,A)$ by the [two cancelling kicks](../connections/README.md#peak_recovery).
In particular if two records differ there is a question separating
them.

Let the reader choose a kick and a positive rational tolerance.
Give a rational reply within that tolerance. Let them adapt both
the question and the precision to everything they have heard. They
must stop after finitely many replies on each input and be right
for every permitted answer sequence. Allow as much arithmetic as
they want in between. They have no other record of the history.
In particular, the [public record of §1.5.2](../paper/A-PULSO.md#152-ask-one-question-after-erasing-the-instructions)
already contains the action and would give the game away. A
constant-one test at the cut would report the discount directly.

## Move the action across the cut

For an integer $k\ge1$ take the [cosine shear](../APulso/Shear.lean)

$$
 V_k=ak\cos(kx)e_y,\qquad a>0 .
$$

It has $W_{-1}=a$, $W_0=ak$ and total unforced action $a^2/2$.
For every state $b$, writing $D=W_0(b)$, we have

$$
 \boxed{\displaystyle
 |G(b+V_k)-e^{-a^2/2}G(b)|
 \le (3+8a+a^2/4)\frac{D}{k}.}
$$

Take $b=u+d$ and $a=\sqrt{2A}$ for $A>0$. For every fixed
question the table at $(u+V_k,0)$ approaches the table at $(u,A)$.
The peak of the first table stays at height one. Its location
stays distance $a$ from the old location in $W_{-1}$. Ask
$d=-u-V_k$ and the gap is $1-e^{-a^2}$. That question moves
with the wave.

Both cuts can be made at the same time from rest. At time zero
kick by $(2a/\sqrt3)\cos x\,e_y$. Coast for $\log 2$ and then
replace the remaining half wave by $u$ with a kick. This spends
action $a^2/2$. Or wait at rest just as long and kick by $u+V_k$.
The second history spends zero.

Run the reader on the first history, answering with less than half
the requested error each time. When it stops choose one $k$ large
enough for the entire finite transcript. The same replies are legal
on the second history, so the reader follows the same route and
stops with the same answer. With $u=0$, $a=1$, the actions differ
by $1/2$, the velocities by one in $W_{-1}$. This rules out, for
example, accuracy $1/8$ for the action alone.

There is a direction in which a search works. If $A<B$ we can
eventually demonstrate it. Enumerate rational trigonometric kicks
and refine their replies until a lower endpoint exceeds $e^{-B}$.
Density and continuity guarantee success. For a computable $B$
strict separation can be detected by refining the exponential too.
For $B\ge0$ no such reliable search can always certify $A>B$ from
these replies. Its finite testimony could come from a cut with $A=0$.

## Why the wave pays

Use two reference paths on $[0,h]$, the heat evolution $Z$ of
$b$ and $Z+V$ where $V(t)=e^{-k^2t}V_k$. Put
$U(t)=W_0(V(t))=ak e^{-k^2t}$. The nonlinear self-interaction
of $V$ vanishes. The [paired transport estimate](../paper/A-PULSO.md#114-pair-the-two-transport-terms)
bounds the two residuals in $W_{-1}$ by $D^2/2$ and $D^2/2+DU$.

Apply the [residual comparison](../paper/A-PULSO.md#113-the-price-of-a-residual)
to both. The total cost is at most $3hD^2+3D\int_0^h U$.
Replacing the joint discount by the product costs at most
$2D\int_0^h U$ by the triangle and reverse triangle inequalities
for $W_0$. Removing $V(h)$ from the endpoint costs at most
$3ae^{-k^2h}$ by stability of $G$. Finally the difference between
the wave's action through $h$ and its entire bill is
$(a^2/2)e^{-2k^2h}$. Exponentiating negative actions increases
none of these errors. Thus the gap is at most

$$
 3hD^2+5aD/k+3ae^{-k^2h}+(a^2/2)e^{-2k^2h}.
$$

Take $h=1/(kD)$ for $D>0$ and use $e^{-x}\le1/x$. For $D=0$
the shear formula gives equality of the readings. Only the
references need to exist through $h$.

The same convergence holds for each fixed finite program of kicks
and coasts **for the numerical payoff extended by zero on failure**.
Combine the kicks before its first positive coast and use $b$
after those kicks. For $D>0$ take $k$ large enough to split off
$h$ from that coast. Use the [stable remaining program](../paper/A-PULSO.md#126-carry-the-test-backwards-through-a-list)
as terminal test in [both comparisons](../APulso/Payoff.lean).
For $D=0$ use any fixed positive subinterval of the coast and
the bound before choosing $h$. Without a positive coast the
one-kick argument suffices.

[The Lean proof](../APulso/AcrossCut.lean) uses a different estimate.
Fix a short attained coast of $b$ of length $h>0$ inside the first
positive wait. For a single kick we can insert such a coast by
[restart](../APulso/Restart.lean). The two separate coasts have
[overlap cost](../APulso/Mixed.lean#L145-L150) at most $5Ma/k$,
where $M$ bounds $W_0$ on that short coast of $b$. At its end the
extra wave has $W_{-1}$ size $ae^{-k^2h}$ and its discount tends
to $e^{-a^2/2}$. The actual combined coast need never be assumed
to reach $h$.

The separate failure symbol in §1.5.1 is additional information.
An attained baseline program stays attained for large $k$ by the
same comparison ending in the constant one. At a failed baseline
the numerical estimate alone cannot distinguish failure from an
attained program with a very small discount. We leave that version
of the interrogation open.

## Give the reader a size

Supply a rational $M\ge1$ with $W_0(u)\le M$. The bound concerns
the present cut only. The reader still sees just the noisy answers
to one-kick questions. Here is a terminating rule for any requested
positive rational error $\varepsilon$.

Write $X=W_{-1}$. Pick an integer $L$ large enough that
$3M/L<\varepsilon/2$. Then choose a rational $0<\eta<1/10$ so small
that

$$
 3(L\sqrt{10\eta}+10\eta)<\varepsilon/2,\qquad
 10\eta<\varepsilon/2 .
$$

Make a finite list of candidates $v$ with $W_0(v)\le2M$, one
of them within $\eta$ of $u$ in $X$. To construct it, drop keys
at length at least $J>2M/\eta$. That tail costs at most $M/J$
in $X$. Round the remaining real and imaginary components on a
rational mesh fine enough for total length error below $\eta/2$.
Use one representative per conjugate pair, project onto the plane
perpendicular to its key and restore conjugacy. Projection is
rational and contractive. Enumerate the finite mesh in the box
of radius $M+1$, retaining candidates with $W_0\le2M$.
These sums of square roots of rationals permit algebraic comparison.

Ask about every $-v$ within a common error $\zeta$. Let $m$ be
the largest reply. Halve $\zeta$ and repeat until

$$
 0<\zeta\le\eta(m-\zeta).
$$

This stops since $p>0$ and $p(1-3\eta)-\zeta\le m\le p+\zeta$
by the candidate near $u$ and the Lipschitz bound on $G$.
Now $\zeta\le\eta p$. A maximizing candidate satisfies

$$
 G(u-v)\ge(m-\zeta)/p\ge1-5\eta .
$$

Consequently $-\log(m-\zeta)$ is between $A$ and $A+10\eta$.
Calculate it within $\varepsilon/2$. The coast from $u-v$ is
global with total action $I\le10\eta$.

To recover the velocity, write $z$ for that coast. At some
$0\le h\le L^{-2}$ we have $W_0(z(h))\le L\sqrt I$ by averaging.
This date is used in the proof only. Run the row formula backwards
at $0<|j|\le L$. The inverse heat multiplier is at most
$\mathrm e$ and the nonlinear term has $X$ at most $W_0(z)^2$.
Summing low and then high at launch gives

$$
 X(u-v)\le \mathrm e(L\sqrt I+I) + W_0(u-v)/L
         \le 3(L\sqrt{10\eta}+10\eta)+3M/L<\varepsilon .
$$

This reader can be very slow. It does have a finite list of
questions fixed by $M,\varepsilon$ before it sees a single answer.
Only the precision needs to adapt to how little discount remains.

## What was written on the watch?

At a tick the [waiting estimate](water-clock.md#why-a-wait-is-safe)
gives $W_0(u)\le9\alpha N/8$. The setting tells the incoming reader
how large to make the list. In fact, given the kick table at that
tick, recover $u$ to $X$ error below $\delta/(4N)$. Each coefficient
below $N$ is then known within $\delta/4$. Approximate its length
within another $\delta/4$ and round to the nearest $\delta$.
That supplies the very integers needed to set the watch again.

We have two different inputs available for this task. One reader
samples velocity. One asks questions about the entire unforced
future after a kick. The second access is a considerable gift.
No algorithm for generating those answers follows here. Even with
that gift, the scale carried forward from the preceding turn does
work that a finite conversation alone could fail to do.
