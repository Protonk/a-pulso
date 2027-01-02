# Can the older reader choose the question?

The second reader has yet to choose a date. The first is about
to lose access to the film. What can they leave behind?

On a nonzero unforced coast, **one question** will do if it can
contain a wait. The old reader chooses a positive rational duration
$\tau$ and a rational trigonometric kick $d$. At either cut ask

> If we coast for $\tau$, add $d$ and switch off, what is the
> discounted reading, counting everything spent since the start?

The old reading is strictly greater than the reading at **every**
later attained cut on that coast. The future reader can arrive
much sooner than $\tau$. The readings at two later cuts need
have no particular order.

There is a catch worth keeping in the foreground. The older
reader in this construction leaves **a means of refining the answer
to that one question**. Sealing any finite number of rounded
answers instead can cost the younger reader the ability to tell
how much action has already been spent, even to a fixed accuracy.

For a [shear of known orientation](#three-immediate-kicks-on-every-shear-of-one-orientation)
three immediate kicks work with no wait and no discount supplied.
For the separate task of [passing on agreement between watches](announce.md)
even one sealed number can suffice.

The wait runs in the [proposed continuation](../paper/A-PULSO.md#151-recover-exactly-the-velocity-and-the-action).
Neither reader sees a date on the film. Each trial starts afresh
at its cut. We assume access to numerical replies within requested
positive rational errors. We supply no procedure for computing the
unforced observable $G$. We use zero for a failed request in the
numerical estimates. A failure symbol still tells the public that
a requested endpoint was missing. An attained zero would instead
answer a question about the unforced future there.

## First remove the wait

Supply one extra reading at the old cut, the discount $p=e^{-A}$
to refinable precision. For instance at launch it is one. Write
$u$ for the state there, $R(d)=pG(u+d)$, $X=W_{-1}$, and use
[the paper's norms](../paper/A-PULSO.md#111-the-problem-at-an-attained-instant).

Here is a finite search using only immediate kicks. Seek a rational
kick $d$ supported through radius $N\ge1$, with $D=W_0(d)>0$,
and a rational $\eta>0$ such that

$$
 \eta(1+N/D)<1/1024,\qquad R(d)>p\exp(-\eta^2).                 \tag{1}
$$

Interleave strict tests with refinements. For $u\ne0$ we can truncate
$-u$ and round within the rational solenoidal polynomials to obtain
$D\to W_0(u)>0$ and $X(u+d)=o(1/N)$, since the $W_0$ tail tends
to zero. Take $\eta$ of order $1/N$ with a sufficiently small
coefficient. The [small initial norm estimate](../paper/A-PULSO.md#117-a-small-initial-norm-guarantees-a-global-coast)
bounds the remaining action by $2X(u+d)^2$. Thus the search stops.

The surprising part is that (1) works for delays **arbitrarily
close to zero**. A small fixed error in a cancelling kick alone
would seem to swamp the change there.

### Why the same kick works

Use the fresh clock starting at the old cut. The coast $b$ from
$u+d$ is global with total action $J<\eta^2$ by (1). At **every**
date its $W_0$ mass through radius $N$ is at most

$$
 \mathrm e(N\eta+N\eta^2/2)<4N\eta .
$$

Indeed, in the next $N^{-2}$ units of time there is a point with
$W_0(b)\le N\eta$ by averaging. Run the low rows backwards. Heat
costs at most $\mathrm e$ and the [quadratic term](../paper/A-PULSO.md#114-pair-the-two-transport-terms)
costs at most $N W_0(b)^2/2$ before that multiplier.

Take any attained delay $h>0$ on the original coast. Put
$U(t)=W_0(S_tu)$ and $I=\int_0^h U^2$. If $I\ge\eta^2$, even
the largest possible later reply is strictly below $R(d)$.

Otherwise compare $b$ with a path $w$ equal to $S_tu+d$ through
$h$, then coasting unforced from $S_hu+d$. It starts exactly
at $b(0)$. While the low mass of $w$ stays at most $D/4$ through
a prefix of $[0,h]$, the high rows of $w$ and $S_tu$ agree, so

$$
 U\ge3D/4,\qquad U-W_0(w)\ge D/2 .
$$

The residual of $w$ in $X$ is at most
$r=ND+DU+D^2/2\le2(N+D)U$. Take $r=0$ after the turn at $h$.
Its integral $H$ on any such prefix satisfies

$$
 H\le4(1+N/D)I<\eta/256 .
$$

For the same prefix let $L$ be the larger of $\sup X(w-b)$
and $\int W_1(w-b)$. Interpolation gives $\int W_0(w-b)^2\le L^2$.
Apply the [difference estimate](../paper/A-PULSO.md#115-integrate-the-difference-of-two-arcs)
to every shorter prefix, adding the estimates at the turn if needed.
Cauchy–Schwarz gives

$$
 L\le H+\eta L+L^2/2 .
$$

Continuity excludes a first $L=1/2$, then gives $L\le2H$.
The low mass of $w$ is therefore at most $4N\eta+2NH<D/4$.
This strict improvement closes the argument up to $h$. After
$h$ the same estimate holds on every attained prefix, since $H$
no longer increases. The resulting uniform action bound makes the
last coast [global](../paper/A-PULSO.md#112-start-a-new-clock-at-switch-off).

Write $J'$ for the total action of $w$ and now take $H$ over
the full path. Comparing the two squares gives

$$
 \begin{aligned}
 |J'-J| &\le (2\eta+2H)2H\le5\eta H\\
 &\le10\eta(N+D)\int_0^h U
 <(D/2)\int_0^h U
 \le I-\int_0^h W_0(w)^2 .
 \end{aligned}
$$

The later answer charges $I$ up to $h$ and the last piece of
$J'$ thereafter. Their sum exceeds $J$. Multiplying both
discounts by $p$ proves strict decrease from the old value.
The error in this comparison shrinks with the interval itself.

## Now take away the discount

Give the old reader the right to put a wait **before** an immediate
kick. They can impose any positive upper limit on how long that
wait may be. They know neither the discount nor a size bound on
the initial state.

Try positive dyadic $\tau$ below the limit. For each try, run the
following searches in parallel with those for the other durations.

1. Find a rational kick with a reply strictly above some rational
   $m>0$ after the wait. This certifies arrival at $\tau$ and
   $p_\tau>m$ there.
2. We have just manufactured an age of at least $\tau$ at the cut
   where the kick would be applied. The [age estimate](age-at-the-cut.md#a-little-time-buys-a-size)
   gives $W_0(S_\tau u)\le m^{-1/4}\sqrt{2/\tau}$. With this size
   the [finite search](mark-the-reader.md#give-the-reader-a-size)
   recovers $p_\tau$ to any desired error from replies at the old
   cut, each with that same wait.
3. Run (1) at $S_\tau u$ using those replies. Leave just the
   successful $(\tau,d)$ and access to its old answer.

For sufficiently short positive waits the state is attained and
nonzero by continuity. The maximum reply is positive, so rational
kicks eventually clear a positive lower bound. The remaining
searches then succeed. No decision about a failed search is needed.

Why does it work? Asking at the younger cut after an actual delay
$h$ puts the kick at $h+\tau$. Asking from the prepared state
after delay $h$ puts it at $\tau+h$. The two routes charge exactly
the same action. If the sum is unattained the numerical answer is
zero on both routes. [Lean checks this transfer](../APulso/Prepared.lean)
in `Prepared.prepend` and the comparison with the common prior
discount in `Prepared.compare`. The search and the estimates
proving (1) sufficient are hand arguments.

Refine just the selected pair of replies until the intervals
separate. With gap greater than $\gamma>0$, the [price of moving
the kick](age-at-the-cut.md#a-change-buys-a-little-time) gives

$$
 \gamma < \big(3W_1(d)+\tfrac52 D^2\big)h + 5D\sqrt h .
$$

Apply the price on the arc starting at $\tau$. If the sum is
unattained, take the limit from below at the first missing date.
The discount tends to zero there and bounds every kick reply.
The right side only increases with duration. Hence the younger
reader obtains a positive lower bound on the **actual** $h$.
Using their own immediate kick table they can now recover their
action and velocity in $W_{-1}$ to any prescribed positive errors.
Only the comparison required access to the older reader.

## Seal the answers too

Suppose the older reader instead seals a finite transcript of
numerical answers, each within a positive tolerance. Allow arbitrary
finite programs, adaptive choices, and any precision. There is no
clock or extra failure tag in this experiment.

[Lean checks](../APulso/FrozenReplies.lean) the following order
of choices in `FrozenReplies.frozen`.

* Start with prior action one and any nonzero state. Answer the old
  reader strictly inside every error bar.
* At **every sufficiently short positive delay**, let the younger
  reader collect any finite further record with strict slack.
* For every $\delta>0$ there is another nonzero launch with prior
  action zero fitting the first record. It has an attained delay
  between zero and $\delta$ fitting the entire second record with
  action below $\delta$.

The old readings still fit at the first film's second cut by
continuity. At that cut [one high wave](mark-the-reader.md#move-the-action-across-the-cut)
can replace the action already spent while fitting both finite
records. Take the alternative coast for a sufficiently short
positive time to keep the second record valid. Strict replies
are legal, so an adaptive reader can be led through the very
same questions. Taking $\delta<1/4$ rules out uniform recovery
of the later action even to error $1/4$.

Both pasts can start at rest. To spend one unit before the
old cut, kick into a single shear, coast for one unit and
cancel the remaining shear. Scale its amplitude to spend
exactly one. To spend zero, wait at rest for the same unit.
Now kick into the specified opening states. These histories
are hidden from the readers.

This obstruction lets the two delays differ. It concerns a
reader who must stop. It puts no cap on the number of digits
they can request before sealing the old replies.

Even an exact later table would leave a separate difficulty
with the **age**. Keep the first film and its second cut fixed.
Move the first cut arbitrarily close to the second from below.
All the old intervals still fit by the same strict slack and
continuity. The later table has not changed at all. There is
no certified positive lower bound on the elapsed time here.

## Three immediate kicks on every shear of one orientation

Here is a case where we can take away **both** the wait and
the prior discount. Promise a nonzero shear $e_y f(x,z)$.
The following list can be chosen before either reader exists.

$$
 \cos x\,e_y,\qquad -\cos x\,e_y,\qquad \sin x\,e_y .
$$

At least one answer changes at every positive delay. Refinement
of old answers is allowed. No bound on the other frequencies
is needed.

Write the selected pair as $(a\cos x+b\sin x)e_y$ and abbreviate
$c=a+ib$, $r=|c|$. Its contribution to $W_0$ is $r$. Let $V$
denote the contribution of all other pairs and put
$L(t)=\int_0^\infty e^{-v}V(t+v)\,dv$. All these shears, even
after any of the listed kicks, follow heat. Thus
$c(t)=e^{-t}c(0)$ and $L(t)\le e^{-t}L(0)$.
Represent the kicks by $d=1,-1,i$. Direct integration of the
change in the squared sum gives

$$
 F_t(d)=-\log\frac{R_t(d)}{R_t(0)}
 =\tfrac12+\operatorname{Re}(\bar c d)
   +2L(t)(|c+d|-r).
$$

The denominator is positive and constant by restart. It need
never be requested.

* If $a\ne0$, take $d$ to be its sign and $\beta=|a|/r$.
  The difference $F_t(d)-F_t(-d)$ equals
  $2\beta r+2L(t)(\phi(r+\beta)-\phi(r-\beta))$, with
  $\phi(x)=\sqrt{x^2+1-\beta^2}$. The parenthesis is nonnegative
  and nondecreasing in $r$ by evenness and convexity. The
  first term strictly decreases, so the two answers cannot
  both stay put.
* If $a=0$ and $L(0)>0$, then
  $F_t(1)=1/2+2L(t)/(\sqrt{r^2+1}+r)$. The denominator at
  positive time is strictly larger than $e^{-t}$ times its
  opening value. This answer changes even when the selected
  pair is absent altogether.
* Otherwise only the sine remains. Then $F_t(i)=1/2+b(t)$
  changes strictly.

## What is still open?

[The original question](age-at-the-cut.md#who-chooses-the-question)
gives the old reader **only immediate kick replies**, with unknown
discount. Can they prepare a finite list of immediate kicks,
permitting refinement, that detects every positive delay?
A wait inside a proposed continuation is a real use of a clock.
We used it to put a bound on the state that matters to the
question. We do not know how to eliminate that use in general.

If we remove the right to ask about futures altogether, there
is a [different experiment with a single projection](one-projection.md).
There the extra information is a bound on opening energy.
For a reader who receives a whole sequence of cuts, [one probe
per turn](replay.md) separates keeping an answer from keeping
the photograph that supplied it.
