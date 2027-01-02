# Can I tell you while we agree?

The [two watches](when-they-meet.md) can agree on a setting
without ever ticking together. We found the interval by looking
back from a later crossing. Now let a reader **announce agreement
at the tick that sees it**.

They need one extra bit of memory at each setting. They ask for
no new measurements. On a miss every sufficiently high setting
gets an announcement.

Then let somebody else arrive. Give them the announced setting
and **one sealed rational number**. Even if the announcer is
gone, the new reader can certify agreement for a while without
learning either date. The two readers can use a finite list of
kicks fixed before either sees the water.

There is a limit to that promise. We will give two smooth films
on which one reader has seen exactly the same thing at every
tick. The water has the same present, the same accumulated action
and the same future. In one film the other watch has moved on.

## Announce at the first qualifying tick

Take a finite company of [timed watches](water-clock.md#the-instructions).
It may include the [reader without a timer](when-they-meet.md#a-reader-without-a-timer)
as well. They follow the same forced motion. Use a timed watch
as announcer, starting at or after the other launches. Let $B$
bound all settings at its launch, including its own. No new
entrants. This fixes which readers the announcement covers.

At a setting $N\ge128B$ use the ordinary integer reports $q_p$
from a tick. **Announce the first time** at this setting that

$$
 \sum_{0<|p|<N} q_p\ge41 N^3 .
$$

Keep one bit saying whether this has happened. Clear it at a
doubling. Count the raw reports here. The ordinary ring still
uses $\sum(q_p-1)_+\ge48N^3$.

At this tick everyone holds $N$. They keep it for at least
another $2048/N^2$ of physical time, subject to the horizon.
The announcement concerns the sampled instant. The estimates
make no promise about the speed of anyone's arithmetic.

### Why it works

Write $w=W_0(u)/(\alpha N)$ with $\alpha=1/64$. At first entry
to $N$ the [timed ceiling](when-they-meet.md#the-same-ceiling-for-a-timed-watch)
gives $w\le19/64$. In fact the preceding $9/16$ ceiling at $N/2$
would suffice. No watch can leave $N$ before $w$ reaches $3/8$.
At any visit to $w>9/32$ before that crossing all watches must
already be at $N$, by the [common ceilings](when-they-meet.md#one-common-interval)
at smaller settings.

Measure intervals in units of $1/N^2$. Up to the first $w=3/8$
after launch the [growth inequality](when-they-meet.md#one-common-interval)
bounds the increase per unit by

$$
 \frac{\alpha^2}{4}(3/8)^3+\frac{1}{16\cdot128^3}
 <1/300000 .
$$

At any tick at $N$ before that crossing the mass at $|p|\ge N$,
in units of $\alpha N$, is less than $3/256$. Look back four
units. The wait that brought us to $N$ already lasted four.
Use the [high-frequency heat estimate](when-they-meet.md#why-the-grid-can-stay-put)
on the last four units to get

$$
 e^{-4}(3/8)+2\alpha(3/8)^2+\frac1{16\cdot128^3}<3/256 .
$$

The normalized raw sum $M=\sum q_p/(128N^3)$ differs from the
true low mass by at most $9/256$. Indeed, enclose the disjoint
unit cubes about the keys in a ball of radius $N+\sqrt3/2$.
For $N\ge128$ this bounds the count by $(9/2)N^3$.
Each report costs at most $\delta=\alpha/(128N^2)$.

Thus an unmarked tick with $M<41/128$ has
$w<(82+9+3)/256=94/256$. Start at entry and repeat this test.
A first crossing of $3/8$ before or at the first qualifying
tick would have to occur within one unit of entry or of such
an unmarked tick. The growth bound forbids it. On a miss the
crossing must come, so the first qualifying tick exists.

At that tick $w\ge(82-9)/256>9/32$. From its predecessor,
or from entry, we have room for **2049** units since

$$
 94/256+2049/300000<3/8 .
$$

One has just elapsed. If the remaining interval is attained,
each timed watch has 2048 more silent ticks in it, excluding
the announcement instant and including the right endpoint.
On a miss the crossing occurs before the horizon, so the whole
interval is available.

## Leave the next reader a number

At the announcing tick $m$ we have
$w(m)<94/256+1/300000<377/1024$. Before anyone can leave $N$,
$w$ must reach $384/1024$. From its last visit to $377/1024$
before that crossing, integrate the same growth bound in the
form $W'\le(9/8)W^3/4$ for $W=W_0(u)$. The action spent since
the announcement must exceed

$$
 \frac{32}{9}\log(384/377)>1/16 .
$$

Here the strict lower bound also follows from
$\log x\ge1-1/x$ at $x=384/377$. A later reader who can see
cumulative action needs only a rational threshold between
$A(m)+1/32$ and $A(m)+1/16$. Below that threshold everyone
still holds $N$.

### Take away the action reading

Use [discounted immediate kick replies](mark-the-reader.md#what-is-on-the-table)
at the two cuts, with a common origin for cumulative action.
Assume positive-error numerical access to these replies. Each
kick tests a proposed unforced future at its cut. It makes no
change to the forced film. The older reader will finish every
question before sealing the envelope.

From $N$ alone construct the [finite mesh](mark-the-reader.md#give-the-reader-a-size)
covering $W_0(u)\le\alpha N$ within $1/512$ in $W_{-1}$.
Use the negatives of the candidates as kicks. At any covered
state at least one reply is at least $509/512$ of the current
discount, by the Lipschitz bound on $G$. No reply at **any**
state can exceed the current discount.

1. At the announcement the state is covered. Refine the replies
   until their maximum lies between $l>0$ and $(513/512)l$ for
   rational $l$. This terminates since the maximum is positive.
   Seal $q=(61/64)l$.
2. At any later attained cut ask the same list once to error
   $q/512$. Certify agreement if any report exceeds $q+q/512$.
   Otherwise decline to certify.

Write $p=e^{-A(m)}$ and $a=A(t)-A(m)$. The old estimate gives
$(509/513)p\le l\le p$. Thus $q>(16/17)p$. If $a\ge1/16$
every true new reply is at most $pe^{-a}\le(16/17)p$.
Acceptance therefore implies **everyone still holds $N$**.

If $a\le1/32$, the crossing is still ahead, so the younger
state is covered. Some true reply is at least
$(509/512)(31/32)p>(1+2/512)q$. Every permitted rounding
accepts. No refinement of a sealed answer was used. Even the
new precision is written into the old number.

[Lean checks](../APulso/WatchEnvelope.lean) the crossing constant
and the two numerical implications in `WatchEnvelope.safe` and
`WatchEnvelope.accepts`. The spatial estimates and the construction
of the menu are hand arguments. This is a sufficient test. A
refusal does not establish disagreement. Compare the
[different cost of detecting every positive delay](prepare-the-question.md#seal-the-answers-too).

## What a late reader cannot reconstruct

Here are two joining examples with different past forces. They
show why the first qualifying tick matters. We can make the
ratio $K=N/N_0$ any dyadic power at least 128 by taking $N_0$
a sufficiently large power of two with $N_0^2\ge32K$.
Start two timed watches at zero and $\sqrt2/(4N^2)$, both at
$N_0$. Write $H=N^{-2}$. Until a watch leaves $N$, all its
waits are integer multiples of $H$. In units of $H$ its ticks
have phase zero or $\sqrt2/4$ respectively.

Use the shear $u=c(t)\cos x\,e_y$. Here $W=c$ for $c\ge0$,
and the required force is $(c'+c)\cos x\,e_y$. Start at rest.
After both launches ramp to $11\alpha N/32$ and hold for
longer than $4/(3N_0^2)$. Every setting below $N$ rings at
its next plateau tick, for every permitted rounding. Neither
watch can leave $N$ there. Ramp up a little further to

$$
 c_0=b-4\delta,\qquad b=3\alpha N/8,\qquad
 \delta=\alpha/(128N^2).
$$

Use unit-duration half-cosine ramps with zero derivative at
both ends. Wait for a tick of the first watch. During its next
wait add one pulse to the plateau. Write $z$ for the fraction
of this wait elapsed. A pulse centered at $z_0$, of height $d$
and half-width $r$, is

$$
 \frac d2\big(1+\cos(\pi(z-z_0)/r)\big)
 \quad\text{for } |z-z_0|\le r
$$

and zero outside. Its extra action divided by $H$ is
$r(2c_0 d+3d^2/4)$.

* **Narrow pulse.** Center at $\sqrt2/4$, take $r=1/8$,
  $d=8\delta$. The second watch ticks at the peak $b+4\delta$.
  Only two modes are nonzero and their combined rounding and
  subtraction loss is at most $4\delta$. It rings even at
  the full loss.
* **Wide pulse.** Center at $1/2$, take $r=3/8$. Choose $d$
  strictly between $2\delta$ and $3\delta$ giving exactly
  the same extra action. Substitution brackets the target.
  The whole pulse stays below $b$. Neither watch rings.

Both pulses are invisible at the first watch's ticks. The
largest pulse derivative is at most $\pi\alpha/4$ in physical
time. All ramps and pulses obey
$|c'+c|\le2\alpha N\le\alpha N_0^3/16$, the required force
allowance for this frequency.

After the wait return both films to $11\alpha N/32$ and keep
them there. At any subsequent tick of the first watch the
water, all its sampled frames, the action at every one of those
frames and the prescribed future agree between the two films.
The first watch can have exactly the same integer history.
Its raw sum again qualifies. The second watch holds $2N$ in
the narrow film and $N$ in the wide one.

Even the [entire continuation table](../paper/A-PULSO.md#151-recover-exactly-the-velocity-and-the-action)
at the present cut agrees. It records everything needed to
continue the water. The other reader has a history of its own.

Run `python3 -B examples/check_announcement.py` for the rational
margins, the flag, and the two pulse tests.

[Can the next reader pass it on?](renew.md) tests whether
acceptance also buys another turn.

[Who rang while you waited?](watch-phases.md) lets any subset
of a whole company move on.
