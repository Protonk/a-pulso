# Take as few frames as you please

Pass me a photograph and leave out the date. Take the next one
whenever you please. Change photographers, discard frames, repeat
a frame. Keep them in order and keep getting closer to the end.

Give me two numbers per photograph. I can keep a running total
whose boundedness answers the question of arrival.

There is a second way to do it. **Give each reader a turn lasting
one frame. Let them pass on a single rational number.** They need
never learn where they are in the sequence.

## Two readings

Take the [periodic motion](../paper/A-PULSO.md#111-the-problem-at-an-attained-instant)
on $[s,T)$ with $T$ finite. Keep the prescribed projected force
continuous in $H^5$ through $T$. At an attained frame read

$$
 E=\operatorname{avg}|u|^2,\qquad Y=\operatorname{avg}|\nabla u|^2 .
$$

Use normalized volume. These are the energy and the squared
slope in the paper. At consecutive retained frames charge the
decrease of energy at the **earlier** slope,

$$
 C_j=Y_j(E_j-E_{j+1})_+ .
$$

[Lean checks](../APulso/OrderedFrames.lean) that for **each**
nondecreasing sequence of attained dates tending to $T$,

$$
 \text{the run joins at }T
 \quad\Longleftrightarrow\quad
 \sup_n\sum_{j<n} C_j <\infty .
$$

The dates appear in the hypothesis on the photographer. Only the
two readings enter the addition. No finite bill decides the limit.
If the run joins, [switching off the force](switch-off.md) poses
a further question.

## Why it is safe to look away

Write $c=1/8192$. On a miss the [squared slope estimate](../APulso/CutSlope.lean#L155-L159)
gives $Y(z)\ge c/\sqrt{T-z}$ at every sufficiently late date.
The [energy inequality](../APulso/ForcedSlope.lean#L166-L171) gives
a fixed $B\ge0$ from the force alone with

$$
 E(q)+\int_t^q Y(z)\,dz\le E(t)+B(q-t).
$$

Take $t$ so late that $B\sqrt{T-t}\le c/2$. All the way from $t$
to any $q<T$ the slope is at least $c/\sqrt{T-t}$. Thus

$$
 E(t)-E(q)\ge\frac{c(q-t)}{2\sqrt{T-t}},\qquad
 Y(t)(E(t)-E(q))\ge \frac{c^2}2\frac{q-t}{T-t}.
$$

Here and below take $q\ge t$. Any late reader who keeps a frame
until half the remaining time has gone by is owed at least

$$
 \kappa=c^2/4=2^{-28}
$$

in the second inequality. **Every later frame still pays.** The
reader has no need to recognize halfway.

Now insert as many frames as you like between those two. In each
fraction on the right replace the denominator by the time remaining
at the start of the entire block. This can only decrease the sum.
The numerators add to the duration of the block, so the same floor
survives. Every sufficiently late starting index has a later index
closing such a block. There can be no finite budget.

On a join $Y$ is bounded. The energy inequality bounds all the
upward movements together by $B(T-s)$, so the downward movements
cost at most that much plus the initial energy. This proves the
converse.

## The envelope with no date

Here is a hand consequence with rounded readings. Suppose the
instruments at each frame supply rationals

$$
 1+Y\le R\le 2(1+Y),\qquad
 l\le E\le h,\qquad h-l\le\frac{\kappa}{4R}.
$$

A fixed additive error of $1/2$ on $Y$ suffices to choose $R$.
Use it to specify the energy precision. Write $b=l-\kappa/(4R)$.

* If the envelope is empty, put $b$ inside.
* If the number inside is $x$ and $h<x$, ring and replace it by $b$.
* Otherwise replace $x$ by $\max(x,b)$.

That's the whole rule. A later candidate can displace an earlier
one before either has earned a ring. A ring starts a fresh search
at the closing frame. No two paid intervals overlap in their interiors.

On a join $R$ is bounded, so a ring requires a fixed positive loss
between the winning candidate and the current frame. There can be
only finitely many.

On a miss the energy eventually decreases to a limit $E_*$.
Taking $q$ towards $T$ above gives $E(t)-E_*\ge\kappa/Y(t)$
at every late opening. Thus $b>E_*$ even after both allowances.
Also $Y\to\infty$, so the upper readings $h$ approach $E_*$.
After any proposed last ring, one such $b$ enters the competition.
The number passed on can only rise until the next ring. Eventually
$h$ must fall below it.

The number can require more bits as we proceed. A number of fixed
precision would lose the very small drops this instrument uses.
A winning threshold records no name. If we want to point back to
the winning photograph we must carry its address too.

Run `python3 -B examples/check_ordered_frames.py` for the rational
rule on sample ledgers. These illustrate thinning and repeated
frames. They make no claim of fluid realization.

## Can the water put the clock back?

Give a different reader the whole continuous ordered film of these
two readings. On a miss, on every sufficiently late segment the
energy falls strictly. Measure the segment by

$$
 D(t,q)=\int_t^q\frac{d(-E)}{2Y}.
$$

One can integrate in the energy coordinate. No timestamp enters.
By the [energy balance](../APulso/ForcedSlope.lean#L149-L153)
$-E'=2(Y-\langle u,g\rangle)$. The force work is bounded since
the energy and the prescribed force are bounded. Hence

$$
 \left|\frac{D(t,q)}{q-t}-1\right|
 \le \frac{\sup|\langle u,g\rangle|}{\inf_{t\le z<T}Y(z)}
 \longrightarrow0
$$

uniformly over **all** $t<q<T$ as $t$ tends to $T$. Two admissible
ways of timing the same ordered readings at a miss therefore have
asymptotically equal durations on every late segment. The observer
can lack the zero of the clock and recover its rate.

One can discard arbitrarily many frames and retain the boundedness
test along any sequence still approaching the end. The integral that restores the rate asks for those frames back.

## What did we pay for the two numbers?

These are spatial integrals with certified errors. The rule assumes
instruments for them. A finite set of velocity probes at an
uncalibrated frame does not supply such certificates. Even among
shears one can choose a nonzero trigonometric polynomial vanishing
at every sampled point and multiply it by a constant.

There is a useful conditional obstruction. Suppose a missed film
had the same limiting Fourier coefficients as some smooth state
$a$. Feed a reader the constant film $a$, which a smooth prescribed
force can maintain. Allow the reader finitely many adaptive
positive-error coefficient queries at each frame, without replay.
Answer strictly inside the error bars. At the end of each turn
choose a sufficiently late frame of the missed film to fit every
answer on that turn. [Each row has a limit](../APulso/TerminalRows.lean).
The chosen frames can approach $T$ in order. The same infinite
conversation now fits both films. This assumes no other data such
as the identity of the force. We know of no such miss.

**Can we keep arbitrary thinning when the reader has to make
the two measurements?** A [different instrument](when-they-meet.md)
uses finitely many velocity sensors at a time and listens between
the frames.

[One point on an old photograph](replay.md) keeps arbitrary
thinning with point probes alone. The price there is replay.
