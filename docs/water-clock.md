# Wind the next reader's watch

The [six faces](six-faces.md) tell us to shrink the box as the
deadline approaches. Who tells the reader how much time is left?

Give them a watch that can wait a quarter as long next time. Hand
it to somebody new at each tick. Let the outgoing reader leave one
bit on the watch. **The water can set that bit.** Nobody has to know
the deadline.

This is a hand argument for the [periodic problem](../paper/A-PULSO.md#111-the-problem-at-an-attained-instant).
It takes up the question about one frame in §5 of *Pass it on*,
ChatGPT's reply to [our letter](letter-on-passage.md). Here we find
the frame as well. We put the harmonics back into the instrument.

## The instructions

Use a [run](../APulso/TerminalRows.lean) on $[s,T)$ with $s<T$
finite, viscosity one and projected force $g$ continuous in $H^5$
through $T$. Write $x_p=|\widehat u(p)|$, $W=\sum_p x_p$.
Count both signs. Take $\alpha=1/64$. Supply one power of two
$N_0\ge2$ with

$$
 W(s)\le\alpha N_0,\qquad
 \sup_z\sum_{p\ne0}|p|^3|\widehat g(z,p)|\le F=\alpha N_0^3/16.
$$

A bound on the initial state and the whole class of allowed pushes
will do. This is information supplied in advance. We cannot certify
it by inspecting finitely many initial rows.

Start the watch at $N=N_0$.

1. Wait $h=1/N^2$. At the tick take a single frame. For every
   $0<|p|<N$ read a nonnegative integer $q_p$ such that
   $|\delta q_p-x_p|\le\delta$, where $\delta=\alpha/(128N^2)$.
2. Set $r_p=\max(q_p-1,0)$ and $b_p=\delta r_p$.
   **Ring** if $\sum r_p\ge48N^3$. This certifies
   $\sum b_p\ge3\alpha N/8$.
3. On a ring double $N$. Otherwise leave it alone. Pass the watch.

A new reader sees the setting and knows when to start. If the setting
is already public, one bit suffices for the update. Somebody receiving
a loose bit in the mail lacks both the setting and the occasion.

**On a finite film the motion fails to join at $T$ if and only if
the watch rings infinitely often before $T$.** This holds for every
allowed rounding, even if the readers disagree about particular ticks.
On failure the ticks tend to $T$. At any start $z$ with setting $N$
we then have

$$
 T-z\ge \frac{1+1/4+1/16+\cdots}{N^2}=\frac{4}{3N^2}.
$$

So we get a little guaranteed time. We get no upper bound from this
argument. A reader seeing a quiet frame has no licence to call it
the last one. The setting also tells a reader how to
[recover the action from kick replies](mark-the-reader.md#give-the-reader-a-size).

## Two watches on one motion

Take the unforced shear starting at zero time

$$
 u(t,x,y,z)=\alpha\,\frac{385}{512}\,e^{1/4-t}\cos x\,e_z .
$$

It solves the heat equation and transports none of its own variation.
Start two watches at $N_0=2$. At $t=1/4$ both nonzero lengths are
exactly $192.5$ units of $\delta$. One reader reports $192$ twice.
The other reports $193$ twice. After subtracting one from each
report the totals are $382$ and $384$. The second watch rings.

Neither watch will ever ring again. At each next tick the true sum
is already below its respective threshold and decreases thereafter.
At $t=1/2$ the readers stand before the very same frame. One watch
has ticked once since the disagreement, the other four times.
They will keep those different rates for as long as we care to run
the experiment. On a miss the watches [must meet again](when-they-meet.md).
A different test [lets the reader skip frames](ordered-frames.md)
and discard the dates entirely.

## Why a wait is safe

At every start we claim $W\le\alpha N$. For elapsed time $d\le h$
write $M$ for the largest $W$ so far in this wait. On each attained
prefix the row equation gives

$$
 \sum_p|\widehat u(z+d,p)-e^{-|p|^2d}\widehat u(z,p)|
 \le \sqrt d\, M^2 + d F .
$$

Indeed the [nonlinear coefficient](../paper/A-PULSO.md#114-pair-the-two-transport-terms)
is bounded by $|p|(x*x)_p$. The output key can replace the
differentiated key by incompressibility. The heat multiplier
$\sup_{\lambda\ge0}\lambda e^{-\lambda^2 v}=(2\mathrm e v)^{-1/2}$
integrates to at most $\sqrt d$ over this wait.

Up to a first contact with $2\alpha N$ the right side is at most
$4\alpha^2N+\alpha N/16=\alpha N/8$. Thus $W\le9\alpha N/8$
and there is no such contact. Continuity follows from $H^3$.
At a completed tick the part at $|p|\ge N$ is at most

$$
 (\mathrm e^{-1}+1/8)\alpha N < \alpha N/2.
$$

Each $b_p$ is a lower bound with loss at most $2\delta$. There
are fewer than $8N^3$ rows queried. On silence their true sum is
less than $(3/8+1/8)\alpha N$. This restores the starting bound.
On a ring $9\alpha N/8$ fits under the doubled allowance.

If a miss fell **during or exactly at the end** of a wait, $W$
would be bounded all the way up to it. The action $\int_s^t W^2$
would stay bounded, the discount bounded away from zero and hence
[the strong norm bounded](../paper/A-PULSO.md#1315-bound-the-strong-norm-at-an-attained-endpoint).
[This gives a join](../APulso/TerminalJoin.lean). Thus on a miss
every next tick occurs strictly before $T$. Finitely many rings
would leave a fixed positive wait forever, impossible in finite time.
The displayed lifetime bound follows by adding the shortest possible
future waits.

On every compact attained prefix $W$ is bounded. A ring needs
$W\ge3\alpha N/8$, so there can be only finitely many doublings
there and hence only finitely many ticks. This excludes any earlier
accumulation. On a join apply the same argument through $T$.

## Leave a mark on the frame

Before changing the setting on a ring, take the largest power of two
$1\le K<N$ for which

$$
 \sum_{K\le |p|<2K} r_p\ge32KN^2,
 \qquad\text{equivalently}\qquad
 \sum_{K\le |p|<2K} b_p\ge\alpha K/4.
$$

Such a band exists since $\sum_{K<N}K=N-1$ over powers of two.
All the larger bands together contribute at most $\alpha N/4$.
Hence at least $\alpha N/8$ lies below $2K$. Put $e_p=x_p^2$
and $E=\sum_p e_p$. Counting fewer than $64K^3$ keys there gives
$\alpha N/8\le 8K^{3/2}\sqrt E$. The
[energy allowance](../paper/A-PULSO.md#1251-an-allowance-on-every-attained-interval)
is uniform, so $K$ tends to infinity along infinitely many rings.
It need not increase at every ring.

Within the band Cauchy–Schwarz gives

$$
 \sum b_p^2\ \ge\ c/K,\qquad c=\alpha^2/1024,\qquad b_p^2\le e_p .
$$

A second reader can pick **any** part carrying half the certified
sum of squares after seeing the table. The part has at least
$c/(2K)$ in actual stock. To [put one name in the envelope](one-address.md),
keep the mark and distinguish access to this frame from access to
the archive.

## Read the integers from water

Here is one finite price for the observation. Allow point samples of
velocity at dyadic fractions of the period on the frozen frame, to
requested positive error. Choose $Q$ the least power of two at least
$N(10+3\log_2 N)$. Use a uniform $(2Q)^3$ grid. We show that all
aliases into any queried coefficient cost at most $\delta/4$.

Put $L=\log(1024 N^3)$ with the natural logarithm. During this wait
weight each coefficient by

$$
 w_d(p)=\exp\big(dN\min(|p|,NL)\big).
$$

The weight is bounded and submultiplicative in the key. For $p\ne0$
it is at most $3|p|^3$. Up to $N$ use $\mathrm e$. Between $N$
and $NL$ the maximum of $e^y/y^3$ for $1\le y\le L$ is at an end,
and $1024/L^3<3$ since $L\ge\log(8192)>9$. Beyond $NL$ the weight
stops growing in the key.

At lag $v\le h$ the weighted heat multiplier is at most $e^{1/4}$
by completing the square. With the derivative it is at most
$v^{-1/2}$, since

$$
 \lambda e^{v(N\lambda-\lambda^2)}
 \le e^{vN^2/2}\lambda e^{-v\lambda^2/2}\le v^{-1/2}.
$$

Use $w_d=w_v w_{d-v}$ in the integral and distribute $w_{d-v}$
over the inputs. At a first weighted sum of $2\alpha N$ the three
terms would give at most

$$
 e^{1/4}\alpha N + (2/N)(2\alpha N)^2+3h F < 2\alpha N .
$$

At the tick the entire tail at $|p|\ge Q$ therefore costs at most
$2\alpha N/(1024N^3)=\delta/4$. A normalized discrete Fourier
coefficient adds just the aliases $p+2Qj$ for $j\ne0$ to the
desired coefficient. All lie in this tail.

Read each real velocity component within $\delta/32$. This costs at
most $\sqrt3\,\delta/32$ in a coefficient. Compute the length of
its discrete transform to within $\delta/8$ and round that rational
answer to the nearest nonnegative multiple of $\delta$. The total
error including rounding is less than $\delta$. The roots of unity
for this grid admit rational enclosures by repeated half angles and
square roots. No exact test of a real equality is needed.

This uses $O(N^3(1+\log N)^3)$ point samples per tick with
$O(1+\log N)$ bits per component since $|u|\le9\alpha N/8$.
The arithmetic can be done after freezing the frame. We assume
access to these measurements. We have given neither a method of
generating the film from its initial data nor a machine guaranteed
to finish the arithmetic during the next wait.

Run `python3 -B examples/check_water_clock.py` for the integer rule,
the choice of band and a smooth shear that rings. The limiting test
concerns arrival. The [unforced question](../APulso/ForcedValue.lean)
still waits for an attained state.
