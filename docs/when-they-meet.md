# When do the watches meet?

Start two [watches](water-clock.md) an irrational time apart.
Their waits are dyadic. No two ticks will ever coincide.

Put a third person beside them. Give her no watch. She leaves
her instruments on and waits for the water to do something.

On a miss, **at every sufficiently high setting all three agree
on the setting**. They agree long enough for each of
the first two readers to see at least forty thousand silent ticks.
The third reader can leave her setting untouched through all of
them. The water spends at least one unit of action while they agree.

This is a hand calculation. The large count comes from our
conservative calibration. It is neither an optimum nor a constant
of the fluid. The argument works for any finite collection of
these readers, with different starts, initial settings and rounding.
They observe one and the same motion and each keeps their own record.

## A reader without a timer

Use the [same periodic run](water-clock.md#the-instructions).
Put $W=W_0(u)$, $F=\sup W_0(g)$, $\alpha=1/64$.
Start this reader at any attained date with a power of two
$N_0\ge2$ such that

$$
 W\le\alpha N_0/16,\qquad F\le\alpha N_0^3/16 .
$$

There is more room at launch than the timed watch requires.
Only the zeroth Wiener norm of the force enters here.

At setting $N$ use a uniform grid with $2N$ points along each
axis. Let $D$ be the sum of lengths of the normalized discrete
Fourier coefficients at $0<|p|<N$. Keep a report within
$\alpha N/32$ of $D$. Ring when the report reaches or exceeds
$7\alpha N/16$. Double $N$ and set up the new grid immediately.
There is no instruction to wait a specified duration.

Here is a way to keep the report. Store each sample vector within
$\delta/4$ where $\delta=\alpha/(1024N^2)$. At each site let a
local comparator call for an update when the distance from the
stored vector reaches $\delta$, allowing delay only up to distance
$2\delta$. On a call refresh the sample. Allow up to $\delta$
arithmetic error per coefficient length. The total error is at most
$8N^3\cdot3\delta<\alpha N/32$. At a fixed setting, each site must
move at least $3\delta/4$ between calls. Uniform continuity gives
only finitely many calls on a compact attained interval.

We pay for continuous comparison and timely updates. A finite
list of isolated queries to the film cannot implement a comparator
on an arbitrary stretch with the timing erased. For example, take
$N_0=16$, and insert in an unseen interval of physical length two

$$
 u(r)=\alpha N_0\sin^2(\pi r/2)\cos x\,e_y,\quad 0\le r\le2 .
$$

Leave the field zero outside. The force $u'+u$ is continuous and
within the initial allowance. This shear must ring, whereas rest
stays quiet. Any finite collection of ordered inspection points on
the resting film leaves a gap where an increasing change of the
display parameter can put the entire pulse.

## Why the grid can stay put

Write $H$ for the part of $W$ at $|p|\ge N$. The sampled low
coefficients have distinct residue classes. Every alias uses one
high row at most once. The triangle inequality in both directions
gives

$$
 D\le W\le D+2H .
$$

Thus at a ring $W\ge13\alpha N/32$. Before a ring $D\le15\alpha N/32$,
and the latter bound extends through the ring by continuity.

Start each setting with $H\le\alpha N/16$. Bootstrap $W\le2\alpha N/3$.
At elapsed time $d$ since entry the heat formula bounds $H$ by

$$
 e^{-N^2d}H_{\rm start}+
 (1-e^{-N^2d})F/N^2 + \frac2N(2\alpha N/3)^2 .
$$

Indeed, for the nonlinear term use $|p|(x*x)_p$ with
$x_p=|\widehat u_p|$ and integrate
$\sup_{\lambda\ge N}\lambda e^{-\lambda^2 v}$ over all $v>0$.
Splitting at $1/(2N^2)$ gives $2e^{-1/2}/N<2/N$.

In units of $\alpha N$ the first two terms together cost at most
$1/16$, the last at most $1/72$. Hence $H/(\alpha N)<3/32$
and $W/(\alpha N)\le21/32<2/3$. This prevents a first contact.
At the doubled setting the opening high part costs at most $3/64$
and the entire opening mass at most $21/64$. The next report
starts below threshold. The induction begins with the launch bound.

On a join $W$ is bounded and there are only finitely many rings.
On a miss no setting can last to the end, since bounded $W$
[would give a join](water-clock.md#why-a-wait-is-safe). No compact
attained interval can contain infinitely many rings.

We'll need a little of the spare room. After one doubling
$F/(\alpha N^3)\le1/128$. The high bound improves to
$3/64+1/72<1/16$ in the new units. After two doublings it
improves to $1/32+1/72<3/64$. Thus throughout any setting
$N\ge4N_0$, including the closing frame,

$$
 W\le(15/32+2\cdot3/64)\alpha N=9\alpha N/16 .
$$

## The same ceiling for a timed watch

For the original watch use its own calibration and
[one-wait estimate](water-clock.md#why-a-wait-is-safe).
Throughout a wait at $N$ the departure from free heat, in units
of $\alpha N$, costs at most

$$
 d_N=\frac{81}{4096}+\frac1{16}(N_0/N)^3 .
$$

This uses $W\le9\alpha N/8$ from that estimate. The cost is below
$1/12$ always, below $1/32$ for $N\ge2N_0$ and below $1/48$
for $N\ge4N_0$.

At first entry to $N$ by doubling, $W/(\alpha N)\le9/16$.
The high part in these units is at most
$(e^{-4}+d_{N/2})/2<1/16$. The previous wait had length $4/N^2$.
At a silent tick the true low part is below $1/2$, and the high
part stays below $e^{-1}/16+1/32<1/16$. Thus $9/16$ holds at
each start and $19/32$ throughout these waits.

For $N\ge4N_0$ the preceding ceiling gives $19/64$ at first
entry. The high part starts below $(e^{-4}+1/32)/2<1/24$ and
stays below $e^{-1}/24+1/48<1/24$ at subsequent ticks. Hence
throughout this setting

$$
 W/(\alpha N)\le\max(19/64,1/2+1/24)+1/48=9/16 .
$$

A timed watch needs $W\ge3\alpha N/8$ to ring. The reader
without a timer needs at least that much too.

## One common interval

Take $N$ large enough that all readers have started before any
can enter $N$ and $N\ge128\max N_0$. On a miss $W$ is unbounded.
After the last launch, stop at its first visit to $b=3\alpha N/8$.
Go back to its last visit before that to $a=9\alpha N/32$.

Throughout the open interval in between, $a<W<b$. Any setting
below $N$ would bound $W$ by $a$, by the ceiling at $N/2$ or
lower. For the first two settings of any reader the original
$9/8$ bound already suffices at this large $N$. Nobody could
have left $N$ before the first visit to $b$. Thus **every reader
holds $N$ on this interval**.

How long does crossing from $a$ to $b$ take? On attained compact
intervals

$$
 W'\le -W_2+WW_1+F\le W^3/4+F
$$

almost everywhere. Sum the row norm inequalities first over finite
balls. The absolute nonlinear sum is at most $WW_1$ by putting
the derivative on the transported input. Both factors are continuous.
Exhaustion bounds $\int W_2$ by opening $W$ plus $\int(WW_1+F)$.
Now the row derivatives are absolutely summable in the integral,
giving absolute continuity of $W$. Use $W_1^2\le W W_2$ and
complete the square.

Put $P=1+4F/a^3\le9/8$ by calibration. Then $W'\le PW^3/4$.
Integrate first after division by $W$, then after division by
$W^3$. No monotonicity between the two visits is needed. For
duration $d$ and action $A$ on the common interval we get

$$
 A\ge\frac4P\log\frac43>1,\qquad
 N^2d\ge\frac{2}{P\alpha^2}
       \left((32/9)^2-(8/3)^2\right)>40000.
$$

Use $\log(4/3)\ge2/7$. Every timed watch ticks at spacing $N^{-2}$
there, whatever its offset. All these interior ticks are silent.
The discount has fallen by a factor greater than $\mathrm e$
while the settings have agreed. The same growth estimate lets
a reader [use one earlier cut to recover a later state](age-at-the-cut.md).

We selected this interval using the whole film. **Could a reader
entering halfway tell that everybody agrees?** Seeing $a<W<b$
alone omits the fact that nobody has yet visited $b$. What must a
reader inherit to recognize that occasion?

For a reader who can miss entire passages while looking away, try
[keeping only two numbers per frame](ordered-frames.md).

[Announce agreement](announce.md) marks a tick from the
reports already in hand. The same experiment shows why a
later reader might need to inherit something.
