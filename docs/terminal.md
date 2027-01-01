# What reaches the unforced future?

**An intervention can reveal a hidden direction in the fresh lifetime
observable $G$ itself.** In the [parallel shear test](late-kick.md), the
edited endpoint was the same for every hidden direction. This time the
test wave interacts with the flow. A match produces a low frequency
whose heat decay is much slower than that of either input wave.

## The question and the two bounds

Start and finish at rest by any time $T>0$. Schedule three kicks with
equal positive gaps, zero net impulse and $\sum_j W_{-1}(d_j)\le1/4$.
Keep the [public record](late-kick.md#the-experiment), including every
future reply and the scalar readings before and after each kick.

The writer sees the signed schedule and stores a fixed number of bits.
Erase the schedule. The reader now chooses any admissible kick $d$ of
size $W_{-1}(d)\le r$, with $0<r\le1/24$. Insert it immediately after
the **second** kick and replay the remainder. Estimate $G$ of the edited
endpoint. All edits have a budget margin of at least $1/8$, so the
unforced future is global. The question concerns its quantitative value.

| Allowed absolute error | Additional memory |
| --- | --- |
| $r^2/100000$ | No fixed number of bits suffices. |
| $16r^2$ | Zero bits suffice. Always answer $1-16r^2$. |

[`Modes.fresh_scale`](../APulso/Terminal.lean) checks both statements
for this same experiment. The constants leave a large interval open.

**Fixing the horizon.** Choose $H>0$ before the message width. Allow
a visible coast at rest before the first kick. For each return of
duration $2h\le H$, put the wait $H-2h$ first. The kicks now fall at
$H-2h,H-h,H$. Every mark shifts by the same amount within each family
of matching histories. The added coast costs zero action and the edit
after the second kick still sees the whole second coast. The new cut
is 4, counting the initial wait. A reader at this fixed $H$ would
therefore work on the original family of duration at most $H$.
[`Modes.no_fresh_memory_at`](../APulso/FixedHorizon.lean) rules this
out at the same fine tolerance. The query time can still vary with $h$.

**Fixing both clocks.** Prescribe $0<\tau<H$ before the width. Use
$2h\le\min(\tau,H-\tau)$ and put the three kicks at $\tau-h,\tau,\tau+h$.
Every original run waits at rest before and after the return. The edited
run coasts for $s=H-\tau-h$ after the last kick. The same table controls
all waits, so even the smallest guaranteed separation, evaluated at
$H-\tau$, rules out a fixed width at error $r^2 e^{-4(H-\tau)}/100000$.
Only the direction and size of the probe are left to the reader.
[`Modes.no_fresh_memory_between`](../APulso/FixedClocks.lean) uses
the physical edit time. At $\tau=H$, [`History.room.fresh_at_end`](../APulso/Physical.lean)
gives the exact answer $G(b+d)$ from the known endpoint $b$ and the
probe $d$. No message is needed.

## Which direction was it?

Take $n$ horizontal lattice vectors $p_i=(x_i,0,z_i)$ of common length
$N=MD$. Start with [rational points on a circle](late-kick.md#hiding-a-direction),
clear denominators and dilate by $2M$. The factor $D$ depends on the
finite family. We can increase $M$ freely. Write $e_2=(0,1,0)$.

In row $i$, all original kicks are multiples of $N e_2\cos(p_i\cdot\xi)$.
Let each coast have length $h$ and attenuation $\delta=e^{-N^2h}$.

| Time | Signed increment | Outgoing amplitude |
| --- | ---: | ---: |
| $0$ | $-1/16$ | $-1/16$ |
| $h$ | $(1+\delta)/16$ | $1/16$ |
| $2h$ | $-\delta/16$ | $0$ |

The action is $(1-\delta^2)/256$. [`Modes.longTurn_record`](../APulso/LongTurn.lean)
checks equality of the entire original record across the rows.

Column $j$ adds a wave just after the reversal. Put $\ell=(1,1,0)$,
$q_j=p_j+\ell$, $\gamma=r/2$, and take

$$
d_j^{\rm test}=N\gamma v_j\cos(q_j\cdot\xi),\qquad
v_j=\left(-\frac{1}{1+x_j},1,0\right).
$$

The tilt makes $q_j\cdot v_j=0$. [The probe](../APulso/Oblique.lean)
costs at most $r$ in $W_{-1}$. At the opening of the edited coast the
two advection orders generate sines at $q_j+p_i$ and $q_j-p_i$.
At a match the difference is $\ell$. Its polarization after pressure
projection is exactly

$$
P_\ell\big((e_2\cdot q_j)v_j-(v_j\cdot p_j)e_2\big)=(-1,1,0).
$$

Every other generated frequency at that instant has length at least
$M$. [Wave algebra](../APulso/Interaction.lean) ·
[Lattice gaps](../APulso/ObliqueShell.lean) ·
[Projected interaction](../APulso/Resonance.lean)

## An estimate for the full equation

Write $a$ for the field just after insertion. Compare the true second
coast with the explicit reference

$$
v(t)=e^{-N^2t}a+(1-e^{-2N^2t})b,\qquad
b=\begin{cases}
\dfrac{r}{128}(-1,1,0)\sin(\ell\cdot\xi)& i=j,\\
0&i\ne j .
\end{cases}
$$

The derivative of the growing term accounts for the matching difference
frequency. In $W_{-1}$ the other generated rows cost at most
$E=N^2(2+D)/M$. Using the same heat rate for the two input waves costs
at most $4N$. Diffusion of $b$ and all interactions involving it cost
at most $3N$ by Toromi's field difference estimate.
[`Transfer.forced`](../APulso/Approximation.lean) certifies the resulting
residual rate $7N+E$. The true flow can develop further modes.

The closing kick cancels the original shear in the reference. Compare
what remains with $b$. Toromi's residual estimate applies with any
common continuation. To recover the **undiscounted** reading, cancel
each candidate endpoint in turn. Each cancellation attains that
candidate's maximum discounted reply since $G(0)=1$. This bounds the
difference of the weights, allowing us to remove them. The budget
floor still holds after any common unforced wait by restart.
[Cancellation](../APulso/Fresh.lean) · [Waiting](../APulso/Wait.lean)

Let $F_{ij}(s)$ be the fresh reading after replay and another $s\ge0$
units of unforced evolution. [`Modes.endpoint`](../APulso/Endpoint.lean)
and the [low sine calculation](../APulso/Target.lean) give

$$
\left|F_{ij}(s)-
\begin{cases}
g_r(s)&i=j,\\
1&i\ne j
\end{cases}\right|
\le 48h(7N+E)+9\delta,\qquad
g_r(s)=\exp\!\left[-\tfrac12\left(e^{-2s}r/128\right)^2\right].
$$

Choose $h=c/N^2$. First take $c$ large to suppress $9e^{-c}$, then $M$
large to make the rest small and fit $2h$ into $T$. For any $n$ and
any positive error, **one family works simultaneously for all $s\ge0$**.
The gap $1-g_r(s)$ tends to zero with the wait.

## Reading the table

Fix a finite wait $s$. Whenever $2\varepsilon<1-g_r(s)$, choose the
approximation error small enough to keep the gap above $2\varepsilon$.
Column $i$ now separates row $i$ from every other row. Two rows sharing
the same message and record can differ by at most $2\varepsilon$ in each
column. Given $b$ bits, use $n=2^b+1$. Even asking whether $F_{ij}(s)$ is below
a fixed level strictly between $g_r(s)$ and one defeats bounded memory.
[`terminal_table`, `no_terminal_memory` and `no_terminal_decision`](../APulso/Terminal.lean)

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/terminal.py` for a [rational check](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/terminal.py)
with five directions, $r=1/24$ and $\delta=2^{-40}$. It verifies the
wave geometry and evaluates the error bound. In units of $10^{-12}$,
the certified intervals for $1-G$ are

| Reading | Match | Other direction |
| --- | ---: | ---: |
| Immediately | $[52973,52991]$ | $[0,9]$ |
| Any wait in $[0,1]$ | $[359,52991]$ | $[0,9]$ |

Thus $10^{-8}$ immediately and $10^{-10}$ through one further time
unit still distinguish the rows. [Lean checks the tolerances](../APulso/Resolution.lean).

## Why the scale is quadratic

For **any** history ending at rest, let $Q$ be its original discounted
reading. If $3W_{-1}(d)<Q$, the edited terminal velocity $u'$ satisfies

$$
Q W_{-1}(u')\le W_{-1}(d),\qquad
1-G(u')\le 2\left(\frac{W_{-1}(d)}{Q}\right)^2.
$$

On each coast a [stopped comparison](../APulso/CoastDistance.lean)
controls the field difference multiplied by the original discount.
Common kicks preserve the difference. [`History.edit_distance`](../APulso/Distance.lean)
propagates this bound through the suffix, even for nonzero original
endpoints. For the second inequality, let $X=W_{-1}(u')\le1/3$.
On every unforced prefix the inverse-frequency mass stays below or
equal to $X$. Writing $J=\int W_1$ and $A=\int W_0^2$, Wiener
interpolation gives $A\le XJ$ and dissipation gives $J\le X+A/2$.
Hence $A(1-X/2)\le X^2$. [`quadratic_tail`](../APulso/SmallTail.lean)
converts this into a bound on $1-G$.

For our returns $Q\ge1/4$. The resulting interval $[1-32r^2,1]$
gives the constant answer above [even when the mark is chosen late](../APulso/Coarse.lean).

## Must the action concentrate?

These histories can spend nearly $1/256$ of action in a shrinking time
interval. Suppose instead that for every original history and every
interval $I$ we have $\int_I W_0(u)^2\,dt\le\omega(|I|)$ for one common
$\omega(\ell)\to0$ as $\ell\downarrow0$. Keep the strict budget and
allow any number of kicks. **Does a finite message now suffice for
every late kick at fixed accuracy?**

**Yes.** [One time scale is enough](window.md), even when the reader
chooses an insertion time inside a coast. Let the kick evolve on its
own. Near the endpoint, use the evolved kick and the public terminal
state. Earlier in the run, replace the kick by a smoothed one at
the original time. Those replacements admit a finite catalogue.

[Modes.return_concentration](../APulso/Concentration.lean) applies
the general necessity result back to the returns above. The fixed
accuracy obstruction itself forces concentration somewhere in the
family, independently of the explicit calculation of $1/256$ in
the limit.
