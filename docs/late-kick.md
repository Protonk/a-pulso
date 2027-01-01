# Choosing a kick after the history is gone

**Three scheduled kicks and one fixed insertion point suffice to defeat
every uniform bit bound.** The reader can even ask a yes-or-no question.
Would this extra kick have increased the final discounted reading $Q$?

The [earlier positive result](fixed-accuracy.md) lets the writer see the
extra kick before sending a message. Here the writer knows only a size
ceiling $r$. The reader names the kick after the message has been written
and the signed schedule erased.

## The experiment

Fix any time ceiling $T>0$ and $0<r\le 1/24$. Start at rest, kick three
times with equal positive gaps, and finish at rest by time $T$ with zero
net impulse. Require $\sum_j W_{-1}(d_j)\le 1/4$. Insert any admissible
$d$ with $W_{-1}(d)\le r$ **immediately after the first kick**, and replay
the remaining schedule unchanged. Every replay is attained since

$$
3\left(\sum_j W_{-1}(d_j)+W_{-1}(d)\right)\le 7/8=G(0)-1/8.
$$

Give the reader the net impulse and the [entire table of future
answers](causal-archaeology.md) from the original endpoint, including
failures. Also give the time, kick size if applicable, $W_{-1}$ and $W_0$
of the field, $G$, action and cumulative discounted price after **every**
operation. The writer sees the whole history and may add $b$ bits to
this record. The requested number is

$$
F=-\log Q_{\rm edited}+\log Q_{\rm original},\qquad Q=e^{-A}G(u).
$$

For $0\le\varepsilon<r/16$, **no finite $b$ guarantees absolute error
at most $\varepsilon$**. Allowing the mark to be chosen late includes
this experiment. At the same fixed mark, if the kick is announced early,
one rounded scalar suffices at every positive tolerance, uniformly in $d$.
See [Modes.no_uniform_memory, no_joint_memory, no_decision_memory and
announced](../APulso/LateKick.lean).

## Hiding a direction

For any $n$ choose $n$ integer wavevectors on one circle of radius $N$.
For $t=1,\ldots,n$ take

$$
p_t=\frac{N}{1+t^2}(2t,0,t^2-1).
$$

Take $N$ a sufficiently large multiple of the product of the denominators.
The first coordinate is positive and $t(p_t)_1=N+(p_t)_3$, so even the
pairs of opposite rows are disjoint. We can fit two half-lives
$\tau=\log(2)/N^2$ into $T$. The radius may grow with $n$.
[Lattice construction](../APulso/Directions.lean) · [Short histories](../APulso/LateKick.lean)

Write $U_p(x)(\xi)=Nx\cos(p\cdot\xi)e_2$. These velocities point along
the second axis and are independent of that coordinate. Even a sum of
two such waves has zero advection. Heat halves both amplitudes in time
$\tau$. For $B=W_0(u)/N$, a half-life adds $3B^2/8$ to the action and
the entire unforced tail from $u$ costs $B^2/2$. For a single wave
$B=W_{-1}(u)=|x|$.

The hidden direction is $p$. Kick along it with amplitudes
$1/12,-1/8,1/24$ at times $0,\tau,2\tau$. The outgoing amplitudes
are $1/12,-1/12,0$. The two coasts together cost $1/192$. All original
records agree, including every future answer since the terminal velocity
and action agree. [Modes.turn_record](../APulso/Return.lean)

## Asking about cancellation

Choose $q$ from the same list and insert $U_q(-r)$. The two coasts now
start with coefficient pairs $(1/12,-r)$ and $(-1/12,-r/2)$ along $p,q$.
Matching rows combine **before** taking absolute values. Disjoint rows
contribute their absolute values separately.

| Question | First $B$ | Second $B$ | Change $F$ |
| --- | --- | --- | --- |
| $q=p$ | $1/12-r$ | $1/12+r/2$ | $r^2/2-r/32$ |
| $q\ne p$ | $1/12+r$ | $1/12+r/2$ | $r^2/2+3r/32$ |

Each [edited run](../APulso/DirectionalReply.lean) ends at $U_q(-r/4)$.
Thus $F$ is $3/8$ times the sum of the two squared entries, plus the
common tail $r^2/32$, minus $1/192$. The first answer is negative
and the second positive. Asking about $q$ tests whether $p=q$.

If the writer knows the column $q$, one bit gives the exact answer.
If the reader chooses the column later, two rows sharing a message
must agree within $2\varepsilon$ in every column. Asking about the first
row's own direction separates it from the second by $r/8$. Hence the
[sharp bound for this table](../APulso/LateKick.lean) is

$$
b\text{ bits suffice}\quad\Longleftrightarrow\quad
\varepsilon\ge r/16\quad\text{or}\quad n\le 2^b.
$$

At equality the common midpoint $r^2/2+r/32$ costs zero bits. Below
it, naming the row is necessary and sufficient. Taking $n=2^b+1$
[rules out](../APulso/Separation.lean) any proposed width for the full
ball below this threshold. The midpoint bound applies only to the table.

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/late_kick.py` for [five directions](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/late_kick.py)
at $r=1/24$. In units of $1/2304$ the diagonal is $-1$ and every other
entry is $11$. At one unit of error, five rows need three bits.

## How Lean identifies the coasts

[Modes.pair_advection](../APulso/Modes.lean) checks the Fourier
calculation. [HeatRay.coast](../APulso/Heat.lean) and
[Modes.pair_half](../APulso/HalfLife.lean) turn it into actual Toromi
velocities and actions. The key step, `ForcedOn.identify`, works for
any regular unforced reference path. Zero residual gives equal discounted
readings after any common terminal kick. Cancelling the reference endpoint
gives a positive reply, proving attainment. Cancelling each candidate in
turn equates their maximal readings, hence their actions. Since only rest
has $G=1$, the same kick must cancel both endpoints.

## What can reach the endpoint?

For every column, [Modes.fresh](../APulso/LateKick.lean) gives the
edited switch-off value $G=\exp(-r^2/32)$ with **zero bits**. All the
information about the hidden direction in $Q$ came from the action
spent during replay.

**Can estimating $G(u_{\rm edited})$ alone at fixed accuracy require
unbounded memory when the kick is chosen late?** The strict budget
already guarantees a global unforced future. Its quantitative value
can still reveal the hidden direction. [An oblique test wave](terminal.md)
creates a nonlinear interaction while preserving equality of the original
public records. The effect survives a further unforced wait.
