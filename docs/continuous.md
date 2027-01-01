# Replaying a jump under a continuous force

Take any sequence of partitions with maximum cell length tending to
zero. Deliver the integral of the force over each cell as one kick at
its right endpoint. Insert an extra kick at its prescribed time.
If the regular replay reaches the horizon, its **fresh** terminal $G$
is the limit of the mesh readings. The [strict budget](background.md#where-the-force-budget-enters)
or a [test on the original path](background.md) can guarantee this.
For **discounted** responses, a limit theorem also covers failure.

The jump time need never be a partition node. The partitions need
neither be nested nor have comparable cell lengths.

## What is supplied

Use the [opening conventions](switch-off.md) and a projected force
$f\in C([0,H];\dot H^5)$ with state values. Fix a time $\tau\in[0,H]$
and a state increment $d$. Supply two paths

$$
v:[0,\tau]\to\mathrm{State},\qquad
u:[\tau,H]\to\mathrm{State},\qquad
v(0)=a,\qquad u(\tau)=v(\tau)+d .
$$

Each path is continuous in $\dot H^3$ on its own closed interval and
solves Navier–Stokes with **the same prescribed force** in the right
derivative of every signed Fourier coefficient before its right
endpoint. This is [Arc](../APulso/Arc.lean). The paths take admissible
$\dot H^5$ values throughout. No future force enters the evaluation
of $G(u(H))$.

[Primitive.increment](../APulso/Primitive.lean) constructs a state-valued
primitive $P$ whose increments are the actual row integrals of $f$.
It integrates in Toromi's closed Hilbert subspace to preserve reality,
zero mean and transversality. On a cell $[c,t]$ the
[mesh program](../APulso/Mesh.lean) coasts for $t-c$ and adds
$P(t)-P(c)$. If $c<\tau\le t$, the edited program for that cell is

$$
\mathrm{coast}(\tau-c),\quad
\mathrm{kick}(d),\quad
\mathrm{coast}(t-\tau),\quad
\mathrm{kick}(P(t)-P(c)).
$$

At $\tau=0$ the extra kick comes first. At a shared clock the additions
commute. [Mesh.realized](../APulso/MeshHistory.lean) identifies this
program with the physical-time edit of the original history.

## What converges

Write $h$ for an upper bound on the cell lengths. Let

$$
A_*=\int_0^\tau W_0(v(s))^2\,ds+\int_\tau^H W_0(u(s))^2\,ds,
\qquad q=e^{-A_*}.
$$

Choose $F$ bounding both $W_1(f)$ and $W_0(f)$, and $M$ bounding
$W_0$ on both reference paths. Compactness supplies finite bounds.
Set

$$
E_h=5(1+2M+FH)\,F\,h\,H.
$$

Whenever $E_h<q$, the discrete edited run reaches $H$. Its terminal
field $b_h$ and accumulated action $A_h$ satisfy

$$
\left|e^{-A_h}-q\right|+3q\,W_{-1}(b_h-u(H))\le E_h,
\qquad
|G(b_h)-G(u(H))|\le E_h/q.
$$

[Mesh.track_edited](../APulso/EditedMesh.lean) and
[Tracks.exact_start and fresh_error](../APulso/Track.lean) give the
estimate. [Mesh.edited_tendsto](../APulso/MeshLimit.lean) gives
the limit for arbitrary vanishing meshes. Even when $G(u(H))=0$,
the discount $q$ for the finite reference interval is positive.
The rate can depend on this particular intervention.

A separate guarantee covers **every** partition. If

$$
3\left(\int_0^H W_{-1}(f(s))\,ds+W_{-1}(d)\right)\le G(a)-m,\qquad m>0,
$$

then every edited mesh reaches $H$ with discounted reading at least $m$.
[Mesh.replay_budget](../APulso/MeshBudget.lean) proves this directly
from the force without requiring a supplied solution.
[Mesh.replay_tendsto](../APulso/MeshLimit.lean) gives convergence
of the actual histories' terminal fields in $W_{-1}$, their actions
to $A_*$ and their fresh readings to $G(u(H))$. Under this same
budget [replays_of_budget](../APulso/ForceBudget.lean) constructs
the two continuous pieces, taking $r=W_{-1}(d)$.

## Discounted questions without an existence assumption

Fix $a,f,H,\tau,d$. Follow the edited program with **any** finite
list $C$ of further kicks and coasts. Write $P_C$ for its discounted
switch-off payoff, extended by zero on failure. Using the
[terminal tests](background.md#two-questions-at-the-horizon), set

$$
R_C=T^f_{0,\tau}\big(x\mapsto T^f_{\tau,H} P_C(x+d)\big)(a).
$$

For each $\varepsilon>0$, eventually **all** choices of $C$ give
discounted mesh payoffs within $\varepsilon$ of $R_C$.
[Mesh.edited_uniform](../APulso/MeshValue.lean) requires neither
a supplied path nor a strict budget. The threshold can depend on
the inserted kick and its clock.

On attainment the joint estimate above pays for the whole tail,
since $0\le P_C\le1$ and $P_C$ is $3$-Lipschitz in $W_{-1}$.
If a required arc does not exist through its requested horizon,
[forced_of_discount](../APulso/Continuation.lean) gives actual
prefixes with arbitrarily small discounts. Cut the mesh at one
such prefix. Inside a cell we can close the cut with a partial
impulse and immediately undo it in the remaining program.
[The two cut lemmas](../APulso/EditedFailure.lean) handle failure
before or after the jump. The remaining payoff is at most one,
so the total tends to zero. This argument gives no fresh reading
at an absent endpoint and asserts no instance of breakdown.

## The impulse still pending at the jump

Inside a cell starting at $c$, write $z$ for the applicable reference
path and put

$$
R(x)=P(x)-P(c),\qquad y(x)=z(x)-R(x).
$$

$R(x)$ is the force impulse still awaiting delivery. Subtracting it
cancels the force in the derivative of $y$. If the cell contains the
jump, subtract **the same** $R(\tau)$ on both sides. The corrected
field still jumps by $d$. Delivering the scheduled impulse at $t$
returns the corrected reference to $z(t)$ exactly.

Let $\mathcal N$ be the unforced vector field. The corrected path
has residual $\mathcal N(z)-\mathcal N(y)$. Its $W_{-1}$ price is at
most $W_1(R)+W_0(z)W_0(R)+W_0(R)^2/2$. The action density changes by
at most $2W_0(z)W_0(R)+W_0(R)^2$. Both $W_1(R)$ and $W_0(R)$ are
bounded by $Fh$ and by $FH$. Thus the [residual price](../APulso/Offset.lean)
and the [density error](../APulso/Cell.lean) are each at most
$C=(1+2M+FH)Fh$.

For a piece of length $\ell$ let $q_0$ be the discount of $z$ on
that piece and $D$ the initial $W_{-1}$ distance from $y$. If
$3D+5C\ell<q_0$, a test cancelling the terminal value of $y$ has
positive discounted payoff on the discrete replay. A failed coast
would have payoff zero, so the coast must be attained.

Toromi's stopped comparison then controls the sum of discount
error and weighted field error at cost
$3C\ell$. Switching the reference discount back from $y$ to $z$
costs at most $2C\ell$, once for each term. The stopping bound
$3W_{-1}(\text{field difference})\le1$ pays for the second replacement.

[ForcedOn.tracks_coast](../APulso/TrackCoast.lean) checks this step.
[Tracks.append](../APulso/Track.lean) uses the weighted field error
to pay the starting mismatch on the next piece. Common kicks preserve
the difference. The total allowance is $5C\sum\ell=5CH$, including
the two pieces of the cell that straddles $\tau$.

## A message before the question

For this application supply an original path $v$ on **all** of $[0,H]$.
The post-jump arc $u$ now replaces its suffix. Assume a common modulus
of the original accumulated action and $e^{-A_v(H)}G(v(H))\ge m+3r$.
[Arc.reserve_of_budget](../APulso/Observations.lean) gives this reserve
from the integrated budget with radius $r$ in place of $W_{-1}(d)$.

[continuous_reader](../APulso/ContinuousMemory.lean) chooses the bit
width before the force and the reader before the original run, given
the opening state. The writer can leave one word that works for every
time and every $W_{-1}(d)\le r$. Under the reserve assumption
[Arc.replay_of_reserve](../APulso/ForceBudget.lean) guarantees
all these continuations. The reader uses the word, the original
terminal field, the kick and the exact clocks.

Alternatively, fix bounds $\|a\|_3\le L$ and $\sup\|f\|_3\le K$
in addition to the integrated budget. The [action estimate](../APulso/ActionModulus.lean)
gives a common modulus
$\omega(h)=(8(L+KH)/m^{32})^2 h$.
[reader_of_budget](../APulso/ForceMemory.lean) gives the whole
statement from these inputs. No common $\dot H^3$ bound on the
kicks or edited paths is required.

For the proof, approximate the original once. The
[endpoint and action limits](../APulso/Observations.lean) include
[action inside unfinished cells](../APulso/PartialCell.lean).
The [finite alphabet argument](window.md#a-limit-at-a-fixed-horizon)
selects a recurring word before we name a question. Apply the edited
limit to that question alone. Even the existence of solutions for
other questions is unnecessary.

## Try it

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/forced_replay.py`. The unit
force sustains a unit heat shear. Insert amplitude $z=-1/24$ at
$\tau=1/24$ and switch off at $H=1/8$. The extra amplitude decays
while the force continues to hold the background. The answer is

$$
\exp\left(-\tfrac12(1+ze^{-(H-\tau)})^2\right)=0.6297706275\ldots
$$

[The Lean example](../examples/RestoreShear.lean) supplies both arcs
and proves this limit for arbitrary $z,H,\tau$. The
[script](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/forced_replay.py) uses exact rational clocks
and floating-point heat formulas. It also checks uneven grids,
endpoint jumps and jumps at existing nodes.

## What remains

The [continuation theorem](background.md#why-the-replay-exists)
constructs the regular arcs from the strict budget. It uses the
partition-independent $\dot H^3$ bound and lower semicontinuity.
The stronger [uniform $\dot H^3$ mesh rate](cells.md#compare-two-meshes)
and convergence of the intervention price still have paper proofs.
[A pair of returning flows](nine.md) shows why the original scalar
profiles alone cannot determine even one fixed edited reading exactly.
