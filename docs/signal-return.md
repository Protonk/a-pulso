# After the signal returns to zero

A horizontal kick transports a vertical wave into two new Fourier
rows. Can the signal in those rows return exactly to zero after it
has already changed the flow?

**Yes.** Even when both complex coefficients vanish, we can still
distinguish the two edited flows by their fresh switch-off readings.
Keeping a single signed measurement **throughout** the replay gives
more information. In the transverse geometry it determines the original
amplitude at every time on the replay interval.

## Two returns and the order of choice

Keep [the experiment with rotated waves](nine.md). A continuous force with
amplitude $a'+a$ sustains $u_x=a(t)e_z\cos x$ or $u_y=a(t)e_z\cos y$.
At $s=1/2$ insert $\varepsilon e_x\cos y$ and continue each original
force to $H=1$. The edited arcs are $v_x,v_y$. Each contains the same
horizontal shear $h(t)=\varepsilon e^{-(t-s)}e_x\cos y$.

In the transverse replay write $w=(v_x-u_x-h)_z$ and
$w_m(t)=\widehat w(1,m,0;t)$. We track two signals during the replay.

$$
R(t)=\frac14\int_s^t e^{2(r-t)}e^{-(r-s)}a(r)\,dr,\qquad
T(t)=-\frac{\operatorname{Im} w_1(t)+\operatorname{Im} w_{-1}(t)}2 .
$$

$R$ is the direct heat response per unit kick. $T$ is the actual
normalized spatial pairing with $\sin x\cos y$, including all further
transport. The [first-order limit](../APulso/ReturnLimit.lean) is
$T(H)/\varepsilon\to R(H)$.

| What is fixed first? | What vanishes exactly? | What survives? |
| --- | --- | --- |
| [One background profile](../APulso/ReceivingRows.lean), then any sufficiently small nonzero kick | $R(H)$ | $\operatorname{Re}w_0(H)<0$ |
| [The kick](../APulso/SignalReturn.lean), sufficiently small and nonzero, then a profile chosen in a fixed two-dimensional family | $R(H)$, $T(H)$ and both $w_{\pm1}(H)$ | A nonzero real part in $w_0(H)$ or $w_2(H)$ |

Both constructions work for either kick sign. Both yield

$$
0<G(v_x(H))<G(v_y(H))=\exp\!\left(-\frac{\varepsilon^2}{2e}\right).
$$

Each replay reaches $H$. The inequality concerns the new unforced futures
starting there. The [planar comparison theorem](nine.md#from-a-surviving-row-to-fresh-g)
requires only a surviving vertical difference from the horizontal reference.
We use no estimate of the entire vertical tail.

## Where the signal went

At the original wavevector the [exact equation](../APulso/ReturnSignal.lean) gives

$$
\boxed{\operatorname{Re}w_0(H)=-\varepsilon e^{-(H-s)}\int_s^H T(t)\,dt.}
$$

The row at $(1,0,0)$ has heat rate one. Its propagation factor
$e^{-(H-t)}$ combines with the shear's decay $e^{-(t-s)}$ to give
the same weight at every time. This identity holds on any attained
replay with $\varepsilon\ne 0$, with no smallness hypothesis.

At $(1,2,0)$ the rate is five. Four units of damping remain, so the
same signal has a different effect there. Put

$$
M_k(a)=\int_s^H e^{k(t-H)}R(t)\,dt,\qquad D=e^{-(H-s)} .
$$

The [second-order limits](../APulso/ReturnLimit.lean) for a fixed profile are

$$
-\frac{\operatorname{Re}w_0(H)}{\varepsilon^2}\longrightarrow D M_0(a),
\qquad
-\frac{2\operatorname{Re}w_2(H)}{\varepsilon^2}\longrightarrow D M_4(a).
$$

These limits follow from finite error bounds. With
$\gamma=|\varepsilon|(H-s)<1$ put

$$
E=\frac{\gamma}{1-\gamma}\int_s^H
       \left|e^{-(t-s)}a(t)/4\right|\,dt .
$$

The error in the first normalized quantity is at most $D(H-s)E$.
In the [second](../APulso/SideSignal.lean) it is at most $2(H-s)E$.
The second row has two neighbors. Row one supplies the direct
signal up to error $E$ per unit kick, while row three contributes
at most $E$. These bounds include every Fourier row.

## Fixing the profile first

Take

$$
P(t)=\max(0,(t-s)(H-t))^5,\qquad A(t)=4(P''(t)+P'(t)).
$$

The power of five allows four continuous derivatives through both joins.
For $a=A$ the direct signal is exactly $e^{-(t-s)}P'(t)$. It vanishes
at $H$. Its integral is strictly positive by integration by parts,

$$
M_0(A)=\int_s^H e^{-(t-s)}P(t)\,dt>0.
$$

The [fixed-profile theorem](../APulso/ReceivingRows.lean)
`Nine.returnPulse_separation` applies to every positive multiple
of $A$. It certifies a surviving negative real coefficient at the
original frequency for all sufficiently small nonzero kicks.
This step alone leaves open whether $T(H)$ is exactly zero.

## Fixing the kick first

The second profile is $A'$. Both profiles and both sustaining forces
are zero through the kick and again at $H$. Each force integrates to
zero over $[s,H]$. The [two moment identities](../APulso/ReturnProfile.lean)
are

$$
\begin{aligned}
M_k(A)&=(1-k)\int_s^H e^{k(t-H)}e^{-(t-s)}P(t)\,dt,\\
M_k(A')&=(1-k)M_k(A).
\end{aligned}
$$

Thus $M_0$ is positive for both. $M_4$ is negative for $A$ and positive
for $A'$. For all sufficiently small nonzero kicks the **actual**
terminal coefficients have the following signs.

| Profile | $\operatorname{Re}w_0(H)$ | $\operatorname{Re}w_2(H)$ |
| --- | --- | --- |
| $A$ | $-$ | $+$ |
| $A'$ | $-$ | $-$ |

The two columns are independent. No nontrivial combination can cancel
both. On the other hand, one linear equation in two coefficients always
has a nontrivial solution. Write $X=T_A(H)$ and $Y=T_{A'}(H)$ for the
actual measurements at the chosen kick. Choose

$$
a=pA+qA',\qquad pX+qY=0,\qquad |p|+|q|=\delta .
$$

For example, rescale $(Y,-X)$ if either reading is nonzero, and use
$(\delta,0)$ if both vanish. The [budget estimate](../APulso/MixedProfile.lean)
fixes $\delta>0$ before the kick is known. Every resulting force and
sufficiently small kick satisfy $3(\int_0^1|a'+a|+|\varepsilon|)<1$.

Why can we combine *actual* readings this way? With the horizontal kick
fixed, the vertical equation is linear in the background profile.
[`RowSystem.combine` and `RowSystem.unique`](../APulso/RowLinearity.lean)
establish superposition for the whole bounded family of rows.
[`combine_rows`](../APulso/ReceivingRows.lean) identifies their combination
with the coefficients of the independently constructed regular replay.
The kick is applied exactly once.

The [reflection and parity identities](../APulso/RowSilence.lean) give
$w_1(t)=w_{-1}(t)=-iT(t)$. Thus **each** driven coefficient vanishes
at $H$. If both had been silent throughout, all remaining rows would
solve a homogeneous system from zero and vanish as well. The surviving
coefficient proves the test was nonzero at some strictly earlier time.
[`Nine.simultaneous_return`](../APulso/SignalReturn.lean) records the
whole experiment, including a nonzero earlier direct response.

## How much of the measurement matters?

Give a reader the [original record](nine.md#what-the-reader-gets), the
terminal direct response of the original vertical $x$ wave and both
complex driven rows of the edited terminal state. The transverse and
parallel experiments agree on all of these data. The strict inequality
of fresh $G$ proves [no exact reader exists](../APulso/SignalRecord.lean).

Now keep the **whole signed test history**. Within the transverse
family, for a known nonzero kick with $|\varepsilon|(H-s)<1$ and
$s<H$, [`Nine.test_history_iff`](../APulso/SignalHistory.lean) says

$$
T_a|_{[s,H]}=T_b|_{[s,H]}
\quad\Longleftrightarrow\quad
a|_{[s,H]}=b|_{[s,H]} .
$$

Subtract the two systems. The trace fixes both driven rows. With
these differences zero, the other differences vanish by uniqueness.
The equation of either driven row now forces the source difference to
vanish. Continuity gives the terminal value too. In particular,
`Nine.quiet_iff_carrier` shows that silence throughout is equivalent
to seeing just the horizontal shear throughout.

This is exact identification within a specified geometry. The parallel
geometry, in which every such shear leaves the vertical wave alone,
explains why the geometry matters. The argument supplies no stability
estimate for recovering a profile from noisy measurements.

## Try it

Run `lake build APulso.SignalRecord APulso.SignalHistory` from the project root.
In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/signal_return.py`. The [script](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/signal_return.py)
chooses $p,q$ on a grid with 512 steps and $|m|\le5$, then keeps them
fixed while checking the return with 2048 steps and $|m|\le10$.
It evolves the difference from the analytical direct signal to resolve
the small feedback contribution. For $\varepsilon=1/16$ the peak $|T|$
is about $10^{-7}$, the terminal residual is about $4\times10^{-22}$
in magnitude and the surviving row at $m=2$ is about $-10^{-11}$.
The floating-point experiment illustrates the mechanism. The Lean
theorem proves exact cancellation for sufficiently small kicks without
specifying a numerical cutoff.

## One clock and many kicks

Fix **one** transverse profile and the kick time. Suppose we can read
only $T(H)$, but we can repeat the replay for every sufficiently small
signed kick amplitude. If every terminal reading is zero, must the
profile vanish on $[s,H]$? The construction above chooses its mixture
after the kick is known. [One clock and many kicks](one-clock.md) takes up this order of choices.
