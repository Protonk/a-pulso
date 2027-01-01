# Read once after switch-off

A family of kicked **velocities** at one clock identifies the whole
transverse profile since the kick. The much smaller signed test also
suffices if we let each replay coast a little. We can prescribe the
entire experiment in advance.

On trial $n=1,2,\ldots$ use a fresh copy of the same background.

1. At $s$ add $e^{-n}e_x\cos y$.
2. Keep the original force up to $H$, then cut it.
3. At $H+1/n$ read the signed vertical test against $\sin x\cos y$ once.

**Any two different profiles give different answers on every sufficiently
large trial.** The trial number from which this holds can depend on the
pair. The claim includes profiles that oscillate in sign arbitrarily
close to their onset. It requires exact data. It gives neither a uniform
finite stopping rule nor a bound on how many digits to keep.

## What is held fixed

Use viscosity one and $0\le s<H$. A $C^1$ amplitude $a$ gives the
background $a(t)e_z\cos x$ and commands $(a'+a)e_z\cos x$. In each
trial keep **that background's recorded commands**, even after the
kick has changed the state. The two histories being compared can have
different commands. [Leaving a controller in charge](information-loss.md)
can give a different answer with exactly the same unedited histories.

Write $v_a^\varepsilon$ for the replay and $T_a(t;\varepsilon)$
for its signed test. This test is one Fourier measurement of the
attained velocity. The lifetime observable $G$ asks a separate question.

At $H$ the derivative may jump. The unedited amplitude on the coast
is $a(H)e^{-(t-H)}$. For any finite $J>H$, the original path through
$J$ has positive discount. All sufficiently small kicks reach $J$.
The proof spends the product of the two original discounts. The
comparison up to $H$ leaves the state error small enough to restart
on the second piece. The equation at the switch uses the right derivative.
See `Arc.nearby_split` and `Nine.small_afterOff` in
[CoastReplay](../APulso/CoastReplay.lean).

## Three records

For any fixed pair, the following are equivalent.

- $a=b$ on $[s,H]$.
- The **full velocities** $v_a^\varepsilon(H),v_b^\varepsilon(H)$
  agree at nonzero amplitudes accumulating at zero.
- The **single signed tests** agree for arbitrarily short positive
  delays $d$, each time using just $\varepsilon=\exp(-1/d)$ and
  reading at $H+d$.

The last assertion includes agreement on any infinite subsequence
of the trials above. By [CoastSchedule](../APulso/CoastSchedule.lean),
`Nine.delayed_record_iff`, any accumulating agreements suffice.
`Nine.scheduled_separation` works for any eventually nonzero amplitude
that tends to zero faster than every power of the positive delay.

If one can repeat the amplitude sweep at each date, there is a second
conclusion. For a distinct pair, within $[H,J]$ only **finitely many**
dates can give agreement at amplitudes accumulating at zero. In particular
every sufficiently short positive delay works for all sufficiently small
nonzero kicks, with the kick threshold allowed to depend on the delay.
The exceptional dates can include $H$ as far as this argument goes.

This also proves the claim about full velocities. Equal fields at $H$
have identical unforced futures for as long as both are attained.
Pick a single separating delay. Equality of fields for a sequence of
kicks would force the same signed tests along that sequence, a
contradiction. Those later observations are used only in the proof.
Conversely, equal profiles have equal derivatives on $[s,H)$ and the
same starting state. Uniqueness gives equality of replays.

See `Nine.finite_coast_exceptions`, `Nine.immediately_after_off`
and `Nine.terminal_state_iff` in [CoastRecord](../APulso/CoastRecord.lean).

## How a later measurement reads an earlier moment

Let $h$ be the difference of the unedited amplitudes, including their
continuations. Set $p(t)=e^{-(t-s)}$, $r_m=1+m^2$. Recall the
[transfer coefficients](one-clock.md#a-complete-description-of-the-measurements)
$L_{k,m}=L^h_{k,m}$, initially zero.

$$
\begin{aligned}
(D+r_m)L_{0,m} &= \mathbf1_{|m|=1}\,ph/4,\\
(D+r_m)L_{k+1,m} &= p(L_{k,m-1}+L_{k,m+1})/2,\\
T_a-T_b &= \varepsilon\sum_{j\ge0}(-1)^j\varepsilon^{2j}L_{2j,1}.
\end{aligned}
$$

**Finite calculation.** Suppose $L_{2j,1}$ vanishes on $[H,J]$
for $0\le j\le n+1$. Then

$$
M_n=\int_s^H e^{-(2n+1)(t-s)}h(t)\,dt=0.
$$

This step works even if the original forces continue after $H$.

First recover $L_{k,m}(H)=0$ for $k+|m|\le 2n+1$. Odd orders at row
one vanish by parity. Work inside the observation interval and reflect
negative rows. When row one is silent through order $k+1$, its equation
gives $L_{k,2}=-L_{k,0}$. The center solves $y'=-y$, so row two has
the same rate. Proceed by increasing $k+m$. Once the inner neighbor
is zero by the smaller diagonals, a row with $L'_{k,m}=\beta L_{k,m}$,
$m\ge2$ and $k>0$, satisfies

$$
L_{k-1,m+1}=2(\beta+r_m)e^{t-s}L_{k,m}.
$$

The multiplier never vanishes and the next rate is $\beta+1$.
At order zero the outer row is identically zero. Thus every row
on that part of the diagonal was zero. Continuity takes us back to
the switch. The extra measured order pays for the center equation.
See `Nine.coast_trace_through` in [CoastTrace](../APulso/CoastTrace.lean).

Now put $X_{k,m}=\int_s^H e^{(k-2n)(t-s)}L_{k,m}(t)\,dt$.
Integrate the row equations by parts using those zero endpoints.
In the same range $k+|m|\le2n+1$,

$$
(r_m+2n-k) X_{k,m} =
\begin{cases}
\mathbf1_{|m|=1}\,M_n/4 & k=0,\\
(X_{k-1,m-1}+X_{k-1,m+1})/2 & k>0.
\end{cases}
$$

Through order $2n$ all divisors are positive. If $M_n\ne0$, every
nonzero contribution has its sign. One path alternating between rows
one and zero gives a strict contribution at $(2n,1)$. But at $(2n+1,0)$
the divisor is **zero**, requiring the two neighboring contributions to
sum to zero. This contradiction recovers the moment. See
[Nine.odd_moment_of_near_orders](../APulso/CoastIntegral.lean)
and [Nine.coast_moment_of_finite_trace](../APulso/CoastMoments.lean).

All these moments together determine a continuous profile. They test
$h$ against polynomials in the invertible coordinate $q=e^{-2(t-s)}$
with positive weight $e^{-(t-s)}$. Approximate $h$ in that coordinate
to get a zero weighted integral of $h^2$. See
[OddMoments](../APulso/OddMoments.lean).
Thus an interval of signed readings at accumulating amplitudes identifies
the earlier profile even under continued forcing (`Nine.later_record`).

## Why one trial per delay suffices

Cutting the force gives a useful restriction on the later traces.
Each coefficient satisfies a finite chain of real first-order equations.
At each transfer, multiplication by $p$ shifts the rates down by one.
Each heat response adds its own rate. Repeated rates are allowed.
See [CoastOrders](../APulso/CoastOrders.lean).

A nonzero trace in this class has only finitely many zeros on the
whole half-line. For $f'=rf+g$, apply Rolle's theorem to $e^{-rt}f$
between consecutive choices of zeros. Infinitely many zeros would
give infinitely many zeros of $g$. Induct down the chain, then use
the homogeneous equation and one zero to go back up. By the moment
calculation some order must have a nonzero trace for every distinct
pair. This proves the finite exception statement.
See [RealRates.zero_of_infinite](../APulso/RealRates.lean).

There is more control near $H$. If the trace is nonzero somewhere
after switch-off, then for some $c>0$ and integer $m\ge0$,

$$
|f(H+d)|\ge c d^m\qquad(0<d\text{ sufficiently small}).
$$

Induct through the same chain. If $f(H)=0$, compare $e^{-rt}f$
to $(t-H)^{m+1}$ by Cauchy's mean value theorem, using the bound
of degree $m$ for $g$. If $f(H)\ne0$, continuity suffices.
See [RealRates.lower_power](../APulso/CoastFlat.lean).

Take the **first** order $k$ whose measured trace is nonzero somewhere
on the coast. A zero signed difference at $t=H+d$ would imply

$$
|L_{k,1}(t)|\le
(J-s)^k\frac{\gamma}{1-\gamma}\int_s^J |p(x)h(x)/4|\,dx,
\qquad \gamma=|\varepsilon|(J-s)<1.
$$

Indeed the lower orders are identically zero there, so divide the
uniform remainder bound by $|\varepsilon|^k$ in the normalized row.
This is `Nine.RowSystem.order_le_of_zero` in [OneClock](../APulso/OneClock.lean).
For $\varepsilon=e^{-1/d}$ the right side is smaller than every positive
multiple of $d^m$ for sufficiently small $d$. This contradicts the
lower bound. The protocol needs no knowledge of $k,m$ or $c$.

The limit is in [FlatKick](../APulso/FlatKick.lean), the induction on
orders in [CoastSchedule](../APulso/CoastSchedule.lean).
In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/switch_record.py` for a pair where $n=2$
already works. At $n=40$ the gap is about $1.2\times10^{-19}$.

## The remaining single-clock problem

Would equality of the signed record **at $H$** entitle us to predict
the same signed answers after a common coast? By the equivalences
above this is precisely the remaining identification question.
There is no example here of distinct profiles agreeing for the
whole amplitude family at $H$.

A first necessary test is whether $L_{2j,1}(H)=0$ for all $j$
already forces $h(H)=0$. Indeed, for the coast the right derivative
of $L_{0,1}$ at such an endpoint is $p(H)h(H)/4$. A counterexample to
this implication would separate the records at the very first
derivative. A positive result would still leave the higher orders.
The [backward kernels](transfer-kernels.md) specify exactly which
functionals have to recover this endpoint value.
