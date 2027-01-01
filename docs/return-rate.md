# What the flow makes and uses

At the chosen instant the signal is zero. Its direct heat response is zero too.
The original vertical wave has gone away, and even the edited velocity
has zero vertical coefficient at the original frequency. **Leave the
fluid alone. The signal immediately returns.**

The flow has populated a row absent from the initial data, the kick and
the force. That row supplies the entire first derivative of the returning
signal through its interaction with the surviving horizontal shear.
We can prescribe either the size of the row or the signed slope, and
bound the action required to do it.

## The experiment

Take $s=1/2$ and $H=1$. From rest, drive $a(t)e_z\cos x$ with
$(a'+a)e_z\cos x$. At $s$ add $\varepsilon e_x\cos y$ and continue
the original force until $H$. Write $p(t)=e^{-(t-s)}$. The horizontal
velocity in this replay $v$ is $\varepsilon p(t)e_x\cos y$.

Let $V_m(t)=\widehat{v_z}(1,m,0;t)$ be the **total** vertical coefficient.
The actual signed test $T$ pairs the velocity with $e_z\sin x\cos y$ by
normalized spatial integration. Its direct heat response per unit kick is $R$.

$$
T(t)=-\tfrac12\operatorname{Im}(V_1(t)+V_{-1}(t)),\qquad
R(t)=\tfrac14\int_s^t e^{2(r-t)}p(r)a(r)\,dr.
$$

The [earlier result](signal-return.md) closed $R$ and both driven rows,
with a signal left in row zero **or** row two. We can now close row zero
as well.

**[Theorem](../APulso/ReturnRate.lean).** There is a constant $c>0$.
For every sufficiently small nonzero kick of either sign, and every
$0<\rho\le 1/8$, we can choose a smooth profile $a$ with

$$
R(H)=V_0(H)=V_1(H)=V_{-1}(H)=0,\qquad
\operatorname{Re} V_2(H)=B=\rho c\varepsilon^2>0 .
$$

Both $R$ and $T$ were nonzero somewhere in $(s,H)$. The profile and
the force vanish through $s$. For $t>7/8$ they vanish again, along
with $R(t)$. The signed impulse of the force on $[s,H]$ is zero and
$3(\int_0^H|a'+a|+|\varepsilon|)<1$.
The profile is chosen **after** the kick amplitude is specified.

## Who makes the next move?

Nothing is switched at the instant of cancellation. For any $7/8<t<1$,
[starting the unforced flow](../APulso/ReturnRate.lean) at $v(t)$
and advancing by $1-t$ gives exactly $v(1)$. Restarting the coast
there lets us measure the next move. The total rows satisfy

$$
V_m'=-(1+m^2)V_m-\frac{i\varepsilon p(t)}2(V_{m-1}+V_{m+1}).
$$

At row one the damping term and the contribution from row zero are
both zero at $H$. Reflection gives $V_{-2}=V_2$. Hence
[the right derivative](../APulso/RowRevival.lean) is

$$
D=T'(H^+)=\frac{\varepsilon p(H)}2 B .
$$

It follows that $T$ is nonzero at every sufficiently short positive
delay. All higher rows are irrelevant for this derivative. The
experimenter supplies the horizontal shear once. The nonlinear flow
creates the other factor in this product and uses it without a second
intervention. The full state still contains the difference at $H$.

For comparison, rotate the original wave to $a(t)e_z\cos y$ and use
the same kick. The [original records](../APulso/NineRecord.lean)
agree, including the vector impulse and the histories of force size, action and fresh $G$.
Both replays arrive. The parallel replay ends at the bare shear, so
its test stays zero forever. Their fresh unforced readings satisfy

$$
0<G(v(H))<G(v_{\parallel}(H))=\exp(-\varepsilon^2/(2e)).
$$

## Three profiles and two exact cancellations

Use a smooth positive bump $\phi$ on $(5/8,7/8)$ extended by zero, and
put $g=4(\phi'+\phi)$. The direct response to $g$ is $p\phi$. Our three
input profiles are $g',g'',g'''$, so their direct responses are
$p\phi',p\phi'',p\phi'''$. All have zero terminal direct response and
zero signed force impulse. See [the seed construction](../APulso/RowSeed.lean).

For any of these inputs $a$, or for $g$, consider the three terminal
readings

$$
\left(-\frac{T(H)}{\varepsilon^3},
      -\frac{\operatorname{Re} V_0(H)}{\varepsilon^2},
      -\frac{\operatorname{Re} V_2(H)}{\varepsilon^2}\right)
  \longrightarrow (F,K,J).
$$

[The limits](../APulso/RowLimits.lean) use the expansion of the full
row system. The cubic normalization is possible because the linear
term in $T$ closes. To see how the columns change upon differentiating
the input, write $L_{n,m}[a]$ for the real coefficient after $n$
transfers, with the factor $(-i\varepsilon)^{n+1}$ removed from the
vertical excess. At order zero the two driven rows carry $R$ and the
others vanish. Each next order takes $p$ times the average of the
preceding neighbors through the heat equation at rate $1+m^2$.

For a $C^1$ profile with $a(s)=0$ the [shifted derivative identity](../APulso/OrderDerivative.lean)
is

$$
L_{n,m}[a']=(\partial_t+n+1)L_{n,m}[a].
$$

Indeed, differentiating through a heat response gives the response to
the differentiated source when the source vanishes at the initial time.
Each multiplication by $p$ contributes one to the shift since $p'=-p$.
This gives the formula by induction, including the first factor of $p$
in the direct input.

At $H$ the three limits are $L_{2,1},L_{1,0},L_{1,2}$. Use the identity
and the row equations, with $R(H)=0$. The update from $a$ to $a'$ is

$$
(F,K,J)\longmapsto\left(F+\tfrac12 p(H)(K+J),\,K,\,-3J\right).
$$

For $g$, positivity of $p\phi$ inside its support gives $K,J>0$.
Now take $(F,K,J)$ for the first column $g'$, so $K>0$ and $J<0$.
The determinant of this column and its next two updates is
$-8p(H)K^2J\ne0$. This proves independence for the
[three actual columns](../APulso/RowColumns.lean) at every sufficiently
small nonzero kick.

At a fixed kick, the vertical dynamics are linear in $a$. Take the
cross product of the first two rows of the **actual** reading matrix.
Its pairing with the last row is the determinant. Normalize by that
determinant to set the last reading to $-\rho c$. The determinant stays
away from zero, so one $c>0$ keeps all coefficients small. This is why
[the cancellation](../APulso/RowTuning.lean) is exact even for a finite
kick. [The size bound](../APulso/ClosedDrive.lean) gives
$\int_0^H |a'+a|\le\rho$ and $\int_s^H a^2\le\rho^2$.

## What does it cost?

Count the action of the actual transverse replay,

$$
A=\int_s^H W_0(v(t))^2\,dt .
$$

This includes the wind. The force budget controls arrival separately.
For duration $L=H-s$ the [necessary bounds](../APulso/RowAction.lean)
are

$$
B^2 e^{-2L}\le L A^3,\qquad 2|D|\le A^2 .
$$

For the first bound, $|\varepsilon|p(t)\le W_0(v(t))$ by the planar
and vertical splitting. Every noncentral row starts empty and has no
direct force. Its incoming transport has norm at most $W_0(v(t))^2$.
Heat damping therefore bounds rows one and three throughout by $A$.
Feeding those bounds into row two gives $|B|\le|\varepsilon|LA$.
Eliminate the kick using $|\varepsilon|^2 e^{-2L}L\le A$.
For the slope bound, multiply the row two integral by the final wind
speed. Its magnitude is no larger than the wind speed at any previous
time, so the product of the two speeds costs at most $W_0(v(t))^2$
inside that integral. This gives $2|D|\le A^2$.

Conversely [a common-force estimate](../APulso/ReplayAction.lean) gives
$A\le16\max(|\varepsilon|,\rho)^2$ here. To see the quadratic dependence,
put $r=\max(|\varepsilon|,\rho)\le1/8$. Discounted comparison keeps the
difference from the original below $2r$ in $W_{-1}$. For this difference
$w$, interpolation gives $W_0(w)^2\le 2r W_1(w)$. The integrated difference
equation then gives
$\int W_1(w)\le r+r^2/2+2r\int W_1(w)$. Absorbing the last
term gives $\int W_1(w)\le 2r$. Use $W_0(v)^2\le 2a^2+2W_0(w)^2$
to conclude.

Set $\rho=|\varepsilon|$. Then $B=c|\varepsilon|^3$ and
$D=\operatorname{sgn}(\varepsilon)p(H)c|\varepsilon|^4/2$.
Inverting these two expressions separately gives the sharp powers
at the fixed dates.

| Prescribe one small target | Least action up to constant factors | Lean theorem |
| --- | --- | --- |
| Positive stored amplitude $B$ | $B^{2/3}$ | `prescribed_storage` |
| Nonzero signed slope $D$ | $\sqrt{\lvert D\rvert}$ | `prescribed_revival` |

These are separate choices of target. At a fixed kick the displayed
slope law ties them together. The constants are bounds, with no claim
of optimality. The cost statements concern this transverse geometry
under the strict budget. The slope law assumes the closed lower rows.
In particular, $|\varepsilon|L<1$ here, as required for the reflection
argument in the slope proof.

## Reproduce the experiment

From the repository root run

```sh
lake build APulso.ReturnRate
lake env leanchecker -v APulso.ReturnRate
```

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/return_rate.py`.

The [numerical example](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/return_rate.py) uses the same smooth
bump up to normalization. It fits weights with six positive rows and
1,024 steps, then replays with twelve positive rows and 4,096 steps.
All computed rows pass directly to the unforced solver. The last
column measures the change in the test divided by a delay of $10^{-5}$.

| Kick | Replay action | Stored row | Predicted slope | Coast secant |
| --- | --- | --- | --- | --- |
| $1/8$ | 4.959e-3 | 1.9531e-14 | 7.40394e-16 | 7.40364e-16 |
| $1/16$ | 1.240e-3 | 2.4414e-15 | 4.62746e-17 | 4.62728e-17 |
| $1/32$ | 3.099e-4 | 3.0518e-16 | 2.89216e-18 | 2.89205e-18 |
| $-1/16$ | 1.240e-3 | 2.4414e-15 | −4.62746e-17 | −4.62728e-17 |

The script chooses $10^{-11}$ as its own scale for $B/|\varepsilon|^3$.
Its prices and residuals are numerical. The existence proof supplies
a positive scale and a neighborhood of zero without certifying those
particular numerical choices.

## What remains external?

One factor in the returning signal is the heat remnant of the supplied
kick. The second row is made entirely by the replay. Can the returning
signal come from an interaction **both** of whose factors were absent
from the initial data, the interventions and the force? In the present
family, removing the horizontal shear leaves only a vertical velocity
independent of $z$, with zero self-advection. That question needs a
different flow.
