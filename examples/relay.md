# Does the new wave have to carry the news?

Run `python3 -B examples/relay.py` with the standard library. Use the
launch in §§1.19.46–49. At wavevectors $(0,1)$ and $(2,1)$ place
the horizontal velocities $(1,0)$ and $b(-1,2)$. Give the vertical
velocity coefficients $\alpha,i\alpha$ at $(1,0),(1,1)$ and add all
conjugate partners. Let $b=i$. Start the horizontal wave at $A=(2,0)$
empty.

For each launch read the effect of the neighbour $p=(1,-1)$ on
$q=(1,0)$, writing $F$ for the vertical coefficients and $h$ for
the horizontal $x$ coefficient at $(0,1)$,
$$
       D_\alpha=\Re(\overline{F_q}(-i h F_p)).
$$
Give $\alpha=i$ and $\alpha=0$ the same kick, adding one to each.
What happens to the difference between them? The script evaluates
$\Delta=(D_{1+i}-D_1)-(D_i-D_0)$.

| Recurrence | Value | First derivative | Second | Third |
| --- | ---: | ---: | ---: | ---: |
| Live equations | 0 | 0 | −8 | 716/5 |
| Suppress the horizontal wave in the planar motion | 0 | 0 | 0 | −20 |
| Omit it from vertical transport alone | 0 | 0 | 0 | −124/5 |

The [second rate](../APulso/RelayAcceleration.lean) in the live equations
can be traced to one term. The horizontal $y$ coefficient at $A$ has
initial rate $-4ib$. It acts on the vertical coefficient at $(-1,-1)$
to reach $p$. Other terms involving $b$ cancel once the recipient's
motion is included. The [change in the comparison](../APulso/RelayComparison.lean)
has second derivative $-8$.

## Remove the wave in two ways

In the second row of the table, set the horizontal coefficients at
$\pm A$ to zero after each differentiation. In the third, let those
coefficients participate fully in horizontal motion. Omit just their
action on vertical velocity. Now the horizontal waves can still change
other horizontal waves that transport vertical velocity.

Both changes remove the second-order effect. Neither makes the third
derivative zero. The different third derivatives distinguish these
two ways of interrupting the transfer.

## Scope of the calculation

The script stores real and imaginary parts as rational pairs.
Each differentiation uses the product rule and the incompressibility
projection at every output key. A finite launch generates finitely
many inputs at each fixed order. No positive time step or spatial
cutoff enters this calculation.

The library proves the live result through second order. The third
derivative and both altered recurrences are formal coefficient
experiments outside Lean. They do not assert existence for modified
equations or a time interval of agreement. With $b=1$ all three
experiments give four zeros. For the live flow the [phase
law](../APulso/RelayPhase.lean) explains why the comparison stays
unchanged at every date. The script also checks the phase law through
order three for $b=3+4i$ against the two axis readings at $b=5$.

## Does the comparison turn while the wave is growing?

Restore both transports. Keep the same kick and labels. Increase
the seed to $b=15i$. Run `python3 -B examples/relay_turn.py` with
Python 3.10 or later and NumPy.

Write $E_i=D_{1+i}-D_i$ and $E_0=D_1-D_0$ for the changes the
kick makes to the individual readings. Compare their order while
watching $S$, the real part of the new wave's $y$ coefficient.

| Time | $E_i$ | $E_0$ | $\Delta=E_i-E_0$ | $S$ |
| ---: | ---: | ---: | ---: | ---: |
| 0.074 | −0.006609 | −0.004226 | −0.002383 | 3.889625 |
| 0.076 | −0.001834 | −0.003054 | +0.001220 | 3.981803 |
| 0.150 | +0.023133 | +0.019251 | +0.003883 | 6.118738 |
| 0.160 | +0.011206 | +0.017670 | −0.006464 | 6.198801 |

The order reverses twice in these samples. Across the first pair
of dates both changes stay negative at every step. Across the second
both stay positive. The measured component of the wave increases at
every step from the first date to the last.

The script also runs the two real-seed controls from §1.19.49.
For $b=15i$ the prediction is $\Delta=D_1(t;15)-D_i(t;15)$.
At any exact meeting of those controls at a value $C$, both
individual changes would equal $C$. The [formula for arbitrary
kicks](../APulso/RelayPhase.lean) would apply to every seed of
modulus 15 at that date.

The calculation advances planar vorticity and vertical velocities
by fourth-order Runge–Kutta, retaining $|k_x|,|k_y|\le m$ and
padding the Fourier grid for products. The table uses $m=19$ and
step $1/4000$. The script varies the cutoff and step size and checks
the four readings and the wave against the controls at every sampled
date.

**Numerical evidence only.** An error below $0.001$ in each
tabulated $\Delta$ for the full flow would give two distinct
returns to privacy by continuity. A positive lower bound on $S$
throughout both intervals would show that the wave is still visible
at each return. The experiment supplies neither bound.
