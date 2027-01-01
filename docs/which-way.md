# Which way does it reach zero?

The two [separated motions](two-strips.md) give opposite late signals,
both approaching zero. A meter with any fixed positive absolute tolerance
will eventually be allowed to report zero for either. Can an earlier
reading settle the direction once and for all?

In Landfall's [*Which Way Is Out?*](https://github.com/Protonk/landfall/blob/0ae637a90ae33828bc557e74b4085e2343cd1427/papers/which-way-is-out/WHICH-WAY-IS-OUT.md)
the joined lamp says that one or the other peg has been passed. The
two leads say which. Eve can keep the joined lamp lit while alternating
leads. Turning the slip over gives reciprocals approaching zero from
alternating sides. Here the equation bounds how much future transport
can still change. That gives the observer a way to retain the direction.

## Give the reader one rule

Start an unforced coast at $x$, with a known lower bound $G(x)\ge e^{-B}$,
$B\ge0$. Let $S(t)$ be the signed sine reading at elapsed time $t$. Any
real linear measurement of norm at most one on a Fourier coefficient
with $|k|=1$ works. Set

$$
P_B(t)=\frac{2B}{e^{2t}-1}\qquad(t>0).
$$

At time $t$ the meter displays $y$ with $|y-S(t)|\le\eta$.

* If $y>P_B(t)+\eta$, keep the positive sign.
* If $y<-P_B(t)-\eta$, keep the negative sign.
* Otherwise the reading is inconclusive. Equality is inconclusive too.

**A recorded sign holds for every subsequent unforced reading.** This
rule needs no energy measurement. With the clock, budget and error
bound given, the test can be applied to each reading independently.
Once it fires, one bit retains the direction. A device that also needs
to say “undecided” needs a third state. Further kicks invalidate the
prediction about that future.

[`SlowMode.lamp`](../APulso/Peg.lean) proves the noisy test. Apply it
to the opposite linear functional for the negative sign.

## Why it works

Let $E(t)=\|u(t)\|_2^2$ in normalized volume, with no factor $1/2$.
Write $S'=-S+N$. Toromi's kinetic energy law and the frequency gap
give $E'\le-2E$. Solenoidality puts the derivative in the nonlinear
term on the output frequency. Projection is contractive, so at $|k|=1$,

$$
|N|\le\sum_p|\widehat u(p)|\,|\widehat u(k-p)|\le E .
$$

Consequently the intervals

$$
I(t)=e^t [\,S(t)-E(t),\, S(t)+E(t)\,]
$$

are nested. The lower endpoint is nondecreasing and the upper endpoint
is nonincreasing. This is [`SlowMode.lower` and `upper`](../APulso/SlowMode.lean).
The nesting holds between **attained** times even without a global
existence assumption. On a global coast their radii are at most
$E(0)e^{-t}$, so they enclose a single limiting amplitude

$$
L=\lim_{t\to\infty}e^tS(t),\qquad |S(t)-e^{-t}L|\le E(t).
$$

This is [`center_limit` and `enclose`](../APulso/CoastSign.lean). If an
energy bound is available, use it immediately. Otherwise compare with
the action already spent since release,

$$
\frac{e^{2t}-1}{2} E(t)
\ \le\ \int_0^t E(s)\,ds
\ \le\ \int_0^t W_0(u(s))^2\,ds
\ \le\ B.
$$

The first inequality integrates $E(s)\ge e^{2(t-s)} E(t)$.
The last uses the lower bound on fresh $G$ at release.
[`stock_price` and `peg_of_floor`](../APulso/Peg.lean) give
$E(t)\le P_B(t)$.

## What the lamp decides

For an exact meter we have all three equivalences

$$
\begin{aligned}
L>0 &\iff \exists t>0,\quad S(t)>P_B(t),\\
L<0 &\iff \exists t>0,\quad S(t)<-P_B(t),\\
L\ne0 &\iff \exists t>0,\quad |S(t)|>P_B(t).
\end{aligned}
$$

Nesting makes one strict crossing sufficient. Conversely $e^tP_B(t)$
tends to zero, so a nonzero leading amplitude eventually clears the
appropriate peg. See [`peg_iff`](../APulso/Peg.lean) and
[`joined_lamp`](../APulso/WhichWay.lean).

The fixed pair in [`which_way`](../APulso/WhichWay.lean) admits $B=1$.
Its two limiting amplitudes are $-L,L$ for some $L>0$. There is a
common finite sample time and a positive absolute error tolerance
at which **every allowed report** certifies the correct direction.
Later the very same meter can report zero for either. The tolerance
depends on the pair. Multiplying a noisy reading by $e^t$ also multiplies
its error by $e^t$.

## Run the experiment

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 -B examples/which_way.py` with Python 3.8 or later.
[The script](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/which_way.py) uses angular quadrature for
the two caps and compares two resolutions. It inserts the estimated
Fourier masses and heat overlap into the cubic error bound. At the
illustrative scale $2^{-14}$ and absolute tolerance $10^{-27}$, the
estimated bounds clear the sign test at delays 29 and 30. By delay 35
they allow a zero report. The script does not certify quadrature
or truncation errors. Lean verifies the inequalities and the
existence theorem independently of these numbers.

After `lake build`, inspect the statements with

```sh
lake env lean --stdin <<'EOF'
import APulso
open APulso APulso.Slice
#check Current.heat_jet
#check Band.sine_limit
#check Overlap.uniform_error
#print FlatPair
#check FlatPair.after
#check persistent_moment
#check SlowMode.enclose
#check SlowMode.lamp
#check SlowMode.joined_lamp
#print SlowMode.TwoEnds
#check which_way
#print axioms which_way
EOF
```

## When neither lamp ever lights

The leading amplitude can be zero. The estimate then gives
$|S(t)|\le E(t)$ on the entire coast. It does not decide the sign
inside that interval, and a finite run of inconclusive readings does
not establish $L=0$.

**Can a nontrivial first-shell reading with $L=0$ change sign
arbitrarily late?** [How late can a sign change?](late-sign.md)
separates two questions. One fixed coast settles, by an argument
using classical time analyticity and long-time asymptotics. Allow the
release to vary and every finite alternating list can occur as late
as we please. A drop in rescaled energy pays for each reversal.
