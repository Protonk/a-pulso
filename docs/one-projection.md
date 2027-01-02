# Prepare one measurement of the water

Take away the [questions about possible futures](prepare-the-question.md).
Give the older reader access to the present energy and to Fourier
coefficients, each within any requested positive error. On any
unforced coast starting with motion they can prepare **one finite
linear measurement** that never again takes its opening value.

They can do something more. Name a relative error in advance.
For every sufficiently short positive delay the younger reader
can estimate the elapsed time to that relative error from the
old and new values of the measurement. The interval of validity
extends all the way down to zero. The smaller the change, the
more digits the readers may need.

Use [normalized volume](../paper/A-PULSO.md#111-the-problem-at-an-attained-instant)
and write $\langle\cdot,\cdot\rangle$ for the real spatial inner
product. All norms in this note without a subscript are spatial
root mean squares. Set the origin at the first cut. Both cuts
must be attained on the same unforced coast.

## What the older reader does

Let $a=u(0)\ne0$ and $E=\|a\|^2$. Choose $0<\varepsilon<1$.
For a rational mean-zero solenoidal trigonometric polynomial
$f$ form

$$
 \begin{aligned}
 R&=E-2\langle a,f\rangle+\|f\|^2, &D&=\|\nabla f\|^2,\\
 C&=\|\Delta f\|+\sqrt E\,W_1(f).
 \end{aligned}
$$

Search for $f$ and a rational $\eta>0$ with

$$
 C\sqrt{R+2\eta}<\varepsilon D .
$$

A certified upper bound on $E$ works wherever $E$ appears.
Interleave the tests and their refinements. Approximating $a$
in $H^3$ keeps $C$ bounded by [§1.1.4](../paper/A-PULSO.md#114-pair-the-two-transport-terms),
takes $D$ to a positive limit and takes $R$ to zero with the
true energy. Hence finitely many readings suffice.

Leave $f,\eta,\varepsilon$ and access to the opening value
of $P=\langle u,f\rangle$ to refinable precision. The younger
reader needs only this same projection at their cut. It is
also half the instantaneous energy change on adding $f$, less
$\|f\|^2/2$.

## What the younger reader can infer

Let $b(t)=P(0)-P(t)$. For every attained $h>0$,

$$
 b(h)>0,\qquad
 b(h)<\eta\quad\Longrightarrow\quad
 (1-\varepsilon)Dh\le b(h)\le(1+\varepsilon)Dh .
$$

Thus $b(h)/D$ estimates $h$ whenever a small drop is certified.
For a numerical estimate reserve part of the requested error
for rounding. Strict tests for $b(h)>0$ and $b(h)<\eta$ both
terminate at sufficiently short positive delays. There is no
promise of recognizing equality at the threshold.

To prove it, integrate the equation against $f$. Incompressibility
gives $\langle (u\cdot\nabla)f,f\rangle=0$. Hence

$$
 \begin{aligned}
 P'&=\langle u,\Delta f\rangle+\langle (u\cdot\nabla)f,u\rangle,\\
 |b'-D|&\le C\|u-f\|\le C\sqrt{R+2b}.
 \end{aligned}
$$

Here we used $\|\nabla f\|_\infty\le W_1(f)$ and
$\|u(t)\|^2\le E$. While $b\le\eta$ the derivative lies in
the stated positive band. If $b(h)<\eta$, a last visit to
$\eta$ would require an increase from that visit through $h$,
a contradiction. The band therefore applies on the whole
interval. [Lean checks this scalar argument](../APulso/OpeningReading.lean)
in `OpeningReading.projection`. The estimates supplying its
hypotheses and the examples below are hand arguments.

Energy alone already detects change on a nonzero unforced
coast. It cannot in general place a positive lower bound on
the elapsed time. Launch $\sqrt2\cos(kx)e_y$ for any positive
integer $k$. The same two energies $1$ and $e^{-2}$ occur
$k^{-2}$ apart.

## Hide energy from the older reader

Run a finite adaptive preparation on $A\cos x\,e_y$, $A>0$.
Ask only for Fourier coefficients or finite linear combinations
of them. Let $L\ge1$ cover every frequency inspected and every
frequency in the prepared measurements.

Pick $m>L$ and launch

$$
 (b\cos(mz),\ A\cos x-c\sin x\cos(mz),\ 0),\qquad b>0.
$$

The first component follows heat. The second satisfies
$v_t=\Delta v-b e^{-m^2t}\cos(mz)\,\partial_x v$.
Only $x$ frequencies $\pm1$ and $z$ frequencies divisible by
$m$ occur in $v$. The symmetry $(x,z)\mapsto(-x,z+\pi/m)$
leaves just one visible amplitude $A f(t)+c g(t)$ multiplying
$\cos x$. At zero, $(f,g)=(1,0)$ and $(f',g')=(-1,b/2)$.
For every sufficiently small $h>0$ choose

$$
 c=A(1-f(h))/g(h)\longrightarrow 2A/b .
$$

All the opening data fit. **Every selected coefficient returns
exactly at once.** The completion can depend on $h$. With
$b^2=\sqrt2 A$ the hidden energy tends to $\sqrt2 A$.

There is a smaller sharp answer for this particular opening
record. [How much energy can we hide?](hidden-energy.md) gives
the threshold $4A/\pi$, including what happens at equality.
These examples concern finite Fourier measurements. A spatial
point evaluation, for example, can see infinitely many modes.
