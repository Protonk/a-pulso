# Who rang while you waited?

Start one [timed watch](water-clock.md#the-instructions) at zero.
Give it company. Put one tick of each of $m$ other watches
inside its first wait. Fix the names and tick dates.

**Choose any subset of the names.** There is a smooth spatial
shear with continuous prescribed force on which exactly those
watches double during the wait. Every permitted rounding gives
that result.

Change the subset. At the two ends keep the exact velocity, the
accumulated action and the answers to every continuation question.
Keep the whole future. Even *inside* the wait, at every date, keep

* the energy, squared slope and every Sobolev norm,
* every Wiener sum $W_j$, hence also the cumulative action,
* the rate at which the force does work and
* the switch-off reading $G$, fresh or discounted.

Keep one more thing. Give the reader the ordered film of the
velocity **and the force together**, with the dates rubbed out.
It too is the same up to increasing reparametrization.

Give these records separately. Attaching the cumulative action
to each undated photograph here would date it exactly. The past
forces can differ at the same physical time. These examples
join. They take place in a different interval from the
[promise of agreement](renew.md).

## Four waves

Use [the paper's units](../paper/A-PULSO.md#111-the-problem-at-an-attained-instant).
Write $\alpha=1/64$ and choose a power of two $N\ge128$ so large
that $1\le m\le N^3/4096$. Set

$$
 H=N^{-2},\qquad d=\alpha/(128N^2),\qquad Q=8N^3 .
$$

Take the four horizontal keys $(1,2),(1,-2),(2,1),(2,-1)$.
For a parameter $0\le x\le1$ write down these **lengths per sign
in units of $d$**,

$$
 \begin{aligned}
 v&=1+\frac{77x}{16Q-38}, &
 r&=\frac{77(1-x)}{16v^2+16v+12},\\
 A&=2Q+1/16+vr,& B&=Q+39/16-(1+v)r,\\
 C&=r/2,& D&=r/2 .
 \end{aligned}
$$

The velocity points vertically. Its four cosine amplitudes
are $2d(A,B,C,D)$. These numbers are nonnegative and

$$
 A+B+C+D=3Q+5/2,\qquad
 A^2+B^2+C^2+D^2=(2Q+1/16)^2+(Q+39/16)^2 .
$$

The difference between the sides of the second identity is
$r[(16v^2+16v+12)r-77(1-x)]/8$. We are walking along a circle.

All the waves have squared frequency five. They transport none
of their variation. For any continuously differentiable $x(t)$
the required force is $g=u'+5u$. Hence

$$
 W=W_0=d(6Q+5),\qquad E=2d^2(A^2+B^2+C^2+D^2),
 \qquad \langle u,g\rangle=5E .
$$

All the higher norms follow by multiplication by powers of
$\sqrt5$. Switching off at any instant gives pure heat and
$G=\exp(-W^2/10)$. The action advances at the
same constant rate in every version.

## Which watch sees the top?

A watch reports an integer within one of each length in the
table and adds the positive parts after subtracting one from
each report. The threshold is $48N^3=6Q$. Unlisted rows
contribute zero even if reported as one.

| $x$ | $A$ | $B$ | $C,D$ each | Corrected total over both signs |
|---|---|---|---|---|
| 0 | $2Q+29/16$ | $Q-17/16$ | $7/8$ | $6Q-6$ through $6Q-2$ |
| 1 | $2Q+1/16$ | $Q+39/16$ | 0 | $6Q$ through $6Q+4$ |

Divide $[0,H]$ into $m$ equal cells of length $h=H/m$. Watch
$i$, counting from zero, starts at $(i+1/4)h-H$ at setting $N$.
Thus its first tick is a quarter of the way through cell $i$.
Every watch starts with the required $W\le\alpha N$.

In every cell put one copy of the same pulse,

$$
 x(t)=\left(\max\left(0,1-\left(\frac{8(t-c)}h\right)^2\right)\right)^2 .
$$

Center it at $c=(i+1/4)h$ for a chosen name and at $c=(i+3/4)h$
otherwise. Use $x=0$ before and after the whole wait. A chosen
watch sees the top. A skipped watch sees the bottom. At the
doubled setting the unit is four times smaller and even the
uncorrected true mass $4(6Q+5)$ falls short of $48Q$. No watch
doubles again. A silent watch's next tick falls after $H$.
The reference watch is silent at $H$.

Check the force allowance. Differentiating in $x$ gives
$v'\le1/8$, $v\le9/8$ and
$|r'|\le(7/4)(1+13/88)$, using $16v^2+16v+12\ge44$.
The four absolute derivatives sum to less than ten.
The pulse has $|dx/dt|\le16mN^2$. Thus on the entire film

$$
 W_3(g)\le12(5W+320d mN^2)
 \le(30/N^2+30/4096)\alpha N^3<\alpha N^3/16 .
$$

## A second copy of the same film

In local cell coordinates $0\le z\le1$, send an early pulse to
a late one by the increasing map

$$
 z\longmapsto \min(5z,\ z+1/2,\ 1-(1-z)/5).
$$

This is translation on the moving part. It stretches the first
quiet piece and shortens the last one. On both quiet pieces
$g=5u$. Use the inverse to go the other way. Both fields match
under this same map. All per-cell integrals of continuous
functions of the instantaneous pair $(u,g)$ agree as well,
since the total length of the quiet pieces is unchanged.

Even the final positions of **all the fluid particles** agree.
Each keeps its two horizontal coordinates. Its vertical displacement
is a sum of the four cosines there multiplied by the time integrals
of the four amplitudes. Each integral is the same in every version.

The force magnitude can differ inside a cell at a specified date.
In fact $\|g\|^2-25E=\|u'\|^2$ in normalized spatial $L^2$.
With this additional dated record, integrate the square root to
get distance travelled along the ordered velocity path. This
places the moving parts back on the clock. A total force bill
at the close of the cell loses this ability.

## What can I write down?

If the writer sees who rang and must answer for **any one name
specified later**, with no further access, $m$ bits suffice and
$m$ bits are necessary in the worst case for fixed-width messages.
Two different subsets have some name in dispute. Their messages
must differ. A writer given only the common records above can't
even distinguish two versions differing on that one name.

[Lean checks the four modes](../APulso/WatchWater.lean) and
[their two fixed sums](../APulso/EqualPower.lean).
[The forced arcs and rounding](../APulso/WhoRang.lean)
apply to [the explicitly translated pulses](../APulso/WatchPhases.lean).
The main statements are [`roster`, `stable_double` and `records`](../APulso/WatchCompany.lean).
The [message count](../APulso/OneReading.lean) is `OneReading.bits`.
The calibration of $W_3(g)$, the time change and the particle
argument are hand checks. Run `python3 -B examples/check_watch_phases.py`
for the rational arithmetic and the 32 possible subsets of five names.

[One replay](one-reading.md) lets the writer use the very force
whose timing was missing from the records.
