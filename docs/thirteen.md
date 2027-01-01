# Who could account for the work?

Suppose a [forced run](../APulso/TerminalRows.lean) on $[s,T)$
[misses its endpoint](../APulso/TerminalJoin.lean). Stop the film
anywhere before $T$. Ask for a hundred rows that receive and grow
together, then give and shrink together, later than the old film.

We can name **5,300 Fourier classes** in the history of those hundred
rows. Then we can show that those very names, acting as inputs,
account for **less than one percent** of the matched rate at each
common row at each observation. Add absolute values. No cancellation
is needed. We can prescribe the headcount and the percentage.

Here is how the names enter. A term at output $i$ has two inputs,
the transported key $p$ and the transporting key $i-p$. Call one
such ordered term at a particular date an order. In
[the previous count](transporters.md#seven-transfers) we followed
the output back two steps and both inputs back one. Now we can take
**both steps on all three branches**.

| For one sampled row at one observation | Orders | New input classes |
|---|---:|---:|
| Exhibit a term of the observed sign | 1 | 2 |
| See each of its three participants receive earlier | 3 | 6 |
| Do the same for each of those three orders | 9 | 18 |
| Total | 13 | 26 |

Do this at both observations for every sampled row. The 2,600 orders
use 5,200 different input classes, identifying $p$ with $-p$. They
avoid the hundred sampled classes and any finite list already retired.
An earlier output is deliberately a participant in the next order.
Dates strictly increase along each path towards the observation.
Different branches can use different dates. Every date lies strictly
between the end of the old film and $T$.

The observed term has positive work for a receipt and negative work
for a gift. The twelve earlier orders have positive work at their
outputs, at dates when those rows really are growing and have received
net work since every date in the old film. Follow the transporter back
to its own receipt. The transporter in *that* order has an earlier
receipt too. All three keys of every chosen order can be required
to exceed any given multiple of their individual old
amplitudes, including [the forcing allowance](transporters.md#how-much-history-to-cross-out).

## Cross out the names after finding them

Fix the attained reference date $r<T$. Write $n_i,m_i$ for
[the two matched rates](two-tallies.md) and $w_{pi}$ for the signed
work of order $p$ at $i$. Use $H$ for the retired keys, $F$ for the
sample of $j$ classes and $D$ for the inputs actually used in its
orders. For each common output $i$, collect the $p$ such that either
$p$ or $i-p$, in either sign, belongs to $H\cup F\cup D$. Call the
result $W_i$. It costs at most $4(|H|+53j)$ slots. Here $|H|$
counts the keys on the list, before identifying reflections.

Choose the erasure budget $k$ at least that large. At the common
receiving and giving dates $x,y$, [the same list](../APulso/ThirteenInputs.lean)
satisfies
$$
 \sum_{p\in W_i}|w_{pi}(x)| < \lambda n_i(x),\qquad
 \sum_{p\in W_i}|w_{pi}(y)| < \lambda m_i(y).
$$
This holds for **every** member of the common group, including those
outside the sample. For a hundred rows, an empty retired list and
$\lambda=1/100$, the budget is 21,200 per output. We count all
uses of those names as inputs, even in orders we never selected.

The reason is the [list estimate](../APulso/HistoryTransfer.lean).
The absolute work of *any* $k$ terms already fits inside the error
charged against each rate. We can choose the list after seeing the
orders. Thus even though the selected orders witness the signs, most
of the work in the required direction must be available elsewhere.
At an earlier positive signed receipt the denominator can instead
be the work at that row and date. See [how fast a row must grow
and which receipts can be added](relative-rates.md).

## What stays fixed

[`missed_thirteen`](../APulso/Thirteen.lean) uses the same
[company tests](transporters.md#what-the-common-rows-carry). The
five positive constants $\eta,\mu,\delta,\kappa,\chi$ precede the
old film, multiple, tolerances, erasures, waiting time, exclusions,
headcount and desired raw rates. On a fresh list $G$ we get a split
$a<t<b<T$, with $b-t\le T-b$, a clock $L'\ge1$ and a common group
$S\subseteq G$ of more than $j$ classes. The sample $F$ takes one
representative of each of $j$ distinct classes in $S$. At $x\in(a,t)$ and
$y\in(t,b)$ put
$$
 R=\sqrt{t-a}\sum_{i\in S} n_i(x),\qquad
 J=\sqrt{b-t}\sum_{i\in S} m_i(y).
$$
Then $R,\sqrt{L'}J,R^4J$ all exceed $\delta$. Both unscaled sums
can exceed any requested rate. Both scaled readings on $G$ exceed
$\mu$, and each common reading is at least $\chi/(L')^3$ of its
whole-list reading. The net-work score on $[t,b]$ is at least
$\kappa L'\sqrt{b-t}$. At least $\eta$ of joint credit survives
the tests. The group contributing to the credit may vary over
date pairs. All of these statements hold without an upper bound on
the clock.

The [protected common intervals](../APulso/HistoryTogether.lean)
still give positive net receipt between observations and actual
growth from the first to the second, even as the rows are giving
at the second. All erasures are tests of one recorded motion.
There is no assertion that the modified equation has this solution.

[`missed_thirteen_retirements`](../APulso/ThirteenSequence.lean)
repeats the experiment with all prior dates in the next inventory.
Retire $G$ and $D$. The new total is at least $m+53j$ classes
if $m$ classes were previously retired. Unsampled members of $G$ may occur
in $D$. Asking for $j=m+1$ makes the next total at least $54m+53$.
The cutoffs can tend to $T$, the rates and growth factors to infinity,
and the tolerances to zero, in this one sequence.

## Why the extra six orders were difficult

A row can be a minor input at a great many outputs. Throwing out
expensive *outputs* one at a time cannot control all these appearances.
Instead, price the new allowance on **every output above a lower
cutoff**, before choosing an octave. Only ask the allowance to work
over the dates where we will use it.

Write $x_i=|u_i|$, $e_i=x_i^2$, $E=\sum e_i$ and
$Y=\sum |i|^2 e_i$. Start with the old inventory $V$ through $b_0$
and the [fixed reserve](../APulso/HistoryOrders.lean) $B\ge V$.
Both include a provision for the force. The reserve also covers the
erasure list. Clearing $A B_i$ at a date after $b_0$ buys an earlier
receipt at $i$ with inputs clearing $A V$. The factor $A\ge1$ and the
fractions $\lambda,\varepsilon\in(0,1)$ are arbitrary.

On a later window $(c,b_*]$ choose [one more allowance](../APulso/HistoryWindow.lean)
$C\ge B$ with
$$
 \varepsilon C_i^2\le 4B_i^2+3e_i(c)
       +\frac6{\lambda^2}\int_c^{b_*}(B*x)_i^2 .
$$
Use equality first, then cap by $B$ plus an inventory through $b_*$.
The cap gives a finite squared slope. If it binds, that key cannot
clear $A C_i$ on this window. Otherwise the row balance
[on the window](../APulso/HistoryEarlier.lean) buys an earlier
receipt using $B$. Its three participants therefore each have a
receipt using $V$. The integral test for an earlier receipt exceeds
$(1-\varepsilon)$ times the requesting row's energy at its request
date. This is a bound for a row. The work of any single order in the
receipt can be small.

## The price of using a name many times

For an even allowance $C$ and a lower cutoff $X>0$, put
$$
 \mathcal W_X(C)=\sum_i \frac{(|i|C_i)^2}{\max(X,|i|)}.
$$
Write $D_i^*(C)$ for the [full omission bound](transporters.md#how-much-history-to-cross-out).
At every date [the weighted estimate](../APulso/HistoryWeighted.lean)
gives
$$
 \sum_{|i|\ge X} D_i^*(C)
 \le \left(10\sqrt{312}\,A\sqrt{\mathcal W_X(C)}
             +\frac{2\sqrt{kE}}{X}\right)Y .
$$
The denominator is important. In the input sum compare the size of
the charged input with the size of the output. If the input is
longer, interchange them in the convolution, reflecting the other
input. The same squared weight then pays for both cases. Far above
$X$ we pay just one power of frequency on $C_i^2$.

For any $\zeta>0$, once $X$ is large enough for the **fixed** $B$,
[compactness](../APulso/HistoryCompact.lean) gives
$\mathcal W_X(B*x)\le\zeta Y$ uniformly in the state. Split $B$
into a finite symmetric part and a remainder small in $h^1$. The
first contribution carries a factor $1/X$ and the second is bounded
by a constant times the squared slope of the remainder times $Y$.
[Consequently](../APulso/HistoryWindowBill.lean)
$$
 \varepsilon \mathcal W_X(C)
 \le \frac{4\|B\|_{h^1}^2+3Y(c)}{X}
       +\frac{6\zeta}{\lambda^2}\int_c^{b_*}Y .
$$
We still have to make this small on the very window where we need
a large loss. In particular we cannot fix $C$ first and then send
$X$ to infinity.

## How the motion chooses four durations

Let $S(I)$ be [the score](two-tallies.md) on an attained interval,
the sum of positive parts of the net outward work at each row.
For $0<d\le e^{-2}$ use
$$
 A_0(d)=\max\left(\sqrt d,\ \sup_{I\subset[r,T)}
    \frac{S(I)}{M}\min(1,\sqrt{d/|I|})\right)
$$
over nondegenerate closed intervals. Normalize $M\ge1$ so that
$S(I)/M\le e^{-1}$. The [clock](../APulso/TallyEnvelope.lean)
$A_0(d)/\sqrt d$ increases weakly as $d$ decreases.
Below duration $d$ we only know the flat bound $M A_0(d)$.

In the unbounded case we can take $P$ arbitrarily large and
$h\le P^{-2}$, with $Q=A_0(h)$, $U=A_0(P^{-2})$,
$v=A_0(P^{-1})$ and $D_0=P^{-2}/\sqrt v$, so that
$$
 hP(PU)^{3/2}=Q,\qquad \sqrt v\,A_0(D_0)\le Q.
$$
Some interval of length at most $e h$ scores at least $M Q/2$.
The equality controls the loss below a small multiple of $P$.
The inequality pays for using the new allowance on the longer
interval of order $D_0$.

Here is [the step that forces both comparisons](../APulso/TallyContact.lean).
Write $h=e^{-n}$, $P=e^p$, $f(n)=-\log A_0(e^{-n})$ and
$\ell(n)=n/2-f(n)$. Both $f$ and $\ell$ are nondecreasing, so
both are continuous. Also $1\le f(n)\le n/2$ for $n\ge2$.
For large $n$ choose $p\in[n/5,n/2]$ by the intermediate value theorem
so that
$$
 n-f(n)=5p/2-3f(2p)/2 .
$$
Put $d=2p-f(p)/2$. If the second comparison fails,
$f(n)>f(d)+f(p)/2$. Given any positive lower bound $q$ for $f(x)/x$
at $p,d,2p$, substitution gives
$$
 f(n)-qn > (1-q)(f(d)+f(p)/2)+3qf(2p)/2-5qp/2
 \ge q^3p/2 .
$$
Thus $f(n)/n>q+q^3/10$.

Use the first visit to each level of $\ell$. It minimizes $f(n)/n$
at that level. If every sufficiently late first visit failed, the
ratio would have a positive lower bound. Indeed, a new running
minimum below the minimum on a sufficiently long initial compact
interval would also occur at a first visit, contradicting the strict
gain. Now any eventual positive lower bound $q$ improves eventually
to $q+q^3/10$, since $p,d,2p$ all tend to infinity and the first
visits do too. Iteration contradicts the upper bound $1/2$.

At a successful first visit the normalized score is strictly larger
than at $n-1$. Intervals longer than $e h$ cannot witness the
increase. Approach the supremum closely enough to beat the previous
level and half the new one. This explains why a short witness exists
even if the increase is tiny.

If the quotient stays bounded,
[the miss itself](../APulso/TallyStop.lean) supplies short intervals
scoring $\gtrsim\sqrt h$. Use $Q=\sqrt h$, $P=h^{-1/2}$, $U=P^{-1}$
and $v=P^{-1/2}$ with a fixed enlargement of the clock bounds.
In either case set $L=Q/\sqrt h$. We have
$$
 1\le PU\le L,\quad 1\le v\sqrt P,\quad h\le P^{-2}\le D_0\le P^{-1},
 \quad Q\le1,\quad 1\le LhP^2.
$$
For the last inequality the balance gives $L=\sqrt h P(PU)^{3/2}$,
so $1\le\sqrt h P\sqrt{PU}$.

## Paying for the window

[Energy and dissipation](../APulso/TallyFloorEnergy.lean) are needed
only down to the relevant duration. For $L_d\ge1$, a clock bound
$S(I)\lesssim L_d\max(\sqrt d,\sqrt{|I|})$ gives
$N E_{\ge N}\lesssim L_d$ for $N\ge1$ with $dN^2\le1$ and
$\int_I Y\lesssim L_d\sqrt{|I|}$ for $|I|\ge d$.
[The spectral estimates](../APulso/TallyFloorSpectrum.lean) give
absolute work $\lesssim L_d^{3/2}N$ through frequency $2N$.
A fixed enlargement of the frequency range only changes the constant.

[Open the loss interval](../APulso/ThirteenParent.lean) at a low
slope in the interval of length $h$ ending $h$ before the witness.
Opening there and ending at one of the witness endpoints keeps at
least half its score by the triangle inequality. Call the result
$[t_*,b_*]$. Its length lies between $h$ and $6h$ and
$Y(t_*)\lesssim Q/h$. It can be arbitrarily late. On every closed
prefix scores are bounded by a constant times duration, whereas
$Q/h\ge P$.

* Below $X=\theta P$ the absolute work costs
  $\lesssim h(PU)^{3/2}\theta P=\theta Q$. Take $\theta$ small.
  At the upper end, the energy at $t_*$ above $K/\sqrt{b_*-t_*}$
  costs $\lesssim Q/K^2$. Take $K$ large.
* [Find a date](../APulso/ThirteenDates.lean) $a_*$ before $t_*$
  at distance comparable to $J_0^2D_0$ with
  $Y(a_*)\lesssim QP^2/J_0$, by averaging with the $D_0$ clock.
  Take $J_0$ large. Energy above $X$ there is now cheap compared
  with $Q$. Also $\int_{a_*}^{b_*}Y\lesssim Q/\sqrt v$, where
  the constant can now depend on $J_0$.
* Choose $c$ still earlier at distance comparable to $H_0^2/P$
  from $a_*$. Average with the $1/P$ clock to obtain
  $Y(c)\lesssim Pv/H_0$ and $\int_c^{b_*} Y\lesssim H_0v$.
  Hence $\mathcal W_X(C)/v$ is bounded by a fixed multiple of
  $1/(Pv)+1/H_0+\zeta H_0$. Take $H_0$ large, then $\zeta$ small,
  then $P$ large. In particular $Pv\ge\sqrt P$.
  Integrating the weighted estimate over $[a_*,b_*]$
  [costs as little of $Q$ as requested](../APulso/ThirteenHistory.lean).
  The larger window pays for $C$. Only the shorter one pays for
  using it.

[Select a finite list](../APulso/ThirteenSelect.lean) with total
positive loss $\gtrsim Q$. Write $q_i$ for each retained loss.
The energy at $r$ plus the absolute forcing error has tail
$O(X^{-2})=o(Q)$ since $P^2Q\ge1/\sqrt h$. Delete rows where
these costs, the energy at $a_*$ or the integrated omission are too
large compared with $q_i$. Each survivor has a heat margin
$\sigma=e^{-2K^2}/4$ and pays
$\int_{a_*}^{b_*} D_i^*(C)\le\lambda\sigma q_i/8000$.

## Leave time before the missing date

There might be very little time between $b_*$ and $T$. We can
move both ends of the loss interval. Write $q_i(y,z)$ for the
positive part of the net outward work on $[y,z]$. Track
[what remains](../APulso/ThirteenDrop.lean) after holding back half
the original loss and charging for the omissions still ahead,
$$
 f_i(y)=\left[q_i(y,b_*)-\frac{q_i}{2}
      -\frac{1000}{\lambda\sigma}\int_y^{b_*}D_i^*(C)\right]_+,
 \qquad f(y)=\sum_i f_i(y).
$$
Then $f(t_*)\gtrsim Q$. A strict drop $f_i(y)>f_i(z)$ implies that
the opening energy at $y$ was at least $q_i/4$. The drop plus the
scaled omission on $[y,z]$ is at most $q_i(y,z)$. This pays for
both tests at the new split.

Take a small fixed $\nu>0$. Choose $y$ close to the supremum of
dates in $[t_*,b_*)$ with
$$
 f(y)\ge 4\nu Q+\nu L\sqrt{b_*-y}.
$$
The work bound at the upper cutoff gives
$f(y)\lesssim L^{3/2}(b_*-y)/\sqrt h$. Thus all these dates stay
at least a constant times $h/\sqrt L$ from $b_*$. Choose $y$ so
that $z=(y+b_*)/2$ is beyond the supremum. Subtracting the failed
test at $z$ gives [one interval](../APulso/ThirteenSplit.lean)
of length $d=z-y$ with
$$
 d\le T-z,\qquad \sqrt L\,d\gtrsim h,\qquad
 f(y)-f(z)\gtrsim L\sqrt d .
$$
The fixed costs at $r$ and from forcing are charged again for
the shorter interval. They fit because
[$(P^2 L\sqrt d)^2\gtrsim P$](../APulso/ThirteenChild.lean).
Indeed $PLh=P Q\sqrt h\le1$, $LhP^2\ge1$ and $Ld\gtrsim h$.

The surviving total loss $w$ on this interval is therefore
$\gtrsim L\sqrt d$. Set $L'=\max(L,w/\sqrt d)$ and
[choose the octave](../APulso/ThirteenBand.lean) using $L'$.
For its lower frequency $N$, loss $Z$ and $\xi=N\sqrt d$ we have
$\xi\le K$ and $(L')^{3/2}\xi^2\gtrsim1$ since $2N\ge\theta P$.
The octave choice gives $(Z/(L'\sqrt d))^{16}\gtrsim\xi$.
Taking the ninth power of the frequency bound gives
$$
 1\lesssim (L')^{16}\xi^{18}\lesssim (NZ)^{16}\xi
 \le K(NZ)^{16}.
$$
This keeps the positive floor on $NZ$ used for the common fractions.

Finally the [earlier interval](../APulso/TallyWindowEarlier.lean)
can be chosen of length at least $h$, retaining half the octave
loss. Cauchy on the opening energies and the loss moment, together
with the tail bound at $N$, gives this much time for the search.
We need the dissipation estimate on this earlier interval alone.
The later interval can be shorter than $h$. Put $t=y$ and $b=z$
for the final split. The [existing company proof](../APulso/CompanyFinal.lean)
now applies to the [local estimates](../APulso/TallyEstimates.lean)
with the new allowance.

## Check the result

From the repository root run `lake build APulso.ThirteenSequence`.
The following checks expose the choices and their order.

```lean
import APulso.ThirteenSequence
open APulso.CutFlow

#check missed_work_scales
#check history_window_price
#check thirteen_child
#check missed_thirteen
#check CompanyReading.named_inputs
#check ThirteenSample.new_classes
#check missed_thirteen_retirements
#print axioms missed_thirteen
#print axioms missed_thirteen_retirements
```

## One more generation?

Forty orders per observation would require the next 27 receipts.
The compactness estimate above uses one fixed $B$ before the window
is chosen. The next application would have to handle $C$, which
changes with the window. We have small $\mathcal W_X(C)$ at a
particular cutoff. Can we control the convolution of that moving
allowance with the motion at the dates when its inputs are needed?
