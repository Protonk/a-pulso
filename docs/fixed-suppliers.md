# Who paid the suppliers?

Suppose the forced run misses its endpoint. The [individual receipts](outsiders.md)
leave room for a supplier to have been paid by another supplier. Put
them all inside one fixed boundary and cancel every internal trade.
How much had to come in from outside?

**Choose the exchange rate first.** Ask for 1,000. We can find a
sample and a fixed list of suppliers so that, by the time a delivery
interval starts, the suppliers have already imported more than

* 1,000 times **all** their exchanges with the sample and the retired
  keys, in either direction, from the cutoff through the **end** of
  the interval, plus
* 99% of the suppliers' energy at that end.

The import is signed. Every payment back to the outside counts
against it. We can ask for any positive multiplier $m$ in place of
1,000. Changing $m$ can change the sample, suppliers and dates.

## One list before either interval

[Choose](../APulso/TradeMiss.lean) a cutoff $b_0\in[s,T)$, a finite
retired list $H$, a positive number $j$ of classes to sample, a
threshold for the two rates and $m>0$. The larger company $S$ clears
the rate threshold at the two observations. Take both signs of the
$j$ sampled classes for $F$, and both signs of the retired keys for
$U$. The rate threshold applies to $S$. All the following comparisons
use $F$.

The [supplier list](../APulso/TradeFixed.lean) $L$ is finite, closed
under reflection and disjoint from $P=F\cup U$. It has more than
**103,890,600** reflection classes. We get two open windows before
$T$. Pick any closed intervals of positive length inside them, $I=[a,b]$
for receipt and $J$ for giving. The same $L$ works for every such choice.

Write $J_{pi}$ for the ordered work from $p$ to $i$. At each date put
$E_p=\sum_{i\in F}J_{pi}$ for $p$ outside $F$ and zero inside.
Throughout the receiving window the signed rate $W=\sum_p E_p$ is
positive. Every member of $L$ supplies $F$ simultaneously. In fact

$$
 E_p>0\quad(p\in L),\qquad
 \sum_{p\notin L}[E_p]_+ < 0.01 W,\qquad
 \sum_{p\in L} E_p > 0.99 W .
$$

The middle test matters. If 101 units come in and 100 go out, a
list delivering one unit covers the net perfectly and misses 100
units of positive supply. Our list would miss less than 0.01.

At the center of the window [discard](../APulso/TradeSelect.lean)
retired keys and inputs below or at their allowances. Each costs
less than half a percent of $W$. There is room to truncate the
positive sum. An inventory on an attained prefix gives a summable
bound on the ordered terms, so [even the infinite positive sum is
continuous](../APulso/TradePositive.lean). The [strict inequalities
persist](../APulso/TradeNear.lean) on a common window. The
[class counts](../APulso/TradeCount.lean) use the same prices as
the individual receipts.

## Which receipts can we add?

For a fixed nonempty $D\subseteq L$ put $e_D(z)=\sum_{p\in D}|u_p(z)|^2$.
Measure two kinds of work from $b_0$ onward.

$$
 R_y(D,P)=\int_{b_0}^y\sum_{q\notin D\cup P}\sum_{p\in D}J_{qp},
 \qquad
 T_z(D,P)=\int_{b_0}^z\sum_{p\in D}\sum_{i\in P}|J_{pi}|.
$$

The first is the [signed import](../APulso/TradeBoundary.lean).
The second takes the absolute value of each edge before either sum.
The exclusion concerns transported endpoints. The transporting key
can still belong to any of the lists.

For every such $D$ the [earlier payment](../APulso/TradePrepay.lean)
satisfies

$$
 \boxed{R_a(D,P)>0.99 e_D(b)+m T_b(D,P).}
$$

For $D=L$ the source is outside $L,F,U$ throughout the history.
For a proper sublist, other suppliers in $L$ can pay it. At a common
date the signed imports of two disjoint sublists add to the import of
their union. Any exchange between them enters once with each sign.

Fix $D$ and $I$. There is [one strictly increasing map](../APulso/PriorCover.lean)
$f:[a,b]\to(b_0,a)$ such that for every $a\le x\le y\le b$,

$$
 R_{f(y)}(D,P)-R_{f(x)}(D,P)
   = m\big(T_y(D,P)-T_x(D,P)\big).
$$

Every subdivision now works. Disjoint delivery interiors use disjoint
earlier interiors. The two unused ends together retain more than
$0.99 e_D(b)+m T_a(D,P)$. This compares amounts of work. Assignments
for overlapping lists or different delivery intervals can reuse history.

Reverse the order of choice. Can we [write down one earlier date](passage.md)
and let the reader circle the suppliers **after** seeing it?

## Why the equation matters

Try a ledger starting with empty $F$ and $L=\{p,q\}$. Before delivery
send one unit along $r\to F\to p\to q$, then half a unit from $q$ to
$p$. Each supplier can now deliver half a unit to $F$. Both had earlier
positive receipts from outside $F$. Nothing came into $L$ from outside
$L\cup F$. The early payment from $F$ is the problem.

The row equation supplies the missing estimate. Let $V$ cover the
opening stock and force, $B$ the [input reserve](../APulso/Thirteen.lean)
and $C$ the local allowance, with $V\le B\le C$. Write
$H_p(z)=\int_{b_0}^z |p|^2 |u_p|^2$ and $w_p$ for signed nonlinear
work into $p$. The [row balance](../APulso/TradeStock.lean) and
[reversal of the ordered edge](../APulso/TradeHeat.lean) give

$$
 e_{\{p\}}(z)-V_p^2+H_p(z)\le\int_{b_0}^z w_p,\qquad
 (m+1)T_z(\{p\},P)\le H_p(z)+B_p^2 .
$$

The second estimate uses the input list at $p$ and Young's inequality.
With $\lambda=1/100$ we need $\lambda^2(m+1)^2 |P|\le k$.
Only the size of the list **opposite** each supplier enters the price.
For $j=100$, $H=\varnothing$ and $m=1000$ the left side is at most
20,040.02. The counting budget of 21,200 suffices.

Sum over $D$. One copy of the gross trade covers even the worst
previous flow from $P$ into $D$. At the observation each supplier
exceeds $A C_p$ in amplitude, with $A=10^6$. The two charges $V_p^2$
and $B_p^2$ together cost at most $2/A^2$ of its energy. Hence
[at a common date](../APulso/TradeGross.lean)

$$
 R_z(D,P)\ge (1-2/A^2)e_D(z)+mT_z(D,P).
$$

Lower the energy coefficient to 0.99. The strict slack and continuity
let us read the receipt earlier than the bill, shrinking the window
once for all sublists.

We can also [put the company inside](../APulso/TradeUnion.lean).
Its signed trades with the suppliers cancel. Their absolute cost
was charged once, at the supplier end, and survives.

$$
 R_z(D\cup F,U)\ge
 (1-2/A^2)(e_D(z)+e_F(z))+(m+1)T_z(D,F)+mT_z(D\cup F,U).
$$

This is another reading of the same history. Adding the two bounds
would spend the suppliers' heat twice.

## After the return debit

Return to the [two normalized entries](outsiders.md#who-comes-back)
$A_p,B_p$ for $I,J$ and let $\omega=\sum_p\min(A_p,B_p)$.
Keep $D=\{p\in L:A_p>B_p\}$. Inside $L$ this division attains
the smaller entry at every key. Outside $L$ the extra cost fits
in the [omitted positive supply](../APulso/TradeGap.lean). Thus

$$
 \omega\le\sum_{p\notin D} A_p+\sum_{p\in D}B_p<\omega+0.01 .
$$

If $\omega<1/2$, [that very sublist](../APulso/TradeRemainder.lean)
has more than **25,450,600** classes and
$\sum_{p\in D}(A_p-B_p)>0.49$. The first entries on $D$ are signed
deliveries because every member supplies throughout $I$. Each still
has a positive balance after its full second entry is deducted.
The earlier payment for $D$ covers its full gross trade.

## How much can they deliver?

For $m\ge1$ [restore the earlier trade with $P$](../APulso/TradeLimit.lean).
It costs at most $T_a(L,P)$, already in the bill. Write $Q_I=\int_I W$.
Taking the positive part of each row's net gain **after** integrating
gives the [whole-lattice score](../APulso/TallyClock.lean). Then

$$
 0.99\big(e_L(b)+mQ_I\big)
   < \operatorname{score}(b_0,a)\le K ,
$$

where one $K$ works for the entire run, independently of $m$. At
1,000 the sample must receive less than $K/990$. A larger multiplier
forces a smaller upper bound on the amount. How much of the work
that selected the company can one fixed list cover before it changes?
We have no uniform duration and no positive lower bound on $\omega$.
All statements about a miss are conditional. The unforced future
after an attained endpoint is a separate question.

Run `lake build`, then check the following in Lean.

```lean
import APulso
open APulso.CutFlow

#check Trade.FixedSupply
#check Trade.FixedSupply.paid
#check Trade.FixedSupply.cover
#check Trade.FixedSupply.deadline
#check Trade.FixedSupply.remainder
#check Trade.FixedSupply.limit
#check Trade.joint
#print axioms missed_fixed_suppliers
```
