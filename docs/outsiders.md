# Can each outsider earn its place twice?

Suppose the [forced run misses its endpoint](thirteen.md). A company
receives and grows together, then gives and shrinks together. We
[found one list of outsiders](relative-rates.md) that could pay on
both intervals by taking a union. Who actually paid twice?

There are two ways an outsider $p$ could qualify.

| First transaction | Second transaction | What we know |
|---|---|---|
| $p$ supplies the company | The company supplies $p$ | Open on a miss |
| Other outsiders supply $p$ | $p$ supplies the company | More than 99% of the company's net import can be matched this way |

The second answer comes with dates. **For each credited supplier,
every interior amount has a receipt date strictly before its delivery
date.** Both dates increase with the amount. The same choices work for
every subdivision.

We can also [hold one list fixed](fixed-suppliers.md), cancel all
trades between its members and exclude retired keys as sources.
On a possibly narrower window the signed import from everyone else
covers the entire delivery interval before it starts. The exchange
rate can be specified before choosing the sample.

## The sample

[Choose a cutoff](../APulso/TradeCompany.lean) $b_0<T$, any finite
retired list $H$, a positive number of classes to sample and any
threshold for the two rates. We get a later company $S$ whose two
readings exceed the threshold. Keep the requested number of distinct
classes and both signs of each. Call that sample $F$. From here on
our company for accounting purposes is $F$. The threshold was for $S$.

Choose **any** two closed intervals of positive length within the
respective common open windows. Write $I$ for the receiving interval
and $J$ for the giving interval. Normalize each by its own positive
net trade. There is a finite list of suppliers outside $F$, avoiding
$H$ and its reflections, with the following properties.

* More than **103,890,600** distinct reflection classes earn positive
  amounts. Those amounts together exceed 99% of the net import on $I$.
* Each supplier matches its own signed delivery to receipts from
  outside $F$ since $b_0$, in the order above.

Now give priority to the first test in the table. If the total match
across $I,J$ is below $1/2$, **deduct the entire match at each key**.
Even then a finite list of more than **25,450,600** classes can match
over 49% of the net import to outside receipts. These two lists can
overlap. We cannot add their payments or their populations.

The dates can differ between suppliers. We can repeat the search
after the last window, adding all the names to $H$. The new company
and its chosen suppliers avoid the retired classes. In this individual
test an earlier source can be retired. The transporting key can belong
to $F$ in either test.

## Who comes back?

Let $J_{pi}$ denote the [ordered work](../APulso/CompanyRelay.lean)
from transported key $p$ to output $i$. For $p$ outside $F$ write
$E_p=\sum_{i\in F}J_{pi}$, and put $E_p=0$ inside. Set

$$
 Q_I=\int_I\sum_p E_p,\qquad Q_J=-\int_J\sum_p E_p,\qquad
 A_p=\frac{\int_I[E_p]_+}{Q_I},\qquad
 B_p=\frac{\int_J[-E_p]_+}{Q_J}.
$$

An outsider can change direction within either interval. We take
the positive part at each date after summing across the company.
The denominators retain the signs of opposing contributions, so the
positive entries need not add to one. The [signed entries](../APulso/TradeSum.lean)
$N_p=\int_I E_p/Q_I$ do add to one.

[Give each key](../APulso/TradeMatch.lean) $D_p=\min(A_p,B_p)$.
Then

$$
 \omega=\sum_p D_p
 =\min_L\left(\sum_{p\notin L} A_p+\sum_{p\in L} B_p\right).
$$

Assign $p$ to the earlier list $L$ exactly when $A_p>B_p$. This
minimizes the amount on the wrong side of any fixed division.
One can keep the split into loss and relay, matching like parts first.
Only one direction of cross matching can be positive at a key.
The loss on $J$ is measured in the reversed table.

A small $\omega$ puts a price on separation. For any $r>\omega$
there is a [finite reflection-closed list](../APulso/TradeDivide.lean)
$L$ outside $F$ with error below $r$. Let $R$ be the remaining
outsiders. Write $U(h)=\int_I h/Q_I+\int_J h/Q_J$, using the
original directions on both. The [signed identities](../APulso/CompanyPass.lean)
give

$$
 1-r < U(L\to F) = U(F\to R)
      = U(\text{net loss of }L)+U(R\to L).
$$

The middle equality uses $U(\text{net loss of }F)=0$.
The last two terms need not be positive. This is a balance across
two intervals. It leaves the order of the transfers undecided.
[The same finite list](../APulso/TradeOrder.lean) also has the
earlier receipts below, even if we debit all of $B_p$ on $L$.
Avoiding extra names in $L$ costs their unmatched earlier payments.

## Who supplied the supplier?

Write $w_p$ for all signed nonlinear work into $p$. Use

$$
 R_p=[w_p+E_p]_+,\qquad p\notin F.
$$

Adding back the signed delivery removes every company endpoint
from the sources. At any date keep just the rows of a finite
supplier list with $w_p+E_p>0$. [Their receipts sum](../APulso/TradeSources.lean)
to the signed work into that set from outside both it and $F$.
Internal trades cancel. The selected set can change with the date.

Let $I=[a,b]$. Use units of $Q_I$ for both of the following readings.

$$
 X_p(t)=\frac1{Q_I}\int_a^t E_p,\qquad
 Y_p(t)=\frac1{Q_I}\int_{b_0}^t R_p .
$$

For **every** $t\in I$ we have a [prefix estimate](../APulso/TradeFunding.lean)

$$
 X_p(t)\le P Y_p(t)+h_p,\qquad
 P=\frac{1+A^{-2}}{1-\varepsilon}>1,\qquad
 \sum_{p\in W}h_p\le\lambda/2
$$

for any finite $W$. Here $A$ is the amplitude multiple, $\lambda$
the tolerance and $\varepsilon$ the earlier receipt error.

1. Suppose $p$ clears its allowance at $v\in[a,t]$. Its
   [earlier receipt](../APulso/TradePrior.lean) through $v$ covers
   $(1-\varepsilon)e_p(v)$ even after excluding $F$. The charge for
   a list of inputs suffices when $\lambda^2 |F|\le k$.
2. Heat and the inventory of the force bound its net nonlinear loss
   from $v$ to $t$ by $(1+A^{-2})e_p(v)$. Add only **new** outside
   receipts on $[v,t]$. This pays the delivery from $v$ to $t$ at
   price $P$. The two receipt intervals have disjoint interiors.
3. Where the row stays below the allowance, replace its amplitude
   by the allowance in the absolute work estimate. Integrate that
   bound over all of $I$ and divide by $Q_I$ to get $h_p$. This
   uses only the [transported input's half](../APulso/TradeCharge.lean)
   of the history charge. A [stopping argument](../APulso/TradeSuffix.lean)
   puts the two bounds together even if there is no first date
   strictly above the allowance.

## Put dates on the amounts

Set $D_p=0$ for the 99% calculation or use the full two-interval
credit above. The [amount available](../APulso/TradeBacking.lean) is

$$
 m_p=\left[\frac{N_p-D_p-h_p}{P}\right]_+,\qquad
 P\sum_p m_p\ge 1-\sum_p D_p-\lambda/2.
$$

At every key $D_p+m_p\le A_p$. Wherever $m_p>0$ we have the stronger
$D_p+m_p\le N_p$. This debits amounts. If someone already assigned
particular dates to $D_p$, those reservations require a separate check.

For $0<x<m_p$ take $g(x)$ to be the last visit of $X_p$ to
$N_p-m_p+x$. By the prefix estimate,

$$
 P\big(Y_p(g(x))-x\big)\ge D_p+(P-1)(m_p-x)>0.
$$

The last visit $f(x)$ of $Y_p$ to $x$ therefore precedes $g(x)$.
[Both maps increase strictly](../APulso/TradeDates.lean). For any
$0<x<y<m_p$,

$$
 \int_{f(x)}^{f(y)}R_p=\int_{g(x)}^{g(y)}E_p=(y-x)Q_I.
$$

For a fixed supplier, disjoint pieces use disjoint receipt interiors
and disjoint delivery interiors. The receipt for an entire piece
can still finish after delivery of that piece has begun. Nor can
we include the last level in the general argument. For example,
take $I=[1,2]$, $b_0=0$, $R(t)=2[t-1]_+$ and $E=2R$. With $P=2$
and no charges, both last visits at the final level occur at 2.
This gives no uniform delay. A unit can travel through more than
one supplier. The assignment compares work without identifying
parcels of energy.

## Why so many?

Take $A=10^6$, $\lambda=1/100$, $\varepsilon=1/200$ and $k\ge21{,}200$.
With zero debit, the guaranteed fraction is at least
$0.995^2/(1+10^{-12})$. Increase $k$ before choosing the windows
so that $k\ge2j$ for a sample of $j$ classes and
$k\ge2{,}000{,}000|H|$. This makes the [cost of retired suppliers](../APulso/TradeBudget.lean)
at most $10^{-5}$. There is still room above 99% to take a finite
list. With $\omega<1/2$ the corresponding lower bound after retirement
is $0.495\cdot0.995/(1+10^{-12})-10^{-5}>0.49$.

A nonempty list of $h$ classes pays less than
$\lambda\sqrt{2h/k}$. At the smallest $k$ the thresholds 0.99 and
0.49 give the two [counts](../APulso/TradeCount.lean) above.
They come from adjustable prices. They supply no minimum duration
or absolute energy per supplier.

## What could still go wrong?

[One forced shear](outsider-example.md) attains its endpoint with
$\omega=0$. Its observed row is unforced. A larger hand construction
passes the local company tests. The old inventory rules out the
construction. Can the inventory and the earlier orders force some
of the suppliers to come back to the same company?

Run `lake build`, then check the following in Lean.

```lean
import APulso
open APulso.CutFlow

#check Trade.Suppliers
#check Trade.least_error
#check Trade.funded_division
#check Trade.supply_prefix
#check Trade.funded_dates
#check Trade.no_reuse
#check Trade.sample
#print axioms missed_suppliers
#print axioms APulso.Interference.TradeShear.zero_overlap
```
