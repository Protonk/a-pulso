# Can we spend it twice?

A row appears in two histories. Both end in a doubling. How much
work have we seen?

Try the scalar record $e(t)=t$. For deadlines 4 and 6 the last
doublings use $[2,4]$ and $[3,6]$. The two increases add to five.
Their union carries four. We can see the extra unit on $[3,4]$.
[Finding two histories](who-supplies-both.md#how-often-must-an-input-be-used)
alone would have told us very little.

Suppose a [forced run misses its endpoint](thirteen.md). Use the
same company of rows that receive and grow on one open interval,
then give and shrink on another. Choose a nonempty part $F$ of the
company. **The entire net export on any closed stretch of the giving
interval can be paid for once, strictly earlier, by those same rows.**
We can divide up the work among one family of groups in the past
and another in the future. We can measure how fast an individual
row had to grow. These comparisons use the recorded motion, with
no upper bound on the clock.

## One payment for every subdivision

Choose a date $x$ on the receiving interval and $[c,z]$ of positive
length inside the giving interval. Write $e_i=\|u_i\|^2$ and use
the [doubled work units of §1.41.1](../paper/A-PULSO.md#1411-add-the-helper).
Let $w_i$ be signed nonlinear work, $g_i$ the prescribed force and
$Y_i$ the cost of omissions described below. In work per unit time put

$$
 R_i=e_i'-|2\langle u_i,g_i\rangle|-Y_i,\qquad
 D_i=-w_i+Y_i.
$$

Sum over $F$ to get $R,D$. Every $D_i$ is positive on $[c,z]$.
The row equation, including the heat loss, gives $R_i\le -D_i$
everywhere. The separation of the two [energy ranges](../APulso/HistoryTogether.lean)
leaves the following [margin](../APulso/CompanyCover.lean) after
charging for both the force and the omissions.

$$
 \int_x^c R - \int_c^z D
 \ \ge\ \int_x^z R
 \ >\ \frac{99}{200}\sum_{i\in F} e_i(z).
$$

Let $M$ be half the left side. For **every** $a\in[c,z]$ choose
$f(a)$ at the last visit in $(x,c)$ to

$$
 \int_x^{f(a)} R=M+\int_c^a D.
$$

[Last visits](../APulso/PriorCover.lean) put the dates in strictly
increasing order even if $R$ changes sign. The map can jump. For
$c\le a<b\le z$ we have

$$
 \int_{f(a)}^{f(b)} R=\int_a^b D>0.
$$

Disjoint later pieces have disjoint earlier interiors. Two overlapping
pieces have exactly the payment for their overlap in common. Both
unused ends of $[x,c]$ retain $M$ apiece. The earlier payment can
occur after the common receiving interval has ended.

The amount on the right covers the original net export on $[a,b]$.
It also covers the net export left after omissions. The actual
energy increase of $F$ on $[f(a),f(b)]$ and its remaining net
imports there each cover that amount. We fix $F,x,c,z$ and the
cost rule before choosing the map. All subdivisions and permitted
omissions can come afterwards.

## Two different divisions of the work

Let group $G_j\subseteq F$ report a fraction $\alpha_j(q)\in[0,1]$
of its trade at date $q$. Use finitely many groups with measurable
weights. A weight can turn a report off for part of an interval.
The [test](../APulso/CompanyClaims.lean) is local to a row and a date.

$$
 U_i(q)=\sum_{j:\ i\in G_j}\alpha_j(q),\qquad
 \sum_j\alpha_j(q)\sum_{i\in G_j}h_i(q)
 =\sum_{i\in F}U_i(q)h_i(q).
$$

| When | What each group reports | Required use of each row |
|---|---|---|
| Earlier, from $f(a)$ to $f(b)$ | Signed net import after omissions | $U_i=1$ |
| Later, from $a$ to $b$ | Positive part of net export after omissions | $U_i\le 1$ |

The total of the earlier reports is at least the payment. The
total of the later claims is at most the payment. Apply the identity
first to $R_i$, then to $D_i$. The difference in the tests matters.
Earlier, dropping a row with a negative entry can raise the sum.
Later, every row has positive demand. Two copies at half weight
use a row once. Two full copies exceed its allowance, even if the
two reports happen to have very small values.

Each group draws its own boundary. [Cancel internal transfers](../APulso/CompanyExterior.lean)
in the full table first, then charge for the crossing terms omitted
at each output. Different groups can omit different terms. The
comparison follows the sums across these boundaries. It gives no
assignment of a particular earlier transfer to a particular later one.
Separately chosen maps for overlapping companies cannot simply be added.

## How many names can we remove?

Keep an order $p\to i$ only when $i,p,i-p$ all exceed the chosen
multiple of their respective [allowances](thirteen.md) at that
date. At each output we may also drop a list of transported keys.
Membership can vary measurably with time. All these removals are
made on the record.

Write $X_k$ for `historyCost` at the original budget $k$ and let
$\lambda$ be the tolerance. The proof paid for $X_k/\lambda$ in the
margin above. Only one term of $X_k$ depends on $k$, through $\sqrt k$.
Thus we can [take $Y=X_m$](../APulso/CompanyBudget.lean) for any
integer $m$ with $\lambda^2m\le k$. This permits $m$ extra deletions
per output and keeps the strict direction of trade at both observations.

At the [hundred-row settings](thirteen.md#cross-out-the-names-after-finding-them),
$k=21{,}200$ and $\lambda=1/100$. The enlarged list can have
**212 million orders per output**. Each reflection class can occupy
at most four places through either input. We can therefore cross out
all uses of any **53 million classes** as inputs on crossing orders.
The enlarged allowance concerns the company comparison. The original
$k$ still governs the earlier branches below.

## Net loss or relay

At receipt orient the ordered table as written. At gift reverse the
whole table, including the work of the outside rows. Denote the sign
by $d=1,-1$ respectively. Put $Q=d\sum_{i\in F}w_i$ and let $N$
be the corresponding sum of [matched rates](two-tallies.md) on $F$.
On the protected intervals $Q\ge N>0$. A [list of at most $m>0$
terms](../APulso/CompanyShare.lean) at each output carries less
than $\lambda\sqrt{m/k}\,N$ in total absolute work. To account for
half of $Q$ at the hundred-row settings takes more than 13,250,000
classes through either input, or more than 26,500,000 through the
transported key alone.

Close the company under reflection for a count of outside classes.
For each outside key $p$, with $J_{pi}$ the work from $p$ to $i$,
put

$$
 a_p=\left[d\sum_{i\in F}J_{pi}\right]_+,\quad
 b_p=[-d w_p]_+,\quad
 a_p=\min(a_p,b_p)+(a_p-b_p)_+ .
$$

The first part fits the outsider's own net loss in this orientation.
The [second part](../APulso/CompanyRelay.lean) requires at least that
much simultaneous net receipt from other outsiders. For one sign in
[the two shear launches](../paper/A-PULSO.md#1161-change-the-row-before-the-helper),
the same final transfer of 256 splits as $128+128$ and $0+256$ in
these units. This attribution uses the ordered table.

Set aside up to 26,500,000 transported classes. On any closed stretch
of positive length inside each protected interval, [one finite list](../APulso/CompanyShareInterval.lean)
of remaining outsiders suffices on both sides. On each stretch one
of the two parts alone exceeds a quarter of the integrated $Q$.
The winning part can change. The list can be the union of two
disjoint lists. Whether the same outsiders must carry appreciable
shares at both observations remains open. We can now [match a
supplier's delivery to its own earlier receipts](outsiders.md) and
deduct any credit already earned across the two intervals.

## Time to double

In *The Jeep Once More or Jeeper by the Dozen* (1970, pp. 495–496),
David Gale prices a stretch by counting crossings. His construction
also leaves the loads needed to start again. What does one row
need at a fresh starting date?

Fix its deadline $z$, its allowance and its deletion rule. Write
$e,w$ for its energy and work and $q$ for `inputCost`, the charge
for the two inputs and the extra list. While the output is above
its allowance use the [signed rate](../APulso/HistoryEarlier.lean)

$$
 P=\min(e',w-q/\lambda),\quad c=e'-P\ge0,\quad
 H_z(t)=e(t)+\int_t^z c .
$$

$H_z$ includes a charge still to be met. Its derivative is $P$.
Keeping the sign counts every decline. Whenever $P>0$, we have
$q<\lambda w$. The list estimate here uses the work $w$ at this
earlier output and date as its denominator. With error $\varepsilon$
chosen before the search, the opening value is below
$\varepsilon e(z)$. Take the [last visits](../APulso/HistoryRelative.lean)
$t_a$ to $H_z=a e(z)$ for $\varepsilon\le a\le1$. For any $a<b$
in this range,

$$
 \int_{t_a}^{t_b}P=(b-a)e(z),\qquad
 \int_{t_a}^{t_b}\frac P{H_z}=\log(b/a),\qquad
 e(t_b)\ge (b/a)e(t_a).
$$

The outstanding charge can only decrease as time advances. At one interior
date **both** $e'/e$ and the remaining nonlinear work divided by $e$
are at least $\log(b/a)/(t_b-t_a)$, for every allowed list at once.

Choose $\varepsilon=2^{-n}$ for any positive integer $n$. This gives
$n$ consecutive doublings with separate work amounts. In each set of
[thirteen orders](../APulso/HistoryLevels.lean), the three participants
at the observation have these histories up to that date. The nine
participants in their three earlier orders have them up to their
respective earlier dates. The peak dates can differ. We have no
disjointness assertion across all branches.

For the same company row observed at $x$ and $y$, we can
[separate two histories](../APulso/HistorySeparate.lean). At
$\varepsilon=1/200$ the first pays $0.995e(x)$ by $x$. The second
pays $0.495e(y)$ using only dates strictly after $x$ through $y$.
The earlier allowance $B$ is bounded by the company's allowance $C$.
The charge $c$ computed with $B$ therefore fits the force and scaled
omission charges already paid with $C$. This gives $H_y(x)<0.505e(y)$.
If the row only clears its allowance later, its opening value there
is below $\varepsilon e(y)$. Either way we can start at level $0.505$.

The percentages have different denominators. These histories and
the company payment can use some of the same dates.

For a fixed charge rule, moving the deadline from $z$ back to $y$
subtracts $\int_y^z c$ from every earlier $H_z(t)$. Signed differences
survive this change. Ratios can change. Return to work units before
combining histories.

## Check the comparisons

Run `lake build` from the root. These declarations use the company
and the orders in the same `ThirteenSample`. The sampling result is
conditional on the forced endpoint being missed.

```lean
import APulso
open APulso.CutFlow

#check missed_thirteen_retirements
#check ThirteenUsing.levels
#check Receipt.stock_le
#check CompanyReading.separate_levels
#check CompanyReading.share_intervals
#check CompanyReading.erasure_cover
#check PriorCover.exterior
#check coverReceipt_integral_le_reports
#check claims_integral_le_demand
#print axioms CompanyReading.erasure_cover
#print axioms claims_integral_le_demand
```
