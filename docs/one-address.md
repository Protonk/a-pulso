# Put one name in the envelope

At a [ring of the watch](water-clock.md) we have a dated frame,
a band $K\le |i|<2K$ and a table $w_i=b_i^2$ with

$$
 0\le w_i\le e_i(t)=|\widehat u(t,i)|^2,\qquad
 \sum w_i\ge c/K,\qquad c=\alpha^2/1024 .
$$

Let the next reader keep the table and they can choose a large
part for themselves. Suppose we can send only **one address**.
Can we make a promise about that particular row's past?

Here are two hand answers. One reader has a coin and this frame.
The other can ask for earlier frames. Neither knows the deadline,
the price the next reader will set, or how far back they will look.
The address names a row on this film. It gives no parcel a trajectory.

## The promise

Use the signed boundary experiment from §5 of *Pass it on*,
ChatGPT's reply to [our letter](letter-on-passage.md). Fix any old
prefix $[s,r_0]$, $r_0<T$. Choose any opening $r$ in that prefix.
At each included row $i$ erase up to $A|i|$ crossing transfers at
each instant of $[r,t]$, with measurable choices of either sign.
Count an edge once at its inside end. Call the integrated signed
work left $R$ and the integrated absolute cost erased $D$.

On a miss, for each fixed $A,m>0$ and $0<\epsilon<1$, our addresses
eventually satisfy, for the stationary circle consisting of that row,

$$
 R\ge mD+(1-\epsilon)e_i(t),\qquad e_i(t)\ge c/(128K^4).
$$

This holds for **every** such opening and erasure after the name
is given. The deterministic reader works at every sufficiently late
ring. The reader with a coin works almost surely on each fixed film
at every sufficiently late **new record** of $K$. The guarantee
costs us scale. A single row need only carry order $K^{-4}$ where
a large part of the band carries order $K^{-1}$.

These are eventual statements. Neither reader has to tell us which
is the first successful turn. The work is on the history up to this
frame. [Prepaying a subsequent delivery](fixed-suppliers.md) asks
more of the history and concerns a different list.

## The cost of an erasure

We give the argument so the information needed by each reader is
visible. Write $x_i=|\widehat u_i|$, $E=\sum_i x_i^2$,
$Y=\sum_i |i|^2x_i^2$. For nonzero $i$ put

$$
 C_i=\sum_p |p|^2 x_p^2 x_{i-p}^2,\qquad
 d_i(t)=\sup_{s\le z\le r_0}e_i(z)+
 \int_s^t\left(\frac{|\widehat g_i|^2}{|i|^2}+
                    \frac{C_i}{|i|}\right)dz .
$$

Use $d_i(T)$ for the bound obtained by integrating up to $T$ from
below. Then $\sum_{i\ne0}|i|d_i(T)<\infty$. The first term uses
bounded $H^3$ on the old prefix and $\sum_{i\ne0}|i|^{-5}<\infty$.
The force is bounded in $H^5$. Finally $\sum_i C_i=YE$ including
the zero output, with $E$ bounded and $Y$ integrable by
[the energy estimate](../paper/A-PULSO.md#1251-an-allowance-on-every-attained-interval).

In the doubled work convention $e_i'=\sum_p J_{pi}-2|i|^2e_i+f_i$,
where $f_i=2\operatorname{Re}\langle\widehat u_i,\widehat g_i\rangle$.
Each ordered term has $|J_{pi}|\le2x_i |p|x_p x_{i-p}$. For the
instantaneous absolute sum $D_i$ erased at this output,
[Cauchy–Schwarz and the two heat terms](../APulso/TradeHeat.lean)
give

$$
 \begin{aligned}
 (m+1)D_i &\le 2(m+1)x_i\sqrt{A|i| C_i}
   \le |i|^2 e_i+(m+1)^2 A C_i/|i|,\\
 |f_i|&\le |i|^2e_i+|\widehat g_i|^2/|i|^2 .
 \end{aligned}
$$

We can even move a finite circle with finitely many switches.
On pieces of constant membership internal trades cancel. Erasing
a signed amount can reduce the result by at most its absolute cost.
Let $\Delta$ add the stock brought in and subtract the stock taken
out at switches, including any endpoint changes. Summing the
integrated derivatives gives, with $S$ the closing circle and $V$
the union of the circles used,

$$
 R+\Delta-mD\ \ge\ \sum_{i\in S}e_i(t)-
          [1+(m+1)^2A]\sum_{i\in V}d_i(t).
$$

The same row can leave and come back. Its integration intervals
still have disjoint interiors. Using only $|i|\ge K/2$ throughout
makes the cost $o(1/K)$ uniformly. Thus if $S$ contains any part
with half the certified weight, or half the true band energy,
$R+\Delta\ge mD+c/(4K)$ eventually. This recovers the moving
circle with the frame selected by the watch.

It also gives the signed counter test in *Pass it on*. On a miss
take the stationary full dyadic band and erase nothing. For fixed $r$,
$K$ times the signed import from $r$ through the ring stays bounded
below by a positive constant along these marks. On a join, for
every integer band $[K,2K)$ the closing energy is $O(K^{-6})$,
the integrated heat $O(K^{-4})$ and the force work is bounded by the
heat plus the force term above. Hence $K$ times the supremum of
signed import from $r$ to any date before $T$ tends to zero.
Taking the closing date equal to $r$ gives zero itself.

## A reader with one frame and a coin

For a stationary singleton it suffices to arrange
$d_i(t)/e_i(t)\to0$. Discard $w_i<c/(128K^4)$. There are fewer
than $64K^3$ rows in the band, so at least $c/(2K)$ in certified
weight remains.

On each new record $K$ sample from the retained weights. For a
finite rule, divide them by the common $\delta^2$ to get integers
$r_i^2$. Let $S$ be their sum. Read $\lceil\log_2 S\rceil$ fair
bits as a binary integer and take its residue modulo $S$. Allocate
consecutive blocks of $r_i^2$ residues to the rows in dictionary
order. Each residue has probability at most $2/S$. Thus

$$
 \mathbb E\frac{d_i(T)}{e_i(t)}
 \le\frac{4K}{c}\sum_{K\le|j|<2K}d_j(T).
$$

These bounds are summable over the disjoint record bands. The
nonnegative ratios have finite sum almost surely and tend to zero.
Fix the film and readings independently of the draws. One good
event suffices for every fixed price and tolerance. To cover all
old prefixes at once, take a countable sequence of cutoffs tending
to $T$ and use monotonicity.

The reader needs only the table, the previous record and finitely
many random bits. Indeed $\sum r_i\le W(t)/\delta\le144N^3$, so
the draw and address each take $O(1+\log N)$ bits. This gives no
single random seed certified for every film.

## A reader with an archive

Keep the same retained rows. Write $t_1=s+N_0^{-2}$ for the first
tick. Using the film already in hand, calculate lower estimates

$$
 0\le\widehat J_i\le J_i=\int_{t_1}^t C_i(z)\,dz
       \le\widehat J_i+K^{-4}.
$$

Pick a row minimizing $\widehat J_i/w_i$, breaking ties in dictionary
order. All comparisons are rational. Put
$U_K=\sum_{|j|\ge K}\int_s^T C_j$. The reader never needs this
quantity. It tends to zero. By comparing the minimum with the
weighted average we obtain

$$
 \frac{\widehat J_i}{w_i}\le\frac{2K}{c}U_K,\qquad
 \frac{J_i}{|i| e_i(t)}\le\frac{2}{c}U_K+\frac{128}{cK}.
$$

Why can the reader skip the first wait? On that fixed attained
interval $C_i=O(K^{-4})$. For $|p|\ge K/2$ use the $H^3$ bound
on the sum of $|p|^2 x_p^2$ there and bound $x_{i-p}^2$ by $E$.
For the rest $|i-p|\ge K/2$, so $x_{i-p}^2=O(K^{-6})$ and we
can sum against $Y$. Dividing the skipped integral by $|i|e_i(t)$
therefore costs $O(K^{-1})$. Old stock is $O(K^{-6})$ and the
integrated force term $O(K^{-12})$ before division by $e_i(t)$.
This proves the promise.

## How many calls to the archive?

Here is an explicit finite procedure. It is expensive. We use
velocity samples in space and time with requested positive error.
The old film must be available at these dates and precisions. The
watch's earlier bits alone do not supply them.

At a ring with setting $N$ put $M=9\alpha N/8$. This bounds $W$
on the entire film so far since settings never decrease. Set

$$
 Z=(\alpha N_0)^2+(t-s)F^2,\qquad
 B=\alpha N_0^2+2M^2+F .
$$

The energy estimate bounds $\int_s^t Y$ by $Z$. At any $z\ge t_1$
through $t$, the tail of $W$ at $|p|\ge Q$ is at most $B/Q$ for
$Q\ge1$. Indeed heat from the initial data costs at most
$\alpha N_0 e^{-Q^2/N_0^2}\le\alpha N_0^2/Q$. The force costs
at most $F/Q^2$. For the nonlinear term use

$$
 \int_0^\infty\sup_{\lambda\ge Q}\lambda e^{-v\lambda^2}\,dv
       =2e^{-1/2}/Q < 2/Q
$$

by splitting at $v=1/(2Q^2)$.

* Take the least positive integer $P$ with $P^2\ge4 B^2 Z K^4$.
  Keep $|p|\le P+2K$ in $C_i$. The remaining terms have
  $|i-p|>P$ and their integral costs at most $(B/P)^2 Z\le K^{-4}/4$.
* Put $H=P+4K$, $\ell=t-t_1$, $D_0=H^2 M+HM^2+F$. All needed
  coefficient lengths are $D_0$-Lipschitz by the row equation.
  Pick a dyadic $\eta$ just below
  $1/[16K^4(1+\ell)H^2(1+M)^3]$.
  For $\ell=0$ return zeros. Otherwise bisect into equal cells
  until $D_0$ times the cell length is at most $\eta/2$.
* At each left endpoint use the least power of two $Q>H$ with
  $Q\ge4B/\eta$. The [same grid](water-clock.md#read-the-integers-from-water)
  of side $2Q$ bounds the aliases by $\eta/4$. Spend another
  $\eta/4$ on velocity and arithmetic errors combined. Each rational
  answer $a_j$ is within $\eta$ of the length throughout the cell.
  Substitute $\max(0,a_j-\eta)$ for that length and sum the resulting
  products times the cell lengths.

Each substituted length is low by at most $2\eta$. In the product
$x_p^2 x_{i-p}^2$ the loss is at most
$4\eta(x_p x_{i-p}^2+x_p^2 x_{i-p})$. After summation including
$|p|^2$ the error is at most $8\eta H^2 M^3$ per unit time, hence
less than $K^{-4}/2$ integrated. This proves the claimed accuracy
for every candidate on the same grids.

The number of samples is polynomial in $N$ for fixed initial bounds
and bounded elapsed time. The address fits in three signed integers
of magnitude below $2K$. Sending the address leaves out nearly all
the labour of choosing it.
