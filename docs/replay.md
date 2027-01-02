# One point on an old photograph

Take the [ordered photographs](ordered-frames.md) of a forced
motion on $[s,T)$ with finite $T$, projected force continuous in
$H^5$ through $T$, dates hidden and approaching $T$ from below.
Take away the energy and slope instruments. Between deliveries
allow just **one velocity measurement at one point of one
available photograph**, to absolute error one.

This experiment concerns what the reader can tell from the
infinite record. A join means the forced motion reaches $T$.
Its unforced future is a separate question.

## Keep an arbitrarily sparse archive

Choose any infinite subsequence of the retained labels. Keep
those photographs available for repeated inspection. In advance
schedule all pairs of an archived label and a dyadic point on
the periodic box. At stage $k$ inspect the first $k$ points on
each of the first $k$ archived photographs, using one turn per
inspection. Wait for missing deliveries as necessary.

The running maximum of reported speeds is bounded exactly on
joins. Even a single threshold comparison per turn works.
Schedule triples including a positive integer threshold and
keep the highest threshold passed. Allow either answer within
one unit of the threshold.

The schedule puts no clock on the motion, nor does it adapt to
the measurements. It requires a growing archive and an address
for the current task. It gives no finite certificate of a last
successful comparison.

### Why any thinning works

On a join $H^3$ continuity bounds the speed on the whole film.
On a miss we claim

$$
 \|u(t)\|_\infty\longrightarrow\infty\qquad(t\uparrow T).
$$

Thus arbitrarily late archived photographs beat any fixed
threshold by more than one on some open set. Spatial continuity
and the dense probes finish the argument.

The periodic kernel of $e^{r\Delta}\Pi\operatorname{div}$ has
$L^1$ norm at most $C/\sqrt r$. Periodizing the Gaussian bounds
its derivatives of order $j$ in $L^1$ by $C_j r^{-j/2}$ by
scaling. Projection adds to the first derivatives a combination
of third derivatives integrated from $r$ to infinity, since the
inverse negative Laplacian on nonzero modes integrates the heat
multiplier. The same bound follows.

From a frame with speed bounded by $M$, the heat formula bounds
the running spatial maximum $S$ over an attained interval of
length $d$ by

$$
 S\le M+2C\sqrt d\,S^2+d\sup\|g\|_\infty .
$$

Take $d$ so small the right side at $S=2(M+1)$ is strictly
smaller than $2(M+1)$. A first contact is impossible on that
or any shorter interval. Arbitrarily late frames bounded by the
same $M$ would therefore bound a whole tail.

Testing against $-\Delta u$ gives
$Y'\le 2(\|u\|_\infty^2Y+\|g\|^2)$ for
$Y=\|\nabla u\|^2$ and normalized spatial $L^2$ norms.
First integrate on finite rows and pass to the limit on compact
attained intervals by $H^3$ continuity. A tail bound on the
speed would bound $Y$ by Gronwall, contrary to the
[every-date slope bound](../APulso/CutSlope.lean#L157).

## Let each photograph go

Here is a **conditional** converse. Suppose a missed run exists
whose limiting Fourier coefficients are those of a smooth state
$a$. We know of no such miss. Hide the force as well as the dates.
Permit different prescribed forces in different films.

Consider a deterministic reader using only point probes with
positive-error rational answers. Allow arbitrary adaptive sites
and precision, finite conversations on each turn, and revisits.
Suppose that on each stationary conversation only finitely many
distinct photographs ever receive infinitely many probes each.
This includes a fixed finite number of storage slots for old
photographs, with no way to call back an evicted photograph.

Then the entire conversation can fit **both a join and a miss**.
There is no restriction here on what the reader computes from
the replies or how much of that numerical record they keep.

### Why even point probes can agree

First the missed motion converges in $L^1$ at $T$. Use the heat
formula from $T-d$. The continuous heat arc from that date
approximates the film until $T$ within

$$
 2C\sqrt d\sup\|u\|^2+d\sup\|g\|_1
$$

in spatial $L^1$ by the same kernel estimate, since
$\|u\otimes u\|_1=\|u\|^2$. The energy is bounded and this
error tends to zero, giving a Cauchy limit. By Fourier uniqueness
the limit is $a$. Select a sequence of dates increasing to $T$
with almost everywhere convergence.

Every finite reply string comes from a countable alphabet.
Consequently all possible probe sites across the whole decision
tree form a countable set, even if their coordinates are real.
One common spatial translation makes the chosen sequence
converge at every such site. Translate both films and their
forces together.

Give strictly interior rational replies on the stationary film
$a$. Look at the whole resulting conversation. After the last
label ever probed infinitely often, each photograph has a finite
ultimate list of requests, however late some may arrive. For each
such label choose an increasingly late entry of the convergent
sequence fitting that entire list. The answers are identical,
so adaptive choices agree as well. This constructs two records
without a deadline for choosing their dates online.

### Include the photographs that never leave

Place all labels through that last exceptional label on an
initial stationary plateau in the missed film. Use a smooth
time cutoff $\chi$ rising from zero to one in the interior and
put $v=\chi u+(1-\chi)a$. With $g^a$ the stationary force, the
required projected force is

$$
 \chi g+(1-\chi)g^a+\chi'(u-a)+\chi(1-\chi)B(u-a,u-a)
$$

in the [paper's sign convention](../paper/A-PULSO.md#111-the-problem-at-an-attained-instant).
It equals the old force near $T$. The new film agrees there
with the old missed film and still misses.

For regularity on the switching interval, bootstrap $C H^3$
to $C H^6$ on interior compact intervals, shrinking slightly
at each step. From $C H^q$ for $3\le q\le 11/2$ the heat
source is $C H^{q-1}$ by the product bound and $g\in C H^5$.
Heat gains $3/2$ derivatives with integrable cost $O(r^{-3/4})$,
giving the next half step. Thus the displayed force is continuous
in $H^5$ throughout. The plateau accommodates the finite prefix.
If no photograph receives infinite attention, it can be omitted.

These hand arguments separate two uses of an old photograph.
Its previous answers can be kept forever. Returning to the
photograph for **a question nobody has asked yet** asks more.
