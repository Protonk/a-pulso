# Every particle, or one kick?

Put a drop of dye anywhere at the beginning of one wait. At
the end I will tell you exactly where it went. I can do this for
**every starting point** and still leave every answer possible
to the question “Which watches rang?”

Give me one replay of the wait. Subtract one cosine at the start.
At the end take a single discounted reading. With enough precision
it answers the question for **all** the watches. Choose the name
you want to ask about afterwards.

The replay must keep the original prescribed force, with its exact
timing, all the way to the end. Different films use different forces.
The reader knows the family and can call for this replay without
being told which force the apparatus kept. There are no intermediate
observations and no early switch-off.

## Place the pulses

Use [the four pairs](watch-phases.md) with $m\ge1$ watches in one
wait $H=N^{-2}$. Set

$$
 h=H/m,\qquad \rho=h/8,\qquad Q=8N^3,\qquad
 d=\frac{\alpha}{128N^2},\qquad \alpha=1/64 .
$$

Take a power of two $N\ge128$ so large that $m\le N^3/4096$
and $5h<2^{-(m+1)}$. Watch $i$ samples at
$t_i=(i+1/4)h$, $0\le i<m$. In its cell use

$$
 x(t)=\psi((t-T_i)/\rho),\qquad
 \psi(y)=\big(\max(0,1-y^2)\big)^2 .
$$

For a ring $b_i=1$ put $T_i=t_i$. For silence $b_i=0$ put
$T_i=t_i+h/2$. Each cell contains the entire pulse in either case.

In horizontal coordinates $X,Y$ the four cosines have arguments
$X+2Y,X-2Y,2X+Y,2X-Y$. All point vertically. To reproduce the
[amplitudes](../APulso/EqualPower.lean), put

$$
 v=1+\frac{77x}{16Q-38},\qquad
 M(x)=\frac{77(1-x)}{16v^2+16v+12}.
$$

The Fourier lengths **per sign** in units of $d$ are

$$
 2Q+1/16+vM,\quad Q+39/16-(1+v)M,\quad M/2,\quad M/2 .
$$

Multiply these by $2d$ for the cosine amplitudes. Their sum is
$W=d(6Q+5)$. The fourth amplitude is $c(t)=dM(x(t))$.

A particle keeps $X,Y$. Its vertical displacement is the sum of
the four cosines at those coordinates times the respective
amplitude integrals. Translating a complete pulse within its cell
preserves each integral. Even the final positions of all labelled
particles agree across all $2^m$ films.

## Subtract the fourth cosine

An amplitude $a(t)$ has prescribed force $a'(t)+5a(t)$.
These fields transport none of their own variation. Kick by
$-\cos(2X-Y)e_z$ at time zero. Keeping that force changes only
the fourth amplitude, to $c(t)-e^{-5t}$. It stays negative since
$0\le c(t)\le7d/4<e^{-5H}$. The sum of Fourier lengths becomes

$$
 \widetilde W(t)=W-2c(t)+e^{-5t}.
$$

Every replay reaches $H$ with the same edited velocity. Even its
change to the particle displacements is common to all films.

Start the action count at zero for this experiment. At $H$ turn
off the force. The four amplitudes now decay at rate five, so the
[fresh answer](../APulso/WatchWater.lean) is
$\exp(-\widetilde W(H)^2/10)$. Read the discounted answer $R$.
Its negative logarithm is

$$
 D=-\log R=\int_0^H\widetilde W(t)^2\,dt+\widetilde W(H)^2/10 .
$$

A known earlier action would just add to $D$.

On expanding the square, only $-4\int_0^H e^{-5t}c(t)\,dt$
depends on the choices. Both $\int c$ and $\int c^2$ stay fixed.
Write the dip in the fourth amplitude and its weighted integral as

$$
 g(s)=7d/4-dM(\psi(s/\rho)),\qquad
 J=\int_{-\rho}^{\rho} e^{-5s}g(s)\,ds .
$$

We have $c(t)=7d/4-\sum_i g(t-T_i)$. An earlier dip gets
more weight. Relative to the all-late value $D_0$ we obtain

$$
 D=D_0+S\sum_{i=0}^{m-1} b_i q^i,\qquad
 q=e^{-5h},\qquad S=4J e^{-5h/4}(1-e^{-5h/2}).
$$

Here $g(s)\ge(7d/4)\psi(s/\rho)$ since $v\ge1$. Pair $s$ with
$-s$ and use $\int_{-1}^1\psi=16/15$ to get
$J\ge7dh/30$. In particular $S>dh^2/2$, using $e^{-5h/4}>1/2$
and $1-e^{-5h/2}>5h/4$.

Try adding that same cosine instead. The fourth amplitude stays
nonnegative and the sum becomes $W+e^{-5t}$ in every replay.
This hand check gives the same discounted answer for all rosters.
Both signs leave a common closing velocity across the rosters.
Only subtraction made the action depend on when the fourth
amplitude dipped.

## How many digits?

Subtract two distinct sums and call the resulting polynomial $P$.
Expand at one. Its coefficients are integers with absolute sum at
most $\sum_{i<m}2^i<2^m$. Put $z=1-q$. If the first nonzero term
has degree $k$, its magnitude is at least $z^k$. All higher terms
together cost at most $2^m z^{k+1}<z^k/2$ since
$0<z\le5h<2^{-(m+1)}$. Hence

$$
 |P(q)|>z^{m-1}/2 .
$$

Prepare the finite table of possible $D$ values from the public
formulas. The integrals can be enclosed to arbitrary accuracy
on the known pulse pieces. Choose the nearest entry. Since
$z>5h/2$, a sufficient bound on the **sum** of the log reading
error and the largest table error is

$$
 \tau=\frac{dh^2}{8}\left(\frac{5h}{2}\right)^{m-1}.
$$

If the instrument reports $R$ itself, use $\widetilde W\le W+1$.
With the action count starting at zero this gives
$L=4^{-\lceil(W+1)^2(H+1/10)\rceil}\le R$.
Ask once to error $L\tau/8$. The report exceeds $L/2$, so taking
its log costs at most $\tau/4$ in propagated error. Allow
$\tau/4$ for rounding that log and $\tau/2$ for the table.

One reading can be very expensive. If the reader leaves a fixed
number of bits and every name must still be answerable, at least
$m$ are necessary.

## What Lean checks

[WatchReplay](../APulso/WatchReplay.lean) checks the initial
kick, the edited arc with exactly the original force, the
common closing state and the equality of the original amplitude
integrals governing particle displacements. `read_all` proves
injectivity of the actual discounted observable. `after_sealing`
relates it to every allowed rounding of the **original** watches.
The instance `hundred` uses $N=2^{50}$ and $m=100$.

[WatchMoments](../APulso/WatchMoments.lean) proves the translation
and weighted integral formulas. [OneReading](../APulso/OneReading.lean)
checks the polynomial gap, the nearest-entry rule and the message
count. The explicit lower estimate on $J$, conversion to raw reply
precision, and interpretation of the amplitude integrals as particle
motions are hand arguments.

```lean
import APulso
open APulso.WatchWater
#check roster
#check records
#check replay_arc
#check same_close
#check read_all
#print axioms hundred
```

[Mark one particle](mark-one-particle.md) trades the discounted
answer for a final position. It uses a different kick.
