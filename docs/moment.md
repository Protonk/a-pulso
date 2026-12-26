# The moment of apparent stillness

Give the observer every cross-section of the flow, all the way from
rest to a chosen time $H$. For each $x$ report the mean velocity over
the transverse torus,

$$
Pu(t,x)=\frac{1}{(2\pi)^2}\int_{\mathbb T^2}u(t,x,y,z)\,dy\,dz .
$$

This includes the momentum of every slab between two cuts in $x$,
however thin. At $H$ give the observer the first $m$ time derivatives
of this whole record as well. By then the applied force has fallen
continuously to zero. It stays off.

**Every reading can be exactly zero, with a later signal of fixed
size in either direction.** We can set the budget, the spatial test
and the entire later observation window before learning $m$.

The bathtub suggests the question. Our model is Toromi's periodic
viscosity-one equation. There is no free surface. A velocity field
that vanishes everywhere at switch-off stays zero. What disappears
here is the mean of a moving field.

## One experiment with numbers

Take $H=1$. Write $S(u)=-\operatorname{Im}\widehat u_z(1,0,0)$,
the normalized pairing with $\sin x$. For every positive integer $m$
there are two runs $u_+,u_-$ with the following properties.

* Both start at rest. Their continuous projected $\dot H^5$ forces
  start at zero and vanish from time one onwards. Each pays
  $3\int_0^1 W_{-1}(f(t))\,dt\le 1/4$.
* Both have $Pu=0$ throughout $[0,1]$. At one, all ordinary two-sided
  derivatives of $Pu$ through order $m$ vanish.
* Throughout $9/8\le t\le 5/4$,

$$
S(u_+(t))\ge 2^{-18},\qquad S(u_-(t))\le -2^{-18}.
$$

* Both unforced futures are global. At every elapsed time since
  release they have equal accumulated **coast** action and equal
  fresh $G$. Both release fields could also be made by single kicks
  from rest at exactly equal prices, at most $15/64$.

[`example_moment`](../APulso/MomentExample.lean) checks the numbers.
[`interior_wave`](../APulso/InteriorMoment.lean) allows any $H>0$,
scale $0<r\le 1/64$ and first delay $0<h\le 1/4$. The force price
bound is $16r$. At every delay $s\in[h,1/4]$ the two signed readings
are opposite and their magnitudes are at least $r^2s/8$.
The preparation forces can differ. We make no claim that an observer
who knows them, or measures kinetic energy, would infer rest. Each
preparation spends at most $r/3$ in action and each entire coast
spends at most $-\log(1-15r)$.

The formal coordinate convention for $P$ keeps the rows $(k,0,0)$
for $k\ge0$. Reality supplies the others. [`Only`](../APulso/SliceSupport.lean)
and [`Quiet`](../APulso/SilentSlice.lean) ensure that after release
the only possible contribution to $Pu$ is
$2 e_z\operatorname{Re}(e^{ix}Z(s))$ for one complex coefficient
$Z(s)$. Both quadratures vanish through the specified order.

## When one cosine carries the wave

Start the coast with horizontal velocity $b e_x\cos Ny$ and an
arbitrary vertical velocity independent of $z$. The horizontal wave
decays by heat. The vertical part moves with it. At longitudinal
frequency $K>0$, write $z_j(s)=\widehat u_z(K,jN,0)$, so that $z_0$
contributes to $Pu$. [The unforced equation](../APulso/SliceCoast.lean)
gives

$$
z_j'=-(K^2+j^2N^2)z_j-\frac{iKb}{2}e^{-N^2s}(z_{j-1}+z_{j+1}).
$$

Every differentiation reaches at most one row farther. For $b\ne0$,
[`Chain.quiet_iff`](../APulso/StillJet.lean) proves the converse too.
The derivatives of $z_0$ of orders $0,\ldots,m-1$ vanish exactly
when $z_j(0)+z_{-j}(0)=0$ for $|j|<m$. For $m\ge1$ the next derivative
is then

$$
z_0^{(m)}(0)=(-iKb/2)^m\big(z_m(0)+z_{-m}(0)\big).
$$

For $c e_z\cos Kx\cos(mNy)$ the final parenthesis is $c/2$.
At $K=1,m=2$ the slice velocity and its rate vanish, while its
second derivative is $-b^2c\,e_z\cos x/4$. The first transport
moves the wave from $2N$ to $N$ and $3N$. The second reaches the mean.
[`still_example`](../APulso/StillExample.lean) realizes every depth
and proves separation for all sufficiently short positive delays.

Here the observer really does get an early warning. If the derivatives
through order $m$ vanish, [`warning`](../APulso/WarningCoast.lean) gives

$$
|z_0(s)|^2\le 2K^2 A(s)^2\,\frac{(A(s)/2)^m}{(m+2)!},
\qquad A(s)=\int_0^s W_0(u(\tau))^2\,d\tau .
$$

[The estimate](../APulso/Warning.lean) bounds the first transfer
by integrating the product of wind and velocity. On every further
step the heat term absorbs a factor of $K$ in the derivative of
the squared amplitude. Each step costs one more integral against
$dA/2$. At fixed action and $K$ the signal becomes uniformly small,
even when $N$ varies. The crucial inference is that silence excludes
nearby sources.

## When several waves feed the same slice

Keep a source **one transfer away**. The fixed reference field is

$$
x_* = 2r e_x\cos y + 2r e_z\cos(x+y).
$$

Its transverse mean is initially zero, with $Z_*'(0)=-ir^2$. The signal
$-\operatorname{Im} Z_*(s)$ is at least $r^2s/4$ for $0<s\le1/4$.
[`base_signal`](../APulso/WarningSignal.lean) keeps every feedback
term by comparing the two neighbors with heat.

Introduce $m$ additional wind frequencies. For a large integer $L$
let $q_0=1$ and $q_p=pL$ for $1\le p\le m$. Use the release field

$$
2r e_x \sum_{p=0}^m \cos(q_p y)
+ 2 e_z\operatorname{Re}\left(e^{ix}\sum_{p=0}^m a_p e^{i q_p y}\right),
\qquad a_0=r .
$$

The negative longitudinal frequencies are determined by reality.
At longitudinal frequency one write $z_j$ for **every** vertical row
$(1,j,0)$ and $Z=z_0$. By [`strip`](../APulso/StripCoast.lean),

$$
z_j'=-(1+j^2)z_j-ir\sum_{p=0}^m e^{-q_p^2s}
      (z_{j-q_p}+z_{j+q_p}).
$$

Each $a_p$ can reach $Z$ in one transfer. Already
$Z'(0)=-ir\sum_p a_p$. A vanishing first derivative can now mean
cancellation among several nearby sources.

1. **Compute the test.** For fixed wind, the map from vertical
   amplitudes to time derivatives is complex linear. Differentiating
   $e^{\mu s}z_j$ gives a diagonal factor $\mu-1-j^2$ and shifts
   $(\mu,j)$ to $(\mu-q_p^2,j\pm q_p)$. [`Cluster.jet_entry`](../APulso/ClusterJet.lean)
   gives the exact matrix for $Z^{(\ell+1)}(0)/L^{2\ell}$,
   $0\le\ell<m$.
2. **Separate the scales.** At fixed order a heat factor can contribute
   $L^2$. A transport factor costs one differentiation and contributes
   no power of $L$. At least one transfer is necessary. After division,
   only the terms with exactly one transfer survive. The incoming
   vertical wave and its matched wind each pay $q_p^2$ in heat rate.
   [`Cluster.entry_limit`](../APulso/ClusterLimit.lean) gives limiting
   columns $-ir\,\lambda_p^\ell$, where $\lambda_0=0$ and
   $\lambda_p=-2p^2$ for positive $p$. The proof includes
   paths through resonant sums and differences.
3. **Solve at finite $L$.** The high columns converge to an invertible
   Vandermonde matrix times $-ir$. [`Cluster.cancel`](../APulso/ClusterMatrix.lean)
   gives bounded coefficients solving the exact equations for all
   sufficiently large $L$. The bound can depend on $m$. The limiting
   matrix alone would miss the smaller terms we must cancel.
4. **Follow the coast.** If $|a_p|\le B$ for $p>0$, the change from
   $x_*$ costs at most $d=m(2r+2B)/L$ in $W_{-1}$.
   [`cancel_near`](../APulso/ClusterData.lean) makes it arbitrarily
   small. Toromi's [discounted comparison](../APulso/SliceStability.lean)
   then gives $|Z(s)-Z_*(s)|\le 2d$ for the **entire** unforced future
   once $d<1/6$. Taking $d<\min(r,r^2h/16)$ leaves the claimed
   signal throughout $[h,1/4]$.

[`fixed_wave`](../APulso/FixedWave.lean) puts these steps together.
Negating the vertical part reverses the signal while preserving each
Fourier vector norm on the two coasts. [Reflection](../APulso/StillMirror.lean)
then gives the agreement of action and fresh lifetime.

## Where the moment comes from

The experiment can be prepared without a jump. Let $x$ be a release
field, $F(x)$ the unforced velocity derivative and $p$ the fraction
of a short preparation interval of length $T$ already elapsed. Use

$$
u=(3p^2-2p^3)x+T(p^3-p^2)F(x),\qquad g=u'-F(u).
$$

The derivative begins at zero and ends at $F(x)$, so the force vanishes
at both ends. For $m\ge1$, both $x$ and $F(x)$ have zero transverse
mean. The entire preparation therefore has zero transverse mean. The first
coefficient increases from zero to one. Its integrated price before
the factor three is exactly $W_{-1}(x)$. For each finite field the
remaining force and the action density stay bounded as $T$ shrinks.

[Prepare](../APulso/Prepare.lean), [wait at rest](../APulso/PrepareAt.lean)
to place the release at the common clock $H$, then
[attach the unforced coast](../APulso/Release.lean).
[`glue`](../APulso/StillGlue.lean) joins the silent past to the right
derivatives, checking differentiability at the moment itself.

**The example survives a common modulus of accumulated action.**
[`common_windows`](../APulso/MomentAction.lean) selects one pair for
each depth $n+1$. Each whole action history differs by at most
$7/(n+1)$ from the same function
$A_*(\max(t-H,0))$, the coast action of $x_*$ on the shifted clock.
On each compact time interval, any action allowance admits one
window width valid for every run. This is the condition from
[the memory question](window.md), where the reader is given a
message about the history. Here the reader sees only the slices.
The preparation may still use arbitrarily high frequencies and
large instantaneous forces.

## Reproduce the experiment

Run `python3 -B examples/still.py` with Python 3.8 or later.
[The script](../examples/still.py) takes $r=1/64$, $L=2^{20}$ and
$m=1,\ldots,7$. It differentiates the row equation by the product
rule, retains every frequency reached at each order, solves over
rational real and imaginary parts, then checks the derivatives again
on the assembled field. For $m=7$ the first nonzero derivative is the eighth.
The correction has $W_{-1}$ mass below $5.74\times10^{-7}$.
Comparison gives a sine signal above $6.48\times10^{-6}$ throughout
the window. Only the displayed decimals are rounded.

Lean proves existence for arbitrary depth. The script checks these
particular finite systems independently. No simulation of the high
frequencies is needed.

Run `lake build` and inspect the statements with

```sh
lake env lean --stdin <<'EOF'
import APulso
open APulso.Slice
#check Chain.quiet_iff
#check uniform_warning
#print FixedWave
#print Moment
#check example_moment
#check common_windows
#print axioms interior_wave
#print axioms common_windows
EOF
```

## Move the switch earlier

The order of choice matters. Each finite inspection gets a field
constructed for that inspection. A single field invisible to every
order would require another argument. The second team's Luna proposed
an experiment with nonnegative smooth bumps $\phi,\psi$ in disjoint strips
of the $y$ circle. Start a coast at
$\varepsilon(e_x \phi'(y)+e_z\cos x\,\psi'(y))$. Test whether every time
derivative of the transverse mean vanishes while diffusion still
allows a later signal. A specific quantity to check is the proposed
limit at fixed $s>0$, with $D_s$ the one-dimensional heat operator
and brackets denoting the normalized mean in $y$,

$$
\lim_{\varepsilon\to0}\varepsilon^{-2}S(u(s))
\ \stackrel{?}{=}\ -\tfrac14 e^{-s}\langle(D_s\phi)(D_s\psi)\rangle .
$$

Both the proposed limit and silence to every order remain open here.
The finite matrix proof uses only finitely many initial frequencies.

There is a sharper test of the role of release. **If the force has
already been off for a fixed positive time when the photograph is
taken, does some finite number of silent derivatives now rule out a
specified later signal?** Keep the price, action control, spatial
test and later delay fixed. Give the observer only the derivatives
at the photograph, without the intervening movie. Start by asking
whether [regularization during the preceding coast](../APulso/Regularizing.lean)
gives uniform control of the time derivatives at its end. The
construction above uses the high frequencies at the very instant
they are released.
