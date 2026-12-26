# Two motions in one flow

[The finite experiment](moment.md) builds new initial data each time
the observer asks for another derivative. Here we keep the entire flow
fixed. Give the observer the mean velocity on **every** section
perpendicular to $x$, continuously from rest to release at $H$. At $H$
give them every ordinary two-sided time derivative of those means.

All these observations are zero. Yet there are two choices of sign for
the same experiment that yield opposite, nonzero readings at every
sufficiently late time. The measured quantity is the normalized pairing

$$
S(u) = \langle u_z\sin x\rangle = -\operatorname{Im}\widehat u_z(1,0,0).
$$

## The release

Write $\chi(h)=\exp(-1/h)$ for $h>0$ and zero otherwise. Choose

$$
\phi(y)=\chi(\cos y-1/2),\qquad
\psi(y)=\chi(-\cos y-1/2).
$$

The two caps have disjoint supports. Start the unforced coast with

$$
x_\pm = \varepsilon e_x\phi'(y)
  \ \pm\ 2\varepsilon e_z\cos x\,\psi'(y).
$$

Each motion by itself would follow heat forever. The two together
are one divergence-free velocity field. The horizontal motion still
follows heat. It transports the vertical motion. The latter cannot
transport anything here because all fields are independent of $z$.
The pressure projection leaves the vertical transport unchanged.
[BandCoast](../APulso/BandCoast.lean) proves this for the actual Toromi
solution. All clocks $t$ below measure time since release.

The states can be prepared from rest at **any** prescribed $H>0$ by
continuous projected $\dot H^5$ forces that vanish at release and stay
off. For $0<r\le 1/64$, we can keep the price
$3\int_0^H W_{-1}(f)\le 16r$ and the preparation action at most $r/3$.
We choose $\varepsilon>0$ sufficiently small for that budget.
The two forces can differ. The observer sees neither of them.

## What every derivative misses

On the plus branch write $f_p=ip\widehat\phi_p$, $g_p=ip\widehat\psi_p$
and $z_j(t)=\widehat u_z(1,j,0)$. Then

$$
z_j'=-(1+j^2)z_j-i\varepsilon
  \sum_p f_p e^{-p^2 t}z_{j-p},\qquad z_j(0)=\varepsilon g_j .
$$

At release, every spatial derivative of the wind vanishes wherever
the vertical profile is nonzero. In Fourier terms this says

$$
\sum_p P(p)f_p g_{j-p}=0
\qquad\text{for every polynomial }P\text{ and every }j .
$$

This identity is [`Apart`](../APulso/Separate.lean). It is the reusable
step. Differentiate $e^{-vt}z_j(t)$, carrying the auxiliary rate $v$
along. A transfer from row $j-p$ replaces $v$ by $v+p^2$. If the previous
derivatives at zero agree with heat, the transfer is precisely a sum
of the displayed kind. Induction gives

$$
z_j^{(n)}(0^+)=(-(1+j^2))^n z_j(0)
\quad\text{for all }j,n.
$$

Thus **every vertical row has the same derivatives as in the independent
heat experiment**. In particular $z_0(0)=0$ and every derivative stays
zero at that clock. The other longitudinal frequencies in the slice
are absent throughout. The proof uses [smooth Fourier inversion](../APulso/SmoothCircle.lean),
[the two caps](../APulso/DisjointProfiles.lean) and
[polynomial bounds for differentiated series](../APulso/RapidStrip.lean).
It never sums a Taylor series in time.

The same identity makes every linear combination of the release velocity
and its Laplacian have zero self-advection. This supplies the tangent
plane for [continuous preparation](../APulso/BandPrepare.lean).
[`prepare_all`](../APulso/AllQuiet.lean) joins the silent past to the coast
once, giving ordinary derivatives of all orders at the interior clock.

## What diffusion remembers

Let $D_t$ be heat on the transverse circle. Set $a=\widehat\phi$,
$b=\widehat\psi$ and write the heat overlap in Fourier coordinates,

$$
C(t)=\langle D_t\phi\,D_t\psi\rangle_y
    =\sum_p e^{-2p^2t}a_p b_{-p}.
$$

The initial overlap is zero. Its limit is $a_0b_0>0$. Differentiating
gives $C'=-2\langle D_t\phi'\,D_t\psi'\rangle_y$.
[Overlap](../APulso/Overlap.lean) proves these identities for the
Fourier sum. Integrating the first transport of the freely diffusing
vertical velocity yields the term $i\varepsilon^2 e^{-t}C(t)/2$.

Put $A=\sum|f_p|$, $D=\sum|g_p|$. For $\varepsilon A\le 1/2$,
[`uniform_error`](../APulso/OverlapSignal.lean) proves

$$
\left|z_0(t)-\frac{i\varepsilon^2}{2}e^{-t}C(t)\right|
\le 2\varepsilon^3 A^2D\,e^{-t}\qquad(t\ge0).
$$

The wind has no constant mode, so its mass decays at least as fast
as $e^{-t}$. After accounting for longitudinal heat, the remaining
transport has a finite integral. This is why the error estimate works
for all times. For the original proposal with vertical coefficient
$\varepsilon$ in place of $2\varepsilon$, [`sine_limit`](../APulso/OverlapLimit.lean)
checks $\lim_{\varepsilon\downarrow0}S/\varepsilon^2=-e^{-t}\operatorname{Re} C(t)/4$.

[`persistent_moment`](../APulso/InfiniteMoment.lean) gives a delay $T>0$
that can be fixed before the budget and release clock. One pair then
works for every derivative order and every $t\ge T$. For some $c>0$,

$$
S(u_+(H+t))<-c e^{-t},\qquad S(u_-(H+t))>c e^{-t}.
$$

The two global coasts have the same accumulated coast action and fresh
$G$ at every date. The comparison with rest concerns only the slice
observations through release. We have no claim of a waiting interval
of exact silence after release.

## One way through

The extra observation $\operatorname{Im}\widehat u_z(1,1,0)$ at release
already separates the two signs. There is also an experiment that keeps
the original slice instrument. Add $d e_x\sin y$ at release in each run.
The kick itself has zero slice mean and costs $3|d|$.

On the plus branch the new right derivative of $S$ is
$d\varepsilon(-\operatorname{Re} b_1)>0$ for $0<d\le 1/8$. On the minus
branch it is the negative of this. The cap around $\pi$ gives
[$\operatorname{Re} b_1<0$](../APulso/ProbeProfile.lean).
[The probe](../APulso/SliceProbe.lean) puts horizontal motion directly
where the vertical profile lives. [`FlatPair.after`](../APulso/InfiniteMoment.lean)
gives opposite signs at all sufficiently short positive delays after the kick.

There is a second route that leaves the flow alone.
[Which way does it reach zero?](which-way.md) gives a certificate based
on a single later observation and a budget.
