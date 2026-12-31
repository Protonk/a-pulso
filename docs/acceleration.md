# How much does the freedom in the pressure buy?

[§1.12](../paper/A-PULSO.pdf#nameddest=ap-unforced-reading-from-forced-runs) is a theorem about regular
periodic Fourier arcs. This note compares its hypotheses and conclusions
with the smooth periodic problem. It also records the provenance of the
accelerating frame.

## Which pressure?

[Fefferman's statement and its errata](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf)
require **periodic pressure** in the periodic problem. Read the correction
to (8) together with velocity periodicity in (10) and joint smoothness
through the initial time in (11). Averaging the equation over a cell
gives $m'=h$. The periodic gradient and the Laplacian integrate to zero.
Incompressibility writes convection as a divergence.

An affine pressure on the cover has a spatially uniform gradient.
For example, with zero data and force, $u=ct$ and $p=-c\cdot x$
solve the equations on the cover for any constant vector $c$.
Periodicity of $p$ forces $c=0$. This is the difference between
the two pressure conventions in [the index](../index/clay.md).

[Tao, *Localisation and compactness properties of the Navier–Stokes
global regularity problem*, §6](https://arxiv.org/pdf/1108.1165#page=38)
uses a quadratic translation in the proof of Proposition 1.7 on a
finite interval. Assuming his unforced Conjecture 1.4, the linear
frame velocity can be chosen separately for each horizon.
[Remark 6.2](https://arxiv.org/pdf/1108.1165#page=40) also describes
how a sufficiently rapidly growing nonlinear frame velocity would
give **one smooth solution on the whole half-line**. Tao omits the
details. Both arguments allow pressure without periodic normalization.

In §1.12 the question is how accurately one accelerated frame can
recover the unforced reading. For an input with integrable $W_{-1}$
size, one **constant acceleration** chosen for the desired accuracy
suffices for the discounted comparison at all dates. The comparison
itself makes sense even if some dates are missed.

## What the library supplies

Fix a continuous $H^5$ projected force $g$ with
$\int_0^\infty W_{-1}(g(t))\,dt<\infty$. Choose a vector $e$ with
$k\cdot e\ne0$ for every nonzero lattice vector. In the moving frame
the force is $g_\lambda(t,x)=g(t,x+\lambda t^2e)$.

* [Uniform comparison](../APulso/FrameGlobal.lean) fixes the force,
  direction and accuracy before the acceleration threshold. Every
  larger parameter works for all initial states, all dates and all
  stable tests. A stable test takes values in $[0,1]$ and is
  $3$-Lipschitz in $W_{-1}$. It can be chosen after the run.
* [Tracking](../APulso/FrameTracking.lean) gives attainment and
  $W_{-1}$ accuracy when the unforced discount at the date is bounded
  below. The comparison of velocities is in the moving frame.
* [The criterion](../APulso/FrameFloor.lean) takes the infimum over
  dates of the discount, with a missing date contributing zero. This
  converges uniformly in the initial state to $G$. Thus $G(a)>0$ is
  equivalent to global runs from $a$ with a common positive discount
  floor for arbitrarily large $\lambda$. The floor is a bound on the
  accumulated action shared across the family. At $G(a)=0$ one cannot
  conclude failure at any specified $\lambda$.
* [The laboratory equations](../APulso/FrameBalance.lean) put the
  original force pattern back. Starting at zero mean, the mean velocity
  is $2\lambda te$. A prescribed spatially uniform force $h(t)$ gives
  affine pressure $(h(t)-2\lambda e)\cdot x$. The action concerns the
  fluctuation alone. It is identical in both frames.

## What would complete the passage to the smooth problem?

First choose the pressure convention. In the Clay problem the mean
trajectory is fixed by the initial mean and the mean force. The
quadratic translation below can serve that problem only if
$h(t)=2\lambda e$ throughout. Under (9) a constant mean force on
the half-line must vanish. The comparison at arbitrarily large
accelerations therefore cannot directly supply the required solution.
For general $h$ one would need an argument with the prescribed mean.

The following steps concern the broader problem on the cover. They are outside
the conclusion of `Frame.global_lab`.

1. **Enter from physical data.** Convert unit periods and arbitrary
   positive viscosity to the paper's units. Separate the initial mean,
   the mean $h$ of the force, its periodic gradient part $\nabla\chi$
   and its projected part $g$. For an initial mean $m_0$ the intended
   displacement is $m_0t+\lambda t^2e$. The first translation can be
   applied to the input before the experiment. Verify the Fourier
   hypotheses from (8)–(9), using spatial derivative decay to integrate
   $W_{-1}(g)$.
2. **Exit to smooth fields.** Starting with smooth data, propagate all
   orders on each attained compact interval and recover joint
   smoothness up to time zero. Reconstruct the periodic pressure, add
   $\chi$ and the affine part, and verify the pointwise equations,
   periodic velocity and initial condition in the original units.
   `LabMotion` currently checks the mean balance, continuity in $H^3$
   and the projected equations with right derivatives in each row.
3. **Resolve the unforced question.** The global existence direction
   uses $G(a)>0$. Establishing this for every smooth periodic datum
   would address the central unforced regularity issue. In the other
   direction, a breakdown claim under (D) must exclude **every**
   permitted smooth solution for one admissible choice of data.
   The loss of a shared bound as $\lambda$ increases cannot do this.

The last distinction is visible even at the level of quantifiers.
A family can have a positive floor for each parameter and still have
those floors tend to zero. Any attempt to deduce a breakdown must
supply an argument for the individual runs.
