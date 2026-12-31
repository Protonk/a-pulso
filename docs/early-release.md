# Three tests for early release

Can a prescribed force miss a finite date $H>0$ if the unforced
coast from **every** earlier state would be global? This is still
open here. The [earlier calculation](abstract-questions.md) looked
at the whole future. [Section 1.21](../paper/A-PULSO.pdf#nameddest=ap-let-go-just-before-stop)
now puts the cost inside the time remaining to $H$.

Take one force $g$ continuous in $H^5$ through $H$ and one forced
motion $u$ reaching all earlier dates. Put $h=H-s$,
$R_s=\int_s^H X(g(t))\,dt$ and $D(s,t)=K_{t-s}1(u(s))$.
A coast missing $t$ gives zero. Write $D_s=D(s,H)$.

## What the pairs can use

* The forced motion reaches $H$ exactly when [some early release](../APulso/EarlyRelease.lean)
  has $D_s>(eR_s/2)^4$. A miss forces $D_s\to0$. Every
  coast that reaches $H$ then has $R_s>0$ and spends at least
  $4\log(2/(eR_s))$ in action by $H$.
* [Moving the switch](../APulso/SwitchCost.lean) costs an
  unbounded total rise on **every** scale of §1.21.6 if the
  forced run misses and all the releases reach $H$. One fixed
  starting date works with arbitrarily fine partitions.
* [Two cuts](../APulso/ReleaseProfile.lean) satisfy
  $|D(s,t)-D(s,r)D(r,t)|\le3\int_s^r X(g(v))\,dv$.
  When the full limits $f(b)=\lim_{s\uparrow H}D(s,H-bh)$ exist
  for $0<b\le1$, the [only possible shapes](../APulso/ProfileShape.lean)
  are $b^\alpha$ with $\alpha\ge0$ and the drop to zero for
  every $b<1$. The value at $b=1$ is one in both cases.

These are checked in Lean. Below are questions and hand
calculations for testing them.

A [new hand proof](discount-scale.md) bounds the positive
variation for a bounded logarithmic scale even when the replacement
prescription is nonzero. That scale stays finite at failure.
The question about a scale diverging at zero remains open.

## 1. Can the rise stay bounded along the actual force?

Try $C(d)=\log(1+\sqrt{-2\log d})$ for $0<d\le1$. Compare
$S_{r-s}u(s)$ and $u(r)$ over $[r,H]$ as in §1.21.6.
Can the sum of positive increases stay bounded on **one**
sequence of lists from a fixed start ending arbitrarily close
to $H$? Try paying with $\int_s^r\|g\|_5$ on each piece.
Keep track of any constants that might grow as $r\uparrow H$.

The right-angle experiment in *The price of switching off*
suggests this scale. Here is a finite-time test. Put
$B_h(a)=\sqrt{2I_a(h)}$. At $a=c e_z\cos x$, $c>0$, the
right derivative of $B_h$ in the direction $e_z\cos y$ is
$F=\sqrt{1-e^{-2h}}$. Turn the kick to $e_x\cos y$. The first
two new vertical rows contribute $ct e^{-2t}$ to the right
derivative of $W_0$ in addition to the horizontal $e^{-t}$.
This predicts

$$
 B_h'= F+\frac{2c}{F}\int_0^h t e^{-3t}\,dt .
$$

The slope grows without bound in $c$. Dividing by $1+cF$
brings it below one, since $2\int_0^h t e^{-3t}dt\le F^2$.

**First experiment.** Prescribe the horizontal velocity
$a(t)e_x\cos y$ by forcing with $(a'+a)e_x\cos y$. Start the
vertical velocity at $c_1\cos x+c_2\cos(x+2y+\varphi)$.
Both waves now feed the same row. Change only $\varphi$.
Use the same driver on every interval of a given run. Compare
the finite sums and bound errors from all omitted rows. These
planar controls have global coasts. A large slope here tests a
proposed estimate, never a singularity.

**Challenge on exchange.** A uniform local bound on all
directions at all surviving states could be integrated on a
straight segment from rest up to a first zero of the reading.
The cost would stay bounded even as the scale diverged. Mark
exactly where the proof uses the actual force and its history.

## 2. Which release histories can belong to one motion?

Use unit force size $X(g)=1$ and $0<h\le1$. Try these scalar
fourth roots of release discounts on $0\le v\le h$,

$$
 w_s(v)=1-(1-kh)(v/h)^j,\qquad D(s,s+v)=w_s(v)^4.
$$

The terminal reading is $(kh)^4$. Section 1.21.4 requires
$2kh/e\le P_s=\int_0^h w_s(v)\,dv=h(j+kh)/(j+1)$ at a miss.
For the second check, cut the time left in half twice.

| $j,k$ | Weighted impulse | Two cuts |
| --- | --- | --- |
| $1,1$ | Fails for small $h$ | The limiting profile $b^4$ multiplies. |
| $3,1$ | Passes | At the quarter cut the fourth root tends to $37/64$. Multiplying the two half readings gives fourth root $49/64$. |
| $1,1/4$ | Passes | Even the finite error bound holds for every pair of cuts. |

For the last row let $w(s,t)=w_s(t-s)$ and write $\rho=H-r>0$,
$\tau=H-t$. Then

$$
 w(s,t)-w(s,r)w(r,t)
 =k(1-\tau/\rho)(h-\rho w(s,r)).
$$

This lies between zero and $2k(r-s)$. Taking fourth powers
costs a factor of at most four, so the error is at most
$2(r-s)$, within the allowance $3(r-s)$. At $r=H$ the split
has zero error.

**First test.** Can the equation rule out the third row,
including perturbations with the same limiting exponent?
These three rows are scalar prescriptions. None comes with
a velocity field. Use the **same** motion at each cut.
Test what survives if the rescaled readings oscillate between
two sequences of switch dates.

**Challenge on exchange.** A fixed positive fraction leaves a
gap before $H$. When $f(b)=b^\alpha$ and $X(g(H))>0$, test the
prediction

$$
 \limsup_{s\uparrow H}\frac{D_s^{1/4}}{R_s}
 \le\frac{e}{2(1+\alpha/4)}
$$

at a forced miss with successful releases. Change variables to
time left in the weighted impulse. What bound can replace this
one if the force vanishes at $H$ or the full limit fails?

## 3. Can the geometry of the Fourier rows force a faster loss?

The third row of the table predicts a forced discount tending to
$b^4$ at each fixed fraction. Indeed §1.2.5 puts the forced
discount within $3R_s$ of that reading. Try to prove that a
miss would instead force an upper limit of at most $b^{9/2}$
for **every** fixed $0<b<1$, without assuming a profile.

Here is a candidate calculation. At a single forced state put
$a=W_0(u)>0$ and give a random key $L$ probabilities
$|\widehat u(l)|/a$. Let $M$ be an independent copy.
Pair the two orders as in §1.1.4. Reality makes the law symmetric.
Check the constants in

$$
 W_0(B(u,u))\le \tfrac12 a^2\,\mathbb E|L-M|
 \le \tfrac23 a^{3/2}\sqrt{W_2(u)} .
$$

**First test.** For a real projection $Y$ of the key and an
independent copy $Y'$, try comparing with the uniform law on
$[-1,1]$. The proposed scalar bound is
$\mathbb E|Y-Y'|\le\mathbb E Y^2+1/3$.
Integrate the square of the difference of the two distribution
functions to check it. Normalize $\mathbb E|L|^2=1$ before
averaging the projections over the unit sphere. Restore the
scale afterwards. Test a pair of opposite keys and a nearly
uniform spherical shell.

**Challenge on exchange.** Carry the estimate to all rows along
the arc. The proposed differential bound is
$D^+a\le-W_2+(2/3)a^{3/2}\sqrt{W_2}+W_0(g)\le a^3/9+W_0(g)$.
Justify the passage to the infinite sum. Use §1.3.16 to identify
exactly what must diverge at a miss, then compare the remaining
time with the scalar growth time. Check the factor $9/2$ and
return either a proof or the first inequality that fails.

## Rotation

Train each Sol/Luna pair by deriving the discount split of
§1.21.6, then changing a premise. Swap roles for the centered
test of §1.21.7. Start one pair on each numbered question. Give
the next pair the inputs, calculation, exact revision and one
unresolved test before sharing the proposed explanation.

| First assignment | On exchange | What the incoming pair should try |
| --- | --- | --- |
| 1. Cost of a delay | 2. Compatible histories | Keep one force through all cuts. |
| 2. Compatible histories | 3. Fourier geometry | Test the predicted rate without a full limit. |
| 3. Fourier geometry | 1. Cost of a delay | Force contributions into occupied rows and vary the phase. |

Convene the pairs on 2 and 3 as soon as the rate can be compared
with the third row. Keep the pair on 1 working independently
until it can account for a whole list of delays. Save derivations,
failed inequalities and reproducible controls in the local
handoffs. Bring only checked implications into the paper.
