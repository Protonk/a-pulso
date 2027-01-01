# Two assignments on the same eight rows

Can we recover the gross work of [§1.16.2](../paper/A-PULSO.md#1162-compare-three-totals)
from the work of each pair of inputs taken together?

Take the second launch of §1.16.1. At each of the two adjacent
steps along the vertical rows, the sender gives 128, the recipient
gets 128 and the shear transports one into the other. Include the
conjugates. The four transfers give 512. We will count 2,048
on exactly the same field, preserving each combined input.

[Kraichnan, pp. 514–515](https://courses.physics.ucsd.edu/2017/Winter/physics216/Kraichnan-First%20DIA_W17.pdf#page=18)
already distinguishes two questions. How much passes between two
particular modes? What is the mean transport across a wavenumber
cutoff? The latter can be determined despite ambiguity in the former.
Here we can draw a cut around any finite set and ask the question at
a single date.

## Fix the sign first

Use the triad $k+p+h=0$ with $k=-q$ and $h=q-p$. The kinetic
transfer of [Dar, Verma and Eswaran, (2.7) and (2.11)](https://arxiv.org/pdf/nlin/0109004#page=3)
from $p$ to $q$ is
$$
 A_{qp}=\Im\big((p\cdot u_h)(u_p\cdot u_k)\big).
$$
The dots are bilinear. Indeed $-k\cdot u_h=p\cdot u_h$ and
$u_k=\overline{u_q}$. This is the real work of the ordered
product in §1.16.2. In §1.41.1 we use $J_{pq}=2A_{qp}$,
putting the sender first and counting a change of square.

Dar, Verma and Eswaran already describe a circulation around
the triad [after (2.16)](https://arxiv.org/pdf/nlin/0109004#page=3).
It leaves the two orders taken together unchanged. For an explicit
family see [Plunian, Stepanov and Verma, (3.11) and (3.15)](https://arxiv.org/pdf/2004.10107#page=8).
Write $[a,b,c]=a\cdot(b\times c)$ and $\omega_j=i j\times u_j$.
Add to $A_{qp}$ the quantity
$$
 \alpha\Re\big([u_k,u_p,\omega_h]+[u_k,\omega_p,u_h]
                          +[\omega_k,u_p,u_h]\big).
$$
Exchanging $p,h$ reverses the sign. So does exchanging the
receiving and sending indices, since this exchanges the first
two slots and conjugates all three. Thus the assignment is
still antisymmetric, and the combined work at each output
is unchanged.

On a forward link the vertical velocities are parallel.
The first triple product vanishes. Expanding the other two
with the vector triple product gives $-2\alpha A_{qp}$
for the correction. At $\alpha=-1/2$ we have doubled the
original edge. The opposite order contributes $-128$ at
the receiver. By antisymmetry and the combined balance at the
sender, the other two legs each carry 128 round the triangle.

| Assignment | Gross $\mathcal T$ | Net losses $F$ | $\Theta$ | Work $J$ from row 2 to row 1, one sign |
|---|---:|---:|---:|---:|
| $\alpha=0$ | 512 | 256 | 256 | −256 |
| $\alpha=-1/2$ | 2,048 | 256 | 1,792 | −512 |

In the [lab checkout](../paper/README.md#older-calculations), run
`python3 examples/triads.py` to [check all eight signed keys](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/triads.py).
It compares the two sums at every pair and every row.
The velocity and its equation are unchanged throughout.

The weights of the two input orders in $r_q$ agree. Hence
$\rho$ stays fixed. See [combined_inputs](../APulso/DonorSplit.lean)
and [direct_of_uncovered](../APulso/LateDonors.lean). This is
why §1.16.5 asks first about $Y\rho$. Integrability of
$Y\Theta$ for the original product is a sufficient test.

## How far can we follow a transfer?

Full signed cuts (125) and all the scores in §1.42 use only
the net work. The destination list in §1.41.5 needs more.
The particular edge bound used in (128) fails already on
the doubled link from 0 to 1.

For each fixed $\alpha$ we can repair the estimate. The
correction to $A_{qp}$ is bounded in magnitude by
$$
 |\alpha|(|q|+|p|+|q-p|)x_qx_px_{q-p}
 \le 2|\alpha|(|p|+|q-p|)x_qx_px_{q-p}.
$$
Cauchy–Schwarz on either derivative slot costs the same
$\sqrt{I_q}$ on summing the selected sources. Indeed after
extending the sum of squares to all sources we can exchange
$p$ with $q-p$. Thus (128) holds with an extra factor
$1+4|\alpha|$. The tail still tends to zero for fixed
$\alpha$. Preserving the combined work alone would supply
no such estimate.

## Which time weights can we use?

[Cheskidov and Luo, Lemma 4.3](https://arxiv.org/pdf/1910.04204v2#page=10)
rule out anomalous work for dyadic filters in their solution class
when, for example, $g\in L^1_tL^2_x$. The same bound on $g$ suffices
for the force term in (127) along any increasing exhaustion.
Indeed, when $E\le M$ we have
$$
 2\sum_p|\operatorname{Re}\langle u_p,g_p\rangle|
 \le 2\sqrt M\|g\|_0 .
$$
What happens if we weight the nonlinear work by a function of time?

Fix an attained $r$. Put $H_F(y)=\int_y^T\Phi_F$. By (127)
the primitives are uniformly bounded and by (126) tend to
$D$ at each $y<T$. For every absolutely continuous $\varphi$,
$$
 \int_r^T\varphi\,\Phi_F
 =\varphi(r)H_F(r)+\int_r^T\varphi' H_F
 \longrightarrow D\varphi(T).
$$
Apply dominated convergence along increasing exhaustions.
If the limit by inclusion failed, we could choose successive
counterexamples containing the previous set and the next cube.

**If $D>0$, some continuous test fails even on a nested
exhaustion.** Give a finite base $F_0$ and $0<\epsilon<D/2$.
Choose $N$ successive dates $t_j$ approaching $T$ and disjoint
finite blocks $B_j$ outside the base with
$\sum_{p\notin B_j}|d_p(t_j)|<\epsilon$. At each step go late
enough for the base and earlier blocks to cost less than
$\epsilon/2$, using the single-row limits. Then use absolute
summability at that date for the rest.

Add just the odd blocks to the base to obtain $F$.
Since $\sum_p d_p(t_j)=D$, the values $H_F(t_j)$ alternate
within $\epsilon$ of $D$ and zero. Thus
$\int_r^T|\Phi_F|\ge(N-1)(D-2\epsilon)$.
Repeat with growing $N$, including each previous set and
a growing cube in the new base. The integration functionals
on $C[r,T]$ have unbounded norms. The uniform boundedness
theorem gives one continuous test with unbounded readings.
This argument chooses the sets. It leaves open what happens
along the cubes themselves.
