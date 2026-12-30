# Can the same coefficient serve all four triangles?

The question in [One shared row](one-shared-row.md) requires a
single list of Fourier coefficients serving many comparisons. Here
is a small test of what can be lost if we find compatible coefficients
separately.

At one date take a real divergence-free Fourier field $v$. Another
field $w$ is proposed by giving every real directional power
$|e\cdot w_k|^2$ at every label. These powers come from an actual
field and give the same length at each label as $v$. Can we realize
them while retaining the ordered transfers of $v$?

In the example below **any three of four triangles admit a single
such field**, with all three cyclic readings on each. But taking
just one specified reading on each of the four triangles already
makes a common field impossible.

## What a phase has to do twice

Let
$$
 a=(0,0,4),\qquad d=(1,0,0),\qquad
 b_x=(x,1,-2),\quad c_x=(-x,-1,-2),\qquad x=2,3 .
$$
Add the negatives by conjugation. Inspecting the heights and
the unit step $d$ gives just four triangles up to order and
simultaneous negation,
$$
 (a,b_2,c_2),\quad(a,b_3,c_3),\quad
 (b_2,d,-b_3),\quad(c_2,-d,-c_3).
$$
At $i+j+k=0$ take the imaginary part of the complex product
$$
                 (j\cdot v_i)(v_j\cdot v_k)
$$
and its two cyclic orders, with bilinear dots. The other orders
follow by transversality. In every order, multiplying the three
coefficients by phases multiplies the complex product by the
same total phase.

Write $A,D,B_x,C_x$ for unit multipliers at the six labels.
At the negative labels use their inverses. The multipliers on
the four triangles are therefore
$$
 u_1=AB_2 C_2,\quad u_2=AB_3 C_3,\quad
 u_3=B_2 D/B_3,\quad u_4=C_2/(D C_3).
$$
In particular
$$
                         u_1=u_2u_3u_4 .                      \tag{1}
$$
Conversely, given (1), choose $A,D,B_3$ freely. Take
$C_3=u_2/(AB_3)$, $B_2=u_3 B_3/D$ and $C_2=u_4 D C_3$.
Thus **any three** demands on total phases are possible.
The fourth is then fixed, even though three individual phases
are still free.

This cancellation has the same form as the removal of shared
station phases in
[Jennison's interferometer, pp. 277–278](https://doi.org/10.1093/mnras/118.3.276).
For an experiment varying the way a phase error enters different
products see [Thyagarajan and Carilli, Fig. 5](https://arxiv.org/pdf/2012.05254#page=10).
Here the identity comes directly from using one coefficient for each
label and its conjugate at the negative label. It survives a change
of the phase representatives, which itself contributes four factors
obeying (1).

## The four numbers

Put $N_x=(-1,x,0)$. Define the first field by
$$
 v_a=(1,-2i,0),\qquad v_d=(0,1,0),\qquad
 v_{b_2}=v_{c_2}=iN_2,\quad v_{b_3}=v_{c_3}=N_3 .
$$
For the proposed powers use the representatives
$$
 w_a=(2,-i,0),\qquad w_d=v_d,\qquad w_{b_x}=w_{c_x}=N_x .
$$
Set all other rows outside these labels and their negatives
to zero in both fields. Transversality holds throughout.

What else gives exactly the proposed powers? For a complex
vector $z$, let $Z$ have real columns $\Re z,\Im z$. The powers
give the entire matrix $ZZ^{\mathsf T}$ by polarization. This is
the Gram matrix of the rows of $Z$. An alternative set of rows
therefore differs by a common orthogonal map of the real plane,
so the vector is a phase times $z$ or $\bar z$. For the real
representatives the phase suffices. At $a$ allow either sign
of $i$, the same sign at both occurrences.

The products are particularly short because $N_x$ is perpendicular
to $a,b_x,c_x$. Directly in the triangle order above we get

| Triangle | Required imaginary parts from $v$ | Complex products before multiplying by $u_j$ |
|---|---|---|
| 1 | $(10,0,0)$ | $(5(4\pm i),0,0)$ |
| 2 | $(-20,0,0)$ | $(10(6\pm i),0,0)$ |
| 3 | $(-3,-7,2)$ | $(-3,-7,2)$ |
| 4 | $(3,7,-2)$ | $(3,7,-2)$ |

Each row of the table can be met. In the first two rows the
required nonzero imaginary parts have magnitudes strictly below
$5\sqrt{17}$ and $10\sqrt{37}$ respectively. In the last two use
$i$. So any three triangles can be met together, even if we fix
one of the two signs in advance.

Now retain just $10,-20,-7,7$. The last two force $u_3=u_4=i$.
Equation (1) gives $u_1=-u_2$, leaving
$$
       \Im[u_2(4\pm i)]=\Im[u_2(6\pm i)]=-2 .
$$
Subtract. Then $\Im u_2=0$. A real unit gives only $1$ or $-1$
in either expression. This rules out the proposed powers.

The four selected readings alone also give examples with four
distinct complex lines $v_k,\bar v_k,w_k,\bar w_k$ at each
occupied label. First move the two factors $i$ in $v$ through a
small common angle. Now each selected magnitude is strictly
below the magnitude available at its triangle. Joint impossibility
persists, since a sequence of solutions approaching the original
data would give a solution there by compactness of the phases and
finiteness of the conjugation choices. Both strict feasibility
separately and impossibility together persist under further small
perturbations of both fields on the transverse length spheres.
Choose the six pairs independently away from line coincidences.
This perturbation argument concerns the four selected readings
only.

## Which equality did we use?

The powers alone are consistent. The transfers alone are consistent.
Even a different reconstruction for each choice of three triangles
would pass every one of those checks. The missing condition is on
the *occurrences* of a label. Cancelling $D$ in (1) is legitimate
because the two appearances are conjugate uses of one coefficient.
There is no corresponding right to cancel phases obtained in two
separate reconstructions.

Compare the requirement to match a carried spoke at the same
endpoint in [Widdershins](https://github.com/Protonk/widdershins/blob/main/notes/closed-diagrams.md#one-inner-vertex-one-free-value).
For a shared product that keeps occurring on an actual unforced
motion see [One more diagonal](one-more-diagonal.md). The four
triangles here concern a single date and a sparse set of labels.
They give no obstruction to continuing the motion itself.
