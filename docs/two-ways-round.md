# Two ways round the middle row

In [Which Number Should Dido Send?](https://github.com/Protonk/landfall/blob/0ae637a90ae33828bc557e74b4085e2343cd1427/papers/optimal-recovery/WHICH-NUMBER-SHOULD-DIDO-SEND.md#where-to-put-the-second-peg)
the total of two payments survives a change to the middle mark.
Whether both payments passed their separate tests depends on
where the second test began. Here is a question about three rows
of one unforced motion. Keep the same middle row in both products.
How close can the two remaining alternatives get, and what would
each have required at an earlier date?

At a fixed date we let the row index $n$ increase. We do not
advance the motion while changing the three rows in the comparison.

## The two alternatives

Take the shear and the rotated complex coefficients of
[the calculation with a positive past](positive-past.md).
Fix $K\ne0$, $D(t)=D(0)e^{-t}$ with $D(0)\ne0$, launch at $0$
and compare at $T>0$. On the full line $j\in\mathbb Z$,
$$
 a_j'=-(K^2+j^2)a_j+D(a_{j-1}-a_{j+1}).
$$
Regard a complex number as a real vector in the plane, with
$x\cdot y=\Re(\bar x y)$ and $[x,y]=\Im(\bar x y)$.
Keep just five numbers at $T$,
$$
 |a_n|^2,\quad |a_{n+1}|^2,\quad |a_{n+2}|^2,\quad
 a_n\cdot a_{n+1},\quad a_{n+1}\cdot a_{n+2}.
$$
The last two give the neighboring transfers at known shear.
They also fix the first derivative of the middle squared length.

When both consecutive areas are nonzero, the five numbers give
exactly two triples up to a common orthogonal map. Fix the first
two vectors using their lengths and product. The third has a
known projection on the second and a known length. Reflecting
the third across the real span of the second interchanges the
two answers.

The sign of $[a_n,a_{n+1}][a_{n+1},a_{n+2}]$ distinguishes
them. It is unchanged by a common reflection. Another number
that distinguishes them is the cosine between the outside vectors,
$$
                       \frac{a_n\cdot a_{n+2}}{|a_n||a_{n+2}|}.
$$
Write $g_n$ for the absolute difference of the two cosines.

## Give the alternatives the same duration

On the rotated line use the launch norm
$$
           \|a(0)\|_H^2=\sum_{j\in\mathbb Z}
                    (1+K^2+j^2)^3 |a_j(0)|^2 .
$$
We count this one longitudinal line. Its conjugate is supplied
by reality. Fix an actual launch in $H$ whose entries span the
real plane. For example put $1,i$ at rows $0,1$ and zero elsewhere.

Let $C_n$ be the least $H$ norm of any launch at $0$ giving the
reflected triple at $T$, for the same shear. Only these three
entries at $T$ are prescribed. Everything outside them is free.

**Claim.** Except at a discrete set of positive dates $T$, both
triples can occur for all sufficiently large $n$, and there are
constants $\gamma,\kappa>0$ such that
$$
              n^4g_n\longrightarrow\gamma,\qquad
              C_n/n^2\longrightarrow\kappa.                 \tag{1}
$$
The original launch of course works for its own triple at every $n$.
Thus a fixed bound admitting that launch eventually excludes the
other answer, even as the two cosines approach one another.
In fact $C_n^2 g_n\to\kappa^2\gamma$.

## Three linear measurements of the launch

For $j\ge1$ set
$$
 b_j(t)=e^{K^2t}\frac{j!(j-1)!}{D(t)^j}a_j(t),\qquad
 \mu_j=j(j+1).
$$
We use three facts proved in [What does a positive past put in the
high rows?](positive-past.md). The $b_j$ are uniformly bounded on
a complex disk about any $T>0$, they converge there on smaller
disks to an analytic $F$, and a real launch with identically
zero $F$ on a disk is zero. For plane vectors we continue the
two real coordinates separately. The choice of time origin
multiplies the earlier normalization by one constant.

All the bounds can be made uniform over the unit ball of $H$.
Indeed its entries are bounded by one, the only launch bound
used in the proof on a complex disk. The same proof gives
$b_j=F+O(1/j)$ by summing consecutive differences. On smaller
disks this estimate holds for each fixed derivative by Cauchy's
estimate.

Take two successive differences with their indicated factors,
$$
 G_n=\mu_n(b_n-b_{n+1}),\qquad
 H_n=\mu_{n+1}(G_n-G_{n+1}).
$$
The row equation gives the exact identities
$$
 \begin{aligned}
 G_n&=b'_{n+1}+\frac{D^2}{\mu_{n+1}}b_{n+2},\\
 H_n&=G'_{n+1}+D^2\left(b_{n+2}
                   -\frac{\mu_{n+1}}{\mu_{n+2}}b_{n+3}\right).
 \end{aligned}                                                \tag{2}
$$
For the second line subtract the first line at consecutive
indices. The derivative term is that of the actual difference
$\mu_{n+1}(b_{n+1}-b_{n+2})$. In particular the linear maps
on launches, evaluated at $T$, satisfy
$$
    \Gamma_n=(b_n,G_n,H_n)\longrightarrow
    \Gamma=(F,F',F'')\quad\text{in operator norm}.              \tag{3}
$$

We need $\Gamma$ onto. Take three independent real polynomial
launches. Their three analytic functions $F$ are independent by
the zero-germ result above. Their Wronskian is not identically
zero. Indeed by eliminating leading terms choose a basis with
three distinct Taylor orders at an interior point. The leading
determinant is the product of their nonzero leading coefficients
times the Vandermonde determinant of the orders. Thus away from
isolated dates the three launches suffice for arbitrary scalar
values of $(F,F',F'')$. Use the same launches in each real
component to obtain all six coordinates.

For the fixed launch in the claim the two real component
sequences are independent as well. The same argument with two
functions shows $[F,F']\ne0$ away from another discrete set.
Fix a date outside both exceptional sets. By (3) the maps
$\Gamma_n$ are onto for all sufficiently large $n$.

## Put the last row on the other side

Use the actual launch to evaluate the vectors below at $T$.
Let $R_n$ be reflection in the span of $b_{n+1}$ and $R_F$
reflection in the span of $F$. Thus $R_n\to R_F$. Normalizing
the rows by real factors does not change the reflection. It
does not change the outside cosine either since the two outside
factors have the same sign.

Both consecutive areas are nonzero for large $n$ since
$\mu_n[b_n,b_{n+1}]=-[b_n,G_n]\to-[F,F']$. Put
$$
                          V=(I-R_F)F'\ne0.
$$
Then
$$
  \mu_{n+1}(R_n b_{n+2}-b_{n+2})=(I-R_n)G_{n+1}\longrightarrow V .
$$
The change is perpendicular to $b_{n+1}$. Taking its real product
with $b_n$ therefore amounts to taking it with $G_n/\mu_n$.
Consequently
$$
 n^4 g_n\longrightarrow
       \frac{F'\cdot V}{|F|^2}=\frac{2[F,F']^2}{|F|^4}.
$$

For the reflected triple the target of $\Gamma_n$ is exactly
$$
 y_n=\big(b_n,G_n,\mu_{n+1}(G_n-R_nG_{n+1})\big).
$$
The same middle vector enters both $G$'s and is fixed by $R_n$.
In particular $y_n/n^2\to(0,0,V)$. The transformation from the
three normalized row values to the three entries of $\Gamma_n$
is invertible. So solving for this target is precisely the
required interpolation.

For an onto map $L$ from a real Hilbert space to a finite
Euclidean space, $L^*(LL^*)^{-1}y$ solves $Lx=y$ and is
orthogonal to the kernel. Hence it uniquely minimizes the norm.
The Gram inverses for $\Gamma_n$ converge to that for $\Gamma$
by (3). This gives
$$
 \frac{C_n}{n^2}\longrightarrow
      \left\|\Gamma^*(\Gamma\Gamma^*)^{-1}(0,0,V)\right\|_H>0 .
$$
One common orthogonal map on the plane commutes with the motion
and preserves the norm. The minimum therefore applies to the
entire reflected alternative. This proves (1).

## How much of the triple must survive?

Here is a version of Dido's second peg. We can discard the
lengths and products once two tests have used the **same**
middle vector. Keep the shear, index and dates fixed as before.
The middle line means the real span of the middle vector.

Write $(x,y,z)=(b_n,b_{n+1},b_{n+2})$ at $T$. In the normalized
coordinates form just one number
$$
 L_n=\min\{\mu_n\,\mathrm{dist}(x,\mathbb R y),
           \ \mu_{n+1}\,\mathrm{dist}(z,\mathbb R y)\}
$$
when $y\ne0$, and set it to zero otherwise. For the fixed
launch in (1), put $r=|F|$ and $w=|[F,F']|/r$. Then
$L_n\to w>0$ by (3). The two outside vectors are eventually
on opposite sides of the middle line.

**One number.** Among all launches putting the outside vectors
on the same side of their own middle line and giving at least
the original $L_n$, the infimum norm still satisfies
$$
                       \inf\|a(0)\|_H\sim\kappa n^2.           \tag{4}
$$
This leaves both outside lengths and even the middle length
free. The reflection already gives the upper bound with exact
equality of the reported number.

To see the lower bound, rotate or reflect each competitor so
that $y$ points along the first axis and the perpendicular
components of $x,z$ are positive numbers $u,v$. The perpendicular
components of $\Gamma_n$ are then
$$
 \big(u,\ \mu_n u,\ \mu_{n+1}(\mu_n u+\mu_{n+1}v)\big).
$$
The last entry is at least $2\mu_{n+1}L_n$. It is a **sum**
because the same middle line was used twice.

It suffices to consider costs $O(n^2)$. By (3) the last entry
is then $O(n^2)$, forcing $u,v=O(n^{-2})$. After division
by $n^2$ every limit of this perpendicular target is
$(0,0,q)$ with $q\ge2w=|V|$. Apply the same minimum-norm
formula to this scalar component alone. The two components
have identical scalar maps and orthogonal costs, so its
limiting lower bound is already $\kappa$. This proves (4).

**One bit.** Ask only if $L_n\ge 1/n$. The fixed launch
eventually answers yes. At any fixed bound on the earlier norm,
a yes answer eventually forces the outside vectors to be on
opposite sides. Indeed on the same side the last entry above
would be at least $2\mu_{n+1}/n$, whereas (3) bounds it uniformly.
This test needs the normalization and both distances. The
threshold is our choice. Neither angle nor side is sent.

## What if we keep only the middle rate with the three powers?

The actual rate uses both products. Does keeping that rate
preserve the price? It cuts the leading infimum in half.

For each comparison below, retain the three squared lengths.
The middle rate means the derivative of the middle squared
length. Take the infimum of the earlier norm among launches
that meet the listed conditions with the two outside vectors
strictly on the same side of the middle line.

| What else is retained | Infimum as $n$ increases |
| --- | --- |
| Nothing | Bounded above and bounded away from zero |
| Middle rate | $\sim\kappa n^2/2$ |
| Both neighboring products | $\sim\kappa n^2$ |
| Middle rate and outside product | $\sim 2\kappa n^2$ |
| All three products | No such launch |

The neighboring products give (1). Adding the outside product
to both of them distinguishes the two answers outright.

Let $\alpha_0,\beta_0$ be the angles in $[0,\pi]$ of the two
outside vectors with $y$ in normalized coordinates, and put
$p=w/r$. By (3) each angle is asymptotic to $p/n^2$.

If only the lengths matter, give both outside vectors angle
$n^{-5}$ on the same side of the middle line. In axes along
and perpendicular to that line, the axial coordinates change
by $O(n^{-4})$, so their target under $\Gamma_n$ changes by
$O(1)$. The new perpendicular coordinates are $O(n^{-5})$,
giving a bounded target as well. The Gram inverse therefore
gives a bounded launch. A positive lower bound follows from
$|y|\to r$ and the uniform bound on the middle-row map.

For alternative angles $\alpha,\beta$, keeping the three
powers and the middle power derivative requires precisely
$$
 \cos\alpha-\epsilon_n\cos\beta
       =\cos\alpha_0-\epsilon_n\cos\beta_0,\qquad
 \epsilon_n=\frac{D(T)^2|z|}{\mu_n\mu_{n+1}|x|}=O(n^{-4}).
$$
Indeed the middle equation uses the difference of the two
products before normalization. The ratio of the outside
normalizing factors accounts for the small multiplier.

Look again at same-side competitors costing $O(n^2)$. The
perpendicular sum above gives $u,v=O(n^{-2})$. Also
$H_n=O(n^2)$ forces $x+z-2y\to0$ since the lengths are bounded
and $\mu_{n+1}/\mu_n\to1$. All three lengths tend to $r>0$,
so both angles tend to zero and hence are $O(n^{-2})$.
The cosine equation now gives $n^2\alpha\to p$. In the
perpendicular lower bound we therefore retain $\mu_n u\to w$
while $\mu_{n+1}v$ need only be positive. This gives a lower
bound of $\kappa/2$ for the limiting infimum after division
by $n^2$.

Conversely choose any $\beta>0$ with $n^2\beta\to d$ finite
and nonnegative. Solve the cosine equation for $\alpha$.
The adjustment to $\cos\alpha_0$ is $O(n^{-8})$, so this
is possible for all large $n$ and $n^2\alpha\to p$.
Place both outside vectors on the same side. The axial
coordinates differ from the original ones by $O(n^{-4})$
or less. Their target under $\Gamma_n$, divided by $n^2$,
therefore tends to zero. The perpendicular target after the
same division tends to $(0,0,w+rd)$. The minimum norm for
this triple divided by $n^2$ tends to
$\kappa(1+d/p)/2$. Taking $\beta=n^{-3}$ gives the asserted
infimum asymptotic.

We can even keep the **outside product** as well as the three
powers and the middle rate. For $\beta$ between $2p/n^2$
and $4p/n^2$, the solution $\alpha$ varies continuously and
$n^2\alpha\to p$ uniformly. Thus $\beta-\alpha$ crosses
$\alpha_0+\beta_0$. At equality the outside angle is exactly
the original one, though the outside vectors lie on the
same side of the middle line. This construction has $d=3p$.
It changes the two neighboring products separately.

Conversely, at cost $O(n^2)$ the middle rate forces
$n^2\alpha\to p$ as before. The outside product requires
$|\beta-\alpha|=\alpha_0+\beta_0$, forcing $n^2\beta\to3p$
since $\beta\ge0$. The perpendicular lower bound thus uses
$w+3w=4w$ instead of $2w$. It matches the construction at
$2\kappa n^2$ to leading order. This proves the remaining
entry in the table.

## What has been excluded?

For a fixed prior bound and duration the five data eventually
force the sign of the product of the two areas. Each area can
still change sign under a common reflection. The product, which
survives that change, distinguishes the two alternatives.

Without a prior bound every sufficiently remote finite triple
in the claim has both realizations over the same duration.
The rival launch can change with $n$. Nor would a bound alone
do if we allowed the duration to shrink freely. For fixed $n$,
restrict the launch to those three rows. As the launch date
approaches $T$ the map onto their final entries tends to the
identity by continuity on each of three basis inputs. For a
sufficiently short interval its inverse has norm at most two
in the three-row weighted norm. The target norm tends to zero
as $n$ grows because the lengths come from one $H$ state.
Thus even a small fixed positive bound admits the rival if the
duration is allowed to depend on $n$.

For what can be decided without either a specified duration or
a norm bound, using arbitrarily remote comparisons, see
[Which number can the row supply?](one-number.md). These are
hand calculations for the unforced shear.
