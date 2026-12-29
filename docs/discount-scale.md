# A bounded logarithmic scale for changing the prescription

This hand proof concerns the **constant test one** in
[ForcedValue](../APulso/ForcedValue.lean). For a start $a$ and
a prescribed $g$ on $[s,H]$, write $D_g(a;s,H)$ for its value.
When the run $U$ reaches $H$ this is $\exp(-\int_s^H W_0(U)^2)$.
Otherwise the convention is zero. The latter assigns no endpoint
velocity. Assume the regular states and continuous $H^5$ inputs of
[§1.21](../paper/A-PULSO.md#1211-keep-the-date-and-move-the-switch).

For any two starts $a,b$ and prescriptions $g,k$ on the same interval
put $X=W_{-1}$ and

$$
 R=X(a-b)+\int_s^H X(g-k),\qquad
 w_g=D_g(a;s,H)^{1/4},\quad w_k=D_k(b;s,H)^{1/4}.
$$

Then, including failure,

$$
 |w_g-w_k|\le 2R,\qquad
 |L(w_g)-L(w_k)|\le R,\qquad
 L(w)=2\log(1+\sqrt{1-w}).
$$

**Where this stops.** The scale reaches $2\log 2$ at failure.
The positive variation bound below leaves open the question for
a scale diverging at zero. Testing an unforced future specifically
calls for zero as the subsequent input. For example at rest the
fresh unforced reading is one, but a nonzero shear maintained
from rest can give a strictly smaller finite discount.

## One attained reference

Suppose $V$ with input $k$ and start $b$ reaches $H$. Write
$A=W_0(V)$, $p(t)=\exp(-\int_s^t A^2/4)$ and $w=p(H)>0$.
Let $U$ start at $a$ with input $g$. On any attained prefix put
$B=W_0(U)$, $x,y,z=W_{-1},W_0,W_1$ of $U-V$ respectively,
and $r=X(g-k)$. Then for any subinterval $[l,t]$ of the prefix,

$$
 x(t)+\int_l^t z\le x(l)+\int_l^t(Ay+y^2/2+r),
 \qquad y^2\le xz,\quad |B-A|\le y.
$$

Subtract the row equations before taking norms. The proof of
[Release.increment](../APulso/ReleaseGap.lean) then uses the
coefficient difference $g-k$ in place of $g$. On $x\le\theta$
with $0<\theta\le1$, the upper support argument of
[Release.stopped](../APulso/ReleaseBarrier.lean) gives

$$
 p(t)x(t)e^{-x(t)/2}
 \le x(s)e^{-x(s)/2}+\int_s^t p r\le R.
$$

Indeed the scalar inequality behind that argument is
$(1-x/2)(Ay+y^2/2-z+r)\le A^2x/4+(1-x/2)r$.
Keep the initial term when integrating. The current Lean theorems
specialize to zero reference input and, for the barrier, equal starts.

Suppose $R<\theta e^{-\theta/2}w$. The initial gap is below
$\theta$ and the bound excludes first contact on every attained
prefix. Write $c=1-\theta/2$. Integrate on any such prefix from $s$,

$$
 M=\int A^2x,\qquad Y=\int Ay,\qquad Z=\int z.
$$

Since $(1/p)'=A^2/(4p)$, we have

$$
 M\le 4 e^{\theta/2}R(1/w-1),\qquad
 cZ\le R+Y,\qquad Y^2\le MZ.
$$

The last step is Cauchy–Schwarz with $y\le\sqrt{xz}$.
Thus $2Y\le M/c+cZ$, giving $Y\le M/c+R$, $Z\le M/c^2+2R/c$.
Consequently

$$
 \int(B^2-A^2)\le2Y+\theta Z
 \le 2M/c^2+(2+2\theta/c)R.
$$

This bounds $\int B^2$ uniformly on *all* attained prefixes.
[Continuation](../APulso/Continuation.lean) now gives attainment
of $H$ by $U$. At $H$ use $1-e^{-v}\le v$ to obtain

$$
 w-w_g\le\frac{w}{4}(2Y+\theta Z)\le C_\theta R,\qquad
 C_\theta=\max\{2e^{\theta/2}/c^2,(1+\theta/c)/2\}.
$$

The same prefix calculation for any fixed $0<\theta<2$ also
works. In particular if $U$ fails, letting $\theta$ increase
to two gives $2w/e\le R$.

## Remove the smallness condition

Start from the larger fourth root $w$, unless both vanish.
If $w-C_\theta R\le0$ the lower bound on the other root is
automatic. Otherwise join both the starts and the prescriptions
by linear interpolation. Subdivide this segment into $n$ equal
pieces with

$$
 R/n<\theta e^{-\theta/2}(w-C_\theta R).
$$

Each step now meets the smallness condition. Induction gives
attainment and a lower bound $w-C_\theta Rj/n$ at subdivision
point $j$. Let $\theta$ decrease to zero. This proves the
$2R$ bound, including the case when one run failed. The fourth
root along the unit interpolation segment is therefore Lipschitz.

## Keep the square root

For a small step with discrepancy $\delta>0$ from any attained
reference on this segment, put $K=4e^{\theta/2}(1/w-1)$.
Keeping the quadratic inequality $Y^2\le MZ$ gives

$$
 Y/\delta\le (K+\sqrt{K^2+4cK})/(2c),\qquad
 Z/\delta\le (1+Y/\delta)/c .
$$

At an interior differentiability point of the fourth root with
$0<w<1$, take steps of parameter length $|h|$ in the direction
of decrease, so $\delta=R|h|$. The case $R=0$ is settled already.
Bound the decrease by $w(2Y+\theta Z)/4$, divide by $|h|$,
let $h\to0$ and then $\theta\downarrow0$. This gives

$$
 |dw/d\lambda|\le\big[(1-w)+\sqrt{1-w}\big]R.
$$

The derivative of $L$ is the negative reciprocal of the bracket.
Clip $w$ to $[\epsilon,1-\epsilon]$ first. The composition is
Lipschitz, with derivative zero almost everywhere on the clipped
parts, including the two level sets, and magnitude at most $R$
elsewhere. Integrate along the unit segment and let $\epsilon$
decrease to zero.

## Moving the switch along one motion

Suppose $u$ under $g$ reaches $b<H$. Use one fixed prescription $k$
on the original interval. At each $s\le b$ put
$J(s)=L(D_k(u(s);s,H)^{1/4})$. For every list
$s_0<\cdots<s_m=b$ of attained dates,

$$
 \sum_i [J(s_{i+1})-J(s_i)]_+ \le \int_{s_0}^b X(g-k).
$$

Refine the list. On a fine cell $[s,r]$ let $p_i$ be the fourth
root of the actual $g$ discount and $R_i=\int_s^r X(g-k)$.
For fixed $\theta$, uniformly $p_i\to1$ and $R_i\to0$ with the
mesh. The prefix bound with $u$ as reference gives a $k$ path
from $u(s)$ to some $v$ at $r$ with
$X(v-u(r))\le e^{\theta/2}R_i/p_i$.

Restarting at $v$ drops the first discount factor, so its remaining
fourth root is at least the one from $s$. Since $L$ decreases,
$J(r)-J(s)$ is bounded above by the change of $L$ between the
two starts $v,u(r)$ with the **same** $k$ on $[r,H]$. This is
at most $X(v-u(r))$ even on failure. Positive variation can only
increase under refinement. Sum and send the mesh to zero, then
$\theta$ to zero. This also bounds the upper limit of the finer
delayed-switch charges of §1.21.6 along suitably chosen refinements.

The prescription on each suffix must agree pointwise with the one
used before the split. For example start at rest, with $g=0$.
Let $k$ vanish on $[0,1]$ and add a positive shear inside $(1,2)$.
Restarting $k$ at its own zero on each unit interval gives two
discounts of one. The uninterrupted two-unit discount is smaller.
No discrepancy on the first unit could account for this change.
