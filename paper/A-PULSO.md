# A pulso: What if we turned the force off?

Adam (adam@adampunk.com)

**Abstract.** TBD

> “Back and forth. Back and forth. Tidal wave!”\
> \- Calvin, experimenting on boundary conditions.\
> Bill Watterson, *Calvin and Hobbes*. October 7th, 1986

## 1. The question at a clock

Stop the film at a frame in which the water is still. If we leave it alone from here on, it will stay still. Wind back a little. Give the water one push, let everything that was going to act on it act on it again, and stop at the same frame. What will the water do if we leave it alone **now**?

We can answer the first question with a photograph of the velocity. We shall find out how much of the film the second question can require.

Fix a time $H\geq0$. Our prescription for the force uses the clock. We can play it twice, even when the second velocity differs from the first. For each run we first ask **did it reach $H$?** If so we can ask **would the unforced flow from there last forever?** A single real number at the attained state will answer the second question. Its size can distinguish two flows even when both answers are yes.

### The velocity and the two clocks

Work on $(\mathbb R/2\pi\mathbb Z)^3$ with normalized volume and viscosity one. A state is a real, mean-zero, divergence-free velocity of class $H^5$. In the expansion $u(\xi)=\sum_k\widehat u(k)e^{ik\cdot\xi}$ the coefficients at opposite keys are complex conjugates and $k\cdot\widehat u(k)=0$. Count both members of each pair. Use Euclidean length for keys and coefficients. Write
$$
 \|u\|_s^2=\sum_{k\ne0}|k|^{2s}|\widehat u(k)|^2,\qquad
 W_j(u)=\sum_{k\ne0}|k|^j|\widehat u(k)|.
$$
Thus $\|u\|_0$ is the root mean square speed. The mass $W_0$ adds lengths before squaring. Let $\Pi$ project each nonzero row orthogonally onto $k^\perp$, dropping the mean. With projected force $f$ the equation is
$$
 u'=\Delta u+B(u,u)+f,\qquad B(u,v)=-\Pi[(u\cdot\nabla)v].
$$
An **arc** on $[s,t]$ takes state values, is continuous there in $\|\cdot\|_3$, and satisfies this equation in every row by right derivatives on $[s,t)$. We can therefore join arcs that meet. A jump requires us to specify two states at the join.

Use $t$ for the clock on the film. From a state $a$ let $S_h a$ be its unforced evolution for elapsed time $h$. This second clock starts at zero every time we pose the question. Write $T_a$ for the maximal unforced lifetime. The attained times are $0\leq h<T_a$. Put
$$
 \begin{aligned}
 A_u(s,t)&=\int_s^t W_0(u(r))^2\,dr,&
 q_u(s,t)&=\exp[-A_u(s,t)],\\
 I_a(h)&=A_{S_\cdot a}(0,h),&
 G(a)&=\inf_{0\leq h<T_a}\exp[-I_a(h)].
 \end{aligned}
$$
Call $A$ the **action** and $q$ the **discount**. Actions add across successive pieces and discounts multiply. At an attained clock $t$ the **fresh reading** is $G(u(t))$. Starting the account at zero, the **discounted reading** is
$$
 Q(t)=q_u(0,t)G(u(t)).
$$
On a path with jumps sum the actions of the pieces and keep the two fresh readings at a jump separate. A missing endpoint has no reading. When estimating answers we shall sometimes extend a discounted test by zero on failure. We shall always retain the attainment question.

### What we take from the unforced theory

We use Toromi's *A two-sided certificate for a Navier–Stokes lifetime observable*\
[at revision `21497d2c5f175259ac7baea1776362e619e45592`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/paper/lifetime-observable.rst).
Here are the facts we need and the form of the comparison argument that will travel with us.

The maximal strong flow is unique and restarts from its full state at each attained time. It obeys the energy identity
$$
 \|S_h a\|_0^2+2\int_0^h\|S_r a\|_1^2\,dr=\|a\|_0^2
$$
and $\|S_h a\|_3\le e^{32 I_a(h)}\|a\|_3$. Bounded action excludes finite breakdown. The lifetime and restart laws are
$$
 \begin{aligned}
 0\le G(a)\le 1,\qquad &G(a)>0\ \Longleftrightarrow\ T_a=\infty,\\
 G(a)&=e^{-I_a(h)}G(S_h a)\qquad (0\le h<T_a).
 \end{aligned}
$$
In particular the discount tends to zero at a finite maximal endpoint. At rest $G(0)=1$. Any nonzero state has positive $W_0$ on a short interval by continuity, so its reading is strictly below one.

For a reference arc $V$ on $[0,h]$ write $\rho=V'-\Delta V-B(V,V)$ row by row. Let a continuous nonnegative $r$ majorize every finite partial sum in $W_{-1}(\rho)$ on $[0,h)$. The price includes frequencies missing from $V$. With $p(t)=q_V(0,t)$ the comparison laws are
$$
 \begin{aligned}
 |G(a)-G(b)|&\le 3W_{-1}(a-b),\\
 |G(a)-p(h)G(V(h))|&\le 3W_{-1}(a-V(0))+3\int_0^h p(t)r(t)\,dt.
 \end{aligned}
$$
Only the reference needs to reach $h$ in the second inequality. At a join where we change the next reference state, the first inequality charges three times the size of the change in $W_{-1}$, multiplied by the discount up to that join.

### What pays for the comparison

We give the local estimate in some detail because we shall change both the terminal question and the force. Toromi's lattice bound $\sum_{k\ne0}|k|^{-4}\le2519/150$ and Cauchy–Schwarz give $W_j(u)\le5\|u\|_{j+2}$ whenever the right side is finite. In particular $W_{-1},W_0,W_1$ are continuous on arcs and $W_0^2\le W_{-1}W_1$. The heat operator $e^{t\Delta}$ multiplies row $k$ by $e^{-t|k|^2}$. It contracts each of these norms and gains one Sobolev derivative at cost at most $t^{-1/2}$ for $t>0$, by bounding $\sqrt t\,|k|e^{-t|k|^2}$ by one.

In row $k=l+m$ we can replace $m\cdot\widehat u(l)$ by $k\cdot\widehat u(l)$. Hence $W_{-1}(B(u,v))\le W_0(u)W_0(v)$. There is a useful saving when we take both orders together. Split the two input vectors into components parallel and perpendicular to $k$. After projection and division by $|k|$ the two terms have total length bounded by
$$
 |u_\parallel||v_\perp|+|v_\parallel||u_\perp|\le |u||v|.
$$
Here the letters on the right denote the individual input vectors. Sum over the pairs. In particular
$$
 \begin{aligned}
 W_{-1}(B(u,v)+B(v,u))&\le W_0(u)W_0(v),\\
 W_{-1}(B(u+w,u+w)-B(u,u))&\le W_0(u)W_0(w)+\tfrac12W_0(w)^2.
 \end{aligned}
$$

Suppose two arcs $U,V$ are defined on a common interval starting at zero. Their forces may share any common part. Let $r$ bound the remaining difference as above. Write
$$
 x=W_{-1}(U-V),\quad y=W_0(U-V),\quad z=W_1(U-V),\quad a=W_0(V).
$$
For all $s\le t$ in the interval,
$$
 x(t)+\int_s^t z\le x(s)+\int_s^t (ay+y^2/2+r).
$$
Indeed the heat term contributes $-|k|^2$ times each coefficient length to its right derivative. At a zero coefficient the derivative of the length from the right is the length of the derivative. Apply the preceding bounds to a finite sum, integrate its upper derivative inequality and increase the finite sets to all rows. The continuous masses dominate the integrals. This argument uses only the row equations for the difference.

Let $q(t)=q_U(0,t)$ and $p(t)=q_V(0,t)$. While $x\le1/3$ throughout $[0,t]$, Toromi's stopped comparison gives
$$
 |p(t)-q(t)|+3p(t)x(t)
 \le 3x(0)+3\int_0^t p r. \tag{1}
$$
To see the constant, put $D=|p-q|$. Its upper right derivative is at most $p(2ay+y^2)$ by the equations for the weights and $|W_0(U)-a|\le y$. The increment inequality for $x$ gives an upper right derivative bound for $D+3px$ of
$$
 p(-3z+5ay+\tfrac52 y^2-3a^2x+3r)\le p(-z/12+3r),
$$
since $5ay\le3a^2x+25z/12$ and $y^2\le xz\le z/3$. Integrating proves (1). For clarity, a continuous function with upper right derivative bounded by a continuous $g$ increases by at most the integral of $g$. Subtract that primitive and an arbitrarily small positive linear slope. The result decreases immediately to the right of each clock before the endpoint, so its minimum on any closed subinterval occurs at the right endpoint. Now let the slope decrease to zero.

For a single unforced flow put $X=W_{-1}$ and $Z=W_1$. Comparison with rest before discounting gives
$$
 X(t)+\int_s^t Z\le X(s)+\tfrac12\int_s^t W_0^2.
$$
If $X(0)=b\le1/3$, then up to first contact with one we have $X(t)+\frac12\int_0^t Z\le b$. This excludes contact, bounds the integral of $Z$ by $2b$ and gives $I(t)\le2b^2$ since $W_0^2\le bZ$. These estimates on attained prefixes imply globality and $1-G\le2b^2$. The same argument starting at any later time gives monotonicity of $X$.

### A calibration

A single pair of opposite keys $\pm k$ has zero self-transport. Both polarizations are perpendicular to $k$. The solution simply decays by $e^{-|k|^2h}$. Thus for a field $b$ supported on this pair,
$$
 I_b(h)=\frac{W_0(b)^2}{2|k|^2}(1-e^{-2|k|^2h}),\qquad
 G(b)=e^{-W_{-1}(b)^2/2}.
$$
For a cosine with real vector amplitude $c$ the sum of the two coefficient lengths is $|c|$. The same is true for a sine. The formula for $G$ also covers a combination of polarizations on the same pair.

## 2. A coast and a kick

There are two instructions. To **coast** for $h\ge0$ from $u$, check $h<T_u$, move to $S_h u$ and add $I_u(h)$ to the action. To **kick** by a state $d$, add it to $u$ at the current clock and leave the action unchanged. A list is a prescription. A history is a list that has actually run from its initial state. A cut records a position in the list, even if several instructions share a clock.

### A balance and a guarantee

Start at $a$ with zero action. End at $b$ with action $A$ and discount $p=e^{-A}$. At kick $i$ call the two states $u_i^-,u_i^+$, the increment $d_i$ and the discount $p_i$. It includes every coast up to the kick. Write $\Delta_i=p_i(G(u_i^+)-G(u_i^-))$. Then
$$
 \begin{aligned}
 pG(b)-G(a)&=\sum_i\Delta_i,\\
 |pG(b)-G(a)|&\le\sum_i|\Delta_i|\le C,\qquad
 C=3\sum_i p_i W_{-1}(d_i).
 \end{aligned}
$$
Indeed the fresh reading grows by the reciprocal of the new discount factor on a coast, by restart. Thus $Q$ stays constant there. Telescope over the kicks and apply the Lipschitz estimate. A kick and its immediate inverse cancel in the signed sum. The price charges for both.

If $m=G(a)-C>0$, then $pG(b)\ge m$ and the entire unforced future from $b$ is available. For **every** $\sigma\ge0$,
$$
 m\le pG(b)\le e^{-A-I_b(\sigma)},\qquad A+I_b(\sigma)\le-\log m.
$$
This pays for the action already spent as well. There is a useful advance guarantee. If $3\sum_i W_{-1}(d_i)<G(a)$, every prescribed finite list with those kicks and nonnegative coast lengths runs to completion. Each attained prefix has paid at most this sum with the factor three, since its discounts are at most one. So at any stage a next coast is available by the preceding bound. Induction starts with the empty prefix.

### Restore the photograph

Let $a=e_y\cos x$, where $e_y$ is the unit vector in the second coordinate direction. Its fresh reading is $e^{-1/2}$. Coast for $h>0$. The amplitude is now $e^{-h}$ and the discount is
$$
 p=\exp[-(1-e^{-2h})/2].
$$
Add $(1-e^{-h})a$. The photograph is exactly the initial one. The new account reads $p e^{-1/2}$. In particular
$$
 0<(1-p)e^{-1/2}\le3p(1-e^{-h}).
$$
We can see both readings in one return. Fresh $G$ has come back. Discounted $Q$ has lost the amount on the left.

### Testing at the far end of a coast

Call a test $\phi$ **stable** if it takes values in $[0,1]$ and
$|\phi(a)-\phi(b)|\le3W_{-1}(a-b)$. Both $G$ and the constant one qualify. For $h\ge0$ define
$$
 K_h\phi(a)=
 \begin{cases}
 e^{-I_a(h)}\phi(S_h a),&h<T_a,\\
 0,&h\ge T_a .
 \end{cases}
$$
Take $V,p,r$ as in Section 1 on $[0,h]$ and start a true coast at $a$. Put $x(t)=W_{-1}(S_t a-V(t))$ where defined and $q(t)=e^{-I_a(t)}$. Define the price
$$
 E=3x(0)+3\int_0^h p r.
$$
The following is the reason we can use a comparison path to build the very next piece of a history.
$$
 E<p(h)\quad\Longrightarrow\quad
 h<T_a,\qquad |q(h)-p(h)|+3p(h)x(h)\le E. \tag{2}
$$
Indeed $x(0)<1/3$. At a first contact with $1/3$ on the common interval, the left side of (1) would be at least the reference discount there, hence at least $p(h)$. Its right side is at most $E$. So (1) holds throughout the common interval and $q\ge p(h)-E>0$. Failure at or before $h$ would force $q$ to tend to zero. This proves (2).

**Residual comparison with a terminal test.** Without any smallness condition,
$$
 |K_h\phi(a)-p(h)\phi(V(h))|\le E. \tag{3}
$$
At a first contact with $1/3$, (1) bounds *both* current weights by $E$, since $|p-q|+p\ge\max(p,q)$. The same is true at the start if $x(0)\ge1/3$. Subsequent answers lie between zero and those weights. With no contact and a missing endpoint, pass to the limit at failure in (1) to obtain $p(h)\le E$. Otherwise both fields arrive and the left side of (3) is at most $|q(h)-p(h)|+3p(h)x(h)$, by adding and subtracting $p(h)\phi(S_h a)$.

It follows that $K_h\phi$ is itself stable. Compare with the coast from the other input if it arrives, interchanging the inputs as needed. Two failures give equal extended values. A common kick preserves stability by translation. Thus for **any** common remaining list $C$, its discounted reply $J_C$ from initial discount one with final test $G$ is stable, by backward induction. In (3) we can use $J_C$ as the terminal test. A long sequence of later interventions still costs just three times the original discrepancy. This is where we use a price for a join to reason about changing the past.
