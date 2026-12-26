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

## 3. A force and a change of history

Let $H\geq 0$ and prescribe a state-valued force $f$ on $[0,H]$,
continuous in $H^5$. The force at any date is fixed before we
choose an intervention. Write
$$
\mathcal N(a)=\Delta a+B(a,a),\qquad X(a)=W_{-1}(a).
$$
As in Section 1 an arc $u$ takes state values on its closed
interval $[s,t]$, is continuous in $\|\cdot\|_3$ and satisfies
$\partial_r^+ u_k(r)=\mathcal N(u(r))_k+f_k(r)$ for $s\leq r<t$,
where $u_k(r)=\widehat{u(r)}(k)$ and likewise for the other
fields. One state suffices for a singleton interval. We can
restrict arcs and join arcs that agree at a common endpoint.
Continuity holds across the join and the piece on the right
supplies the derivative there. Recall that $q_u(s,t)$ is the
exponential of minus the action on $[s,t]$. Write
$Q_u(t)=q_u(0,t)G(u(t))$ when the arc starts at zero.

The experiment at $\tau\in[0,H]$ keeps the original arc through
$\tau$. For a state increment $d$ we seek an arc $v$ on $[\tau,H]$
with $v(\tau)=u(\tau)+d$. It receives $f(r)$ at date $r$.
Its fresh reading is $G(v(H))$ if it reaches $H$. Its discounted
reading from the beginning is $q_u(0,\tau)q_v(\tau,H)G(v(H))$.
We first derive two estimates on intervals already reached. One
will let us construct $u$ from a budget. The other will let us
construct $v$ given $u$.

### The price on an attained prefix

Suppose $u$ has reached $b\leq H$ from $x$ at zero. For
$0\leq s\leq t\leq b$,
$$
|Q_u(t)-Q_u(s)|
\leq 3\int_s^t q_u(0,r)X(f(r))\,dr.
$$
Indeed, use the residual comparison of Section 1 starting from
$u(s)$ with reference path $h\mapsto u(s+h)$ on $[0,t-s]$.
The initial error is zero. The residual is $f(s+h)$ and its price
$X(f(s+h))$ is continuous, nonnegative and bounds every finite sum
of the corresponding weighted rows. The comparison therefore gives
$$
|q_u(s,t)G(u(t))-G(u(s))|
\leq 3\int_s^t q_u(s,r)X(f(r))\,dr.
$$
Multiplying by $q_u(0,s)$ proves the assertion. This use of the
comparison requires only the forced reference on the whole interval.

Consequently, if $C_t=3\int_0^t q_u(0,r)X(f(r))\,dr<G(x)$, then
$Q_u(t)\geq G(x)-C_t>0$. The unforced solution from $u(t)$ is
global. For every $h\geq0$, the unforced restart bound
$G(u(t))\leq e^{-I_{u(t)}(h)}$ gives
$$
A_u(0,t)+I_{u(t)}(h)\leq-\log(G(x)-C_t).
$$

Fix $m>0$ and $R\geq0$. We will call
$$
3\left(\int_0^H X(f(r))\,dr+R\right)\leq G(x)-m
$$
the *force budget*. On every attained prefix the preceding estimate
gives
$$
q_u(0,t)\ \geq\ Q_u(t)\ \geq\ m+3R .
$$
Here $G\leq1$ gives the first inequality, and $q_u(0,r)\leq1$ and
nonnegativity of the price let us use the full force integral in
the second. This gives a single lower bound before we know whether
$H$ is attained.

### What the original velocity does

Let $u,v$ be two arcs on $[s,t]$ receiving the same force. Subtract
their equations. For $w=v-u$ we obtain
$$
\partial_r^+ w=\Delta w+B(u,w)+B(w,u)+B(w,w)
$$
mode by mode. Conversely, if a state-valued $w$ continuous in
$H^3$ satisfies this equation, adding the equation for $u$
gives an arc $v=u+w$ with the same force. In an edit $w(\tau)=d$.
The original velocity transports $w$, and $w$ transports the
original velocity. These terms retain the signs of the fields
after the prescribed force has cancelled.

Set $p(r)=q_u(s,r)$ and $q(r)=q_v(s,r)$. Whenever
$3X(w(s))<p(t)$, we have for all $r\in[s,t]$
$$
|q(r)-p(r)|+3p(r)X(w(r))\leq3X(w(s)).
$$
To see this, apply the stopped estimate (1) to the difference
equation. The two arcs have the required continuity and their
common force contributes zero residual to the difference. In
particular, the nonlinear term in the difference has price at
most $W_0(u)W_0(w)+W_0(w)^2/2$. The estimate holds up to any time
through which $X(w)\leq1/3$. We start strictly below $1/3$ since
$p(t)\leq1$. At a first contact at $r$ the left hand side would
be at least $p(r)\geq p(t)$, a contradiction. Continuity of
$X(w)$ excludes a crossing without contact. With equal initial
values this proves uniqueness on the common interval, since
$X$ sees all nonzero modes and the mean is fixed. The converse
above then gives uniqueness of the disturbance as well.

### A uniform time for the next step

We need two facts to turn a lower bound on the discount into
existence. The first is a local construction from any state $a$
at any start time $s$. Put $K=\sup_{[0,H]}\|f\|_3$. If
$\|a\|_3\leq L$ with $L\geq0$, let
$$
D=L+K,\qquad \delta=\frac{1}{[512(1+D)]^2}.
$$
An arc from $a$ reaches $\min(s+\delta,H)$. The length $\delta$
uses only the indicated bounds of order three, including when
the norm of order five of $a$ is large.

Use elapsed time $h$ and extend $f$ constantly beyond $H$ for
this step. Let $E_h=e^{h\Delta}$ be the heat operator.
The linear term is
$$
g(h)=E_h a+\int_0^h E_{h-r}f(s+r)\,dr,\qquad 0\leq h\leq\delta .
$$
The Fourier multipliers of $E_h$ have modulus at most one and
are continuous in $h$. Finite sums followed by a bound on the
remaining squared norm give strong continuity in each of the
two Sobolev spaces. Thus $g$ is continuous in $H^5$ and has
$\sup_h\|g(h)\|_3\leq L+\delta K\leq D$. The integrals lie in
the closed real subspace with zero mean and divergence zero,
since these conditions hold for all approximating sums.

Work in the space of continuous paths in this subspace at order
three, with norm $\|z\|_*=\sup_h\|z(h)\|_3$. This space is complete
by uniform convergence and completeness of weighted square sums.
We use Toromi's estimate for the ordered heat-smoothed product.
For $b,c$ in this subspace and $\ell>0$, the product
$E_\ell B(b,c)$ belongs to the same subspace, depends continuously
on $(\ell,b,c)$, has the Fourier coefficients given by the
projected product followed by heat, and satisfies
$$
\|E_\ell B(b,c)\|_3
\leq \frac{32}{\sqrt{\ell}}\|b\|_3\|c\|_3.
$$
In particular the bilinear map
$$
\mathcal K(z,y)(h)=\int_0^h E_{h-r}B(z(r),y(r))\,dr
$$
takes values in the path space and satisfies
$\|\mathcal K(z,y)\|_*\leq c_\delta\|z\|_*\|y\|_*$ with
$c_\delta=64\sqrt{\delta}$. Indeed the integral of the bound
over lags less than $\epsilon$ is at most
$64\sqrt{\epsilon}\|z\|_*\|y\|_*$. Away from zero lag the
integrand is continuous. Cutting off small lags and passing to
the uniform limit gives continuity also at $h=0$.

On the ball of radius $J=2(1+D)$, the map
$z\mapsto g+\mathcal K(z,z)$ has norm at most
$D+c_\delta J^2\leq J$ and Lipschitz constant at most
$2c_\delta J=1/2$ by bilinearity. Iteration from zero has
successive differences bounded by a geometric sequence and
converges to a fixed point $z$. At each mode, multiplication of
the fixed point equation by $e^{|k|^2h}$ gives
$$
e^{|k|^2h}z_k(h)=a_k+\int_0^h e^{|k|^2r}
\big(f_k(s+r)+B(z(r),z(r))_k\big)\,dr .
$$
The product coefficient is continuous, for example by evaluating
the continuous smoothed product at lag one and undoing that fixed
multiplier on this one coefficient. Differentiation gives the
required equation and $z(0)=a$.

It remains to verify that *every* value can be used to restart.
Let $T$ translate by $\xi$ in coordinate $j$, and set
$\nabla_\xi=T-1$. Translation preserves the norm and commutes
with heat and the projection. In the convolution the two phases
multiply to the phase of the output. Thus
$$
\nabla_\xi\mathcal K(z,y)
 =\mathcal K(\nabla_\xi z,Ty)+\mathcal K(z,\nabla_\xi y).
$$
With $M_5=\sup_h\|g(h)\|_5$, the multiplier bound
$|e^{ik_j\xi}-1|\leq |k_j\xi|$ gives
$\|\nabla_\xi g\|_*\leq|\xi|M_5$ and
$\|\nabla_\xi^2g\|_*\leq\xi^2 M_5$.
For $w=\nabla_\xi z$ the two product terms in its equation have
total norm at most $2c_\delta J\|w\|_*=\|w\|_*/2$. Hence
$\|w\|_*\leq 2|\xi|M_5$. Taking a second difference gives
$$
\begin{aligned}
y&=\nabla_\xi^2 z,\\
y&=\nabla_\xi^2 g+\mathcal K(y,T^2z)+\mathcal K(z,y)
       +2\mathcal K(w,Tw).
\end{aligned}
$$
The same absorption gives
$$
\|y\|_*\leq \xi^2\big(2M_5+4c_\delta(2M_5)^2\big).
$$
For any time and finite set of modes restrict the squared norm
bound to those modes, divide by $\xi^4$ and let $\xi$ tend to
zero. The sums of $|k|^6 k_j^4|z_k(h)|^2$ are bounded by the
square of the constant in parentheses. Sum over $j$ and use
$|k|^4\leq3\sum_j k_j^4$ to bound all finite sums at order five.
This proves the state condition. Returning to physical time and
restricting to $[s,\min(s+\delta,H)]$ proves local existence.

### The norm at an attained endpoint

The second fact needed for continuation is the estimate
$$
q_u(s,t)^{32}\|u(t)\|_3\leq\|u(s)\|_3+K(t-s)
$$
on any supplied arc. We prove it by approximating just that arc
with coasts and kicks. The estimate for a single coast in Section 1
then applies without differentiating the strong norm along the
forced arc. We give the comparison in a form that also permits a
jump inside a cell in Section 4.

For a piece of a schedule fix two reference states, one at each
end, a target discount $p\in(0,1]$ and an allowance $E\geq0$.
Write $D_0,D_1$ for the $X$ distances to the reference states
at the two ends. We seek the following implication for every
actual starting state. If $3D_0+E<p$, the piece is attained
and its discount $\alpha$ satisfies
$$
|\alpha-p|+3pD_1\leq 3D_0+E.
$$
For a kick added to both fields this holds with $p=1$, $E=0$.
The implication composes across a shared reference state with
discounts multiplied and allowances added. Indeed,
$3D_0+E_1+E_2<p_1p_2$ permits the first piece and gives
$$
p_1(3D_1+E_2)\leq3D_0+E_1+p_1E_2<p_1p_2 .
$$
This permits the second piece. Use
$$
|\alpha_1\alpha_2-p_1p_2|
\leq|\alpha_1-p_1|+p_1|\alpha_2-p_2|
$$
since $\alpha_2\leq1$. Adding the first estimate and $p_1$
times the second cancels the intermediate distance and gives
the claimed allowance since $p_1\leq1$.

Consider a coast of length $\ell$ with reference path $y$ of the
regularity in Section 1, residual price bounded by $C\geq0$, and
reference discount $\beta=q_y(0,\ell)$ in elapsed time.
Suppose $|\beta-p|\leq C\ell$. Then $E=5C\ell$ works. In fact
$$
3D_0+5C\ell<p
\quad\Longrightarrow\quad
3D_0+3C\ell<\beta .
$$
The left side of the latter inequality bounds the price in (2),
since every intermediate discount is at most one. Thus the coast is
attained and $|\alpha-\beta|+3\beta D_1\leq3D_0+3C\ell<\beta$.
In particular $3D_1<1$. Replacing $\beta$ by $p$ in the absolute
difference costs at most $C\ell$, and replacing it in the field
term costs at most $3D_1 C\ell\leq C\ell$. This proves the
implication.

We next supply $y$. Form the primitive
$$
P(r)=\int_0^r f(\sigma)\,d\sigma
$$
in the closed state subspace of $H^5$. Continuity gives
convergent sums there, and each Fourier coefficient commutes with
the integral. The difference quotient of $P$ is an average of
$f$, so $P'=f$ with the appropriate one-sided derivative at the
ends. Choose $F\geq0$ bounding both $W_0(f)$ and $W_1(f)$ on
$[0,H]$. For $0\leq c\leq r\leq H$, put $R_c(r)=P(r)-P(c)$.
The triangle inequality in the Hilbert space, and in each
finite weighted sum before taking its supremum, gives
$$
\begin{aligned}
\|R_c(r)\|_3&\leq K(r-c),\\
X(R_c(r))&\leq\int_c^r X(f(\sigma))\,d\sigma,\\
W_j(R_c(r))&\leq F(r-c)\qquad(j=0,1).
\end{aligned}
$$

Let $[c,b]$ be a cell of length at most $h$. On any subinterval
of the cell with a supplied arc $z$, let $M$ bound $W_0(z)$ and
set $y(r)=z(r)-R_c(r)$. The reference $y$ has state values,
is continuous in $H^3$ and satisfies
$$
\partial_r^+ y=\mathcal N(y)+\rho,\qquad
\rho=\mathcal N(z)-\mathcal N(y).
$$
The order $-1$ product bounds from Section 1 and
$X(\Delta R_c)=W_1(R_c)$ give, writing $R_c=R_c(r)$,
$$
X(\rho)\leq W_1(R_c)+M W_0(R_c)+\tfrac12 W_0(R_c)^2 .
$$
The density error satisfies
$$
|W_0(y)^2-W_0(z)^2|\leq 2M W_0(R_c)+W_0(R_c)^2 .
$$
Use $W_j(R_c)\leq Fh$ for one factor and $W_0(R_c)\leq FH$
for the other. Both errors are bounded by
$$
C_h=(1+2M+FH)Fh .
$$
For a subinterval of length $\ell$, integration and the bound
$|e^{-a}-e^{-b}|\leq|a-b|$ for $a,b\geq0$ show that the discounts
of $y$ and $z$ differ by at most $C_h\ell$. Therefore a coast
tracks the endpoints of $y$ with **the discount of $z$** and
allowance $5C_h\ell$. The anchor $c$ can precede the start of
the subinterval.

Partition the attained interval $[s,t]$ with cell lengths at most
$h$ and take $z=u$ throughout, using one bound $M$ on this compact
interval. On $[c,b]$ coast for $b-c$ and add $R_c(b)$.
The corrected reference starts at $u(c)$ and ends after the kick
at $u(b)$. Composition from the exact start gives, for all
sufficiently small $h$, an attained schedule ending at $b_h$ with
discount $\alpha_h$ and
$$
|\alpha_h-p|+3p X(b_h-u(t))\leq5C_h(t-s),
\qquad p=q_u(s,t).
$$
Indeed $p>0$ is fixed and the allowance tends to zero.
Equal subdivisions already give such a sequence when $s<t$.
For $s=t$ use the empty schedule.

On each attained coast its discount raised to power $32$ times
the final norm of order three is at most the initial norm, by
Section 1. At the following kick the increase of the norm times
the accumulated discount to that power is at most
$\|R_c(b)\|_3\leq K(b-c)$. Summing gives
$$
\alpha_h^{32}\|b_h\|_3\leq \|u(s)\|_3+K(t-s).
$$
For $k\ne0$ the coefficient error is at most
$|k|X(b_h-u(t))$, so each coefficient converges. Restrict the
squared estimate to any finite set of modes and pass to the
limit there, using also $\alpha_h\to p$. Taking the supremum over
finite sets proves the claimed endpoint estimate. This argument
uses no strong convergence at order three.

### Reaching the requested horizon

Fix a state $a$ at $s$. Suppose some $\eta>0$ satisfies
$q_z(s,t)\geq\eta$ for every $t\in[s,H]$ and every arc $z$
from $a$ at $s$ that reaches $t$. Each such endpoint obeys
$$
\|z(t)\|_3\leq\frac{\|a\|_3+K(H-s)}{\eta^{32}} .
$$
Use the right hand side as $L$ in the local construction.
Starting with the singleton at $s$, extend by the same positive
$\delta$ at each join, shortening the last step to end at $H$.
Each joined arc is another prefix to which the bound applies.
Finitely many joins suffice. This proves the continuation test.

**Construction from the force budget.** Given $x,f,H,m,R$
satisfying the force budget, the attained-prefix inequality
supplies $\eta=m+3R$ at $s=0$. Hence there is a unique original
arc $u$ through $H$ with $Q_u(H)\geq m+3R$.

**Construction from an original arc.** Now suppose an original
$u$ through $H$ is given. For any $\tau\in[0,H]$ a sufficient
condition for the edited arc to reach $H$ is
$$
3X(d)<q_u(\tau,H).
$$
In fact on every already attained edited prefix the comparison
with $u$ on $[\tau,t]$ applies since $q_u(\tau,t)\geq q_u(\tau,H)$.
It gives
$$
q_v(\tau,t)\geq q_u(\tau,H)-3X(d)>0 .
$$
This is the required common lower bound at $s=\tau$ with
$a=u(\tau)+d$. Continuation constructs the replay, and uniqueness
and the comparison now give a unique disturbance with
$$
|q_v(\tau,t)-q_u(\tau,t)|
  +3q_u(\tau,t)X(w(t))\leq3X(d)
\qquad(\tau\leq t\leq H).
$$
Only the original action after the edit enters the sufficient
condition. It gives attainment even without a hypothesis on
$G(u(H))$. The duration of a local step may depend on the
stronger norm $\|u(\tau)+d\|_3$.

### Two terminal tests

Record the forced endpoint from $a$ at $s$ as the pair
$(q_z(s,t),z(t))$ when the arc exists, and as absent otherwise.
For a real-valued terminal test $\phi$, define
$T^f_{s,t}\phi(a)=q_z(s,t)\phi(z(t))$ on attainment and use
zero at absence for estimates. This convention assigns no
velocity to a missing endpoint. Since the discount on an arc is
positive, $T^f_{s,t}1(a)>0$ is equivalent to attainment.
By the positivity law for $G$, $T^f_{s,t}G(a)>0$ is equivalent
to attainment with a global unforced future from that endpoint.
On attainment the fresh reading is
$T^f_{s,t}G(a)/T^f_{s,t}1(a)$.

For $s\leq t\leq H$ we have
$$
T^f_{s,H}\phi=T^f_{s,t}(T^f_{t,H}\phi).
$$
Restriction and multiplication of discounts prove this on a
full arc. If there is no full arc, either the first piece fails
or its unique endpoint admits no second piece, since matching
pieces would join. In either case both sides vanish.

Suppose $\phi$ is stable in the sense of Section 2. The transported
test $T^f_{s,t}\phi$ is stable too. Its range lies in $[0,1]$
since $q_z\leq1$. To bound the loss from $a$ to $b$, a missing arc
from $a$ gives a nonpositive loss. If $a$ reaches $t$ with
discount $p\leq3X(b-a)$, its whole answer is at most this
allowance. Otherwise the nearby start $b$ reaches $t$ by the
same continuation argument with horizon $t$ and initial change
$b-a$. Write $q$ for its discount and $a',b'$ for the two
endpoints. Then
$$
|p\phi(a')-q\phi(b')|
 \leq |p-q|+3pX(a'-b')\leq3X(b-a)
$$
by the joint comparison. Interchanging the starts proves the
two-sided bound. Also, when both paths exist,
$p|G(a')-G(b')|\leq3X(b-a)$, using the range if
$p\leq3X(b-a)$ and the field term of the comparison otherwise.

The discounted test with an edit at $\tau$ is
$$
T^f_{0,\tau}\big(a\mapsto T^f_{\tau,H}\phi(a+d)\big)(x).
$$
By restart and the bound for the inner test, it differs from
$T^f_{0,H}\phi(x)$ by at most $3T^f_{0,\tau}1(x)X(d)$.
If the prefix fails both answers are zero. On a supplied original
and an attained replay the preceding fresh estimate gives
$$
q_u(\tau,H)|G(v(H))-G(u(H))|\leq3X(d).
$$

Finally, suppose the original arc has $Q_u(H)\geq m+3R$ with
$m>0$ and $R\geq0$. For every $X(d)\leq R$ and every $\tau$,
$$
3X(d)<Q_u(H)\leq q_u(0,H)\leq q_u(\tau,H).
$$
The replay therefore exists. The discounted test bound for $G$
gives
$$
q_u(0,\tau)q_v(\tau,H)G(v(H))
 \geq Q_u(H)-3q_u(0,\tau)X(d)\geq m.
$$
Thus the edited endpoint also has a global unforced future.
In particular the force budget constructs **one original arc**
before the date or the increment is chosen. Its reserve works
for every one of these later choices.

## 4. From schedules to the forced experiment

Fix $x,f,H$ as in Section 3 and one edit $(\tau,d)$. Suppose we
have the two arcs needed for this experiment,
$$
\begin{aligned}
&u\text{ on }[0,\tau],\qquad u(0)=x,\\
&v\text{ on }[\tau,H],\qquad v(\tau)=u(\tau)+d .
\end{aligned}
$$
Both receive $f$ on their own intervals. The original run beyond
$\tau$ plays no part in this hypothesis. Put
$$
A_*=A_u(0,\tau)+A_v(\tau,H),\qquad p=e^{-A_*}>0 .
$$
We ask whether a sequence of schedules answers the same fresh
question at $H$.

### The impulse still due at the edit

Take a partition $0=t_0\leq\cdots\leq t_n=H$ with all widths at
most $h$. Use the primitive $P$ of Section 3. On each cell $[c,b]$
coast for $b-c$ and add $P(b)-P(c)$ at $b$. Insert the edit
at its prescribed time. At $\tau=0$ the edit comes first.
For $c<\tau\leq b$ the instructions on that cell become
$$
\text{coast }(\tau-c),\quad \text{add }d,\quad
\text{coast }(b-\tau),\quad \text{add }P(b)-P(c).
$$
If $\tau=b$ the last two additions at that date commute.
Zero-width cells contribute zero time and zero impulse. For
$H=0$ the edit alone suffices.

Choose $F$ bounding $W_0(f),W_1(f)$ and $M$ bounding $W_0$ on
both supplied arcs. Compactness and continuity give finite
nonnegative choices. Set
$$
C_h=(1+2M+FH)Fh,\qquad E_h=5C_h H .
$$
**If $E_h<p$, every coast in the edited schedule is attained.**
For terminal field $b_h$ and total action $A_h$ we have
$$
\begin{aligned}
|e^{-A_h}-p|+3pX(b_h-v(H))&\leq E_h,\\
|G(b_h)-G(v(H))|&\leq E_h/p .
\end{aligned}
$$

Indeed, on an ordinary cell the comparison of Section 3 follows
the corrected reference $z(r)-R_c(r)$, where $z$ is the applicable
arc and $R_c(r)=P(r)-P(c)$. The reference regains $z(b)$ upon
delivery of the impulse. The allowance is $5C_h(b-c)$ with
target discount $q_z(c,b)$.

On the split cell the impulse already accumulated at $\tau$ is
still due. Subtract it on **both** sides of the edit. Then
$$
v(\tau)-R_c(\tau)=u(\tau)-R_c(\tau)+d .
$$
The first coast tracks the corrected $u$ and the edit is exactly
the same addition in the two fields being compared. The second
coast tracks $v(r)-R_c(r)$ starting at $\tau$. The estimate of
Section 3 applies here because $r-c\leq h$ throughout and the
corrected derivative cancels $f$ even with this earlier anchor.
At $b$ the full scheduled impulse restores the reference to
$v(b)$. Thus the target discount is $q_u(c,\tau)q_v(\tau,b)$,
and the allowance is
$$
5C_h(\tau-c)+5C_h(b-\tau)=5C_h(b-c).
$$
For an initial edit the common kick has discount one and allowance
zero. Now multiply the target discounts and add the allowances.
The implication of Section 3 with initial distance zero proves
attainment and the first bound. The second follows from the
$3$-Lipschitz estimate for $G$.

For any partitions with maximum width tending to zero the
hypothesis $E_h<p$ eventually holds. Then
$$
X(b_h-v(H))\longrightarrow0,\qquad
A_h\longrightarrow A_*,\qquad G(b_h)\longrightarrow G(v(H)).
$$
The action limit follows by taking the negative logarithm at the
positive limit $p$. The argument includes the case $G(v(H))=0$.
The partitions may miss $\tau$ at every stage. The bound uses the actual arcs for this edit,
so the threshold for the mesh size may depend on $(\tau,d)$.

### A common sequence for the original observations

Suppose now that $u$ is given on the whole of $[0,H]$.
Use unedited schedules from $u(0)$ and write $A_h(t)$ for the
action spent through time $t$, including the elapsed part of any
unfinished coast. The unedited estimate of Section 3 gives
eventual attainment and $X(b_h-u(H))\to0$, where now $b_h$ is
the unedited endpoint. For each fixed $t\in[0,H]$ we also have
$$
A_h(t)\longrightarrow A_u(0,t).
$$
To prove this, cut the list at $t$. Use all complete cells
before $t$ and, if $c<t<b$ in the next cell, its coast through
$t$. This is the actual prefix by unforced restart. Its last
reference value before any impulse at $t$ is $u(t)-R_c(t)$.
The comparison on that part costs $5C_h(t-c)$ with target
discount $q_u(c,t)$. Thus whenever $5C_h t<q_u(0,t)$ we have
$$
|e^{-A_h(t)}-q_u(0,t)|\leq 5C_h t .
$$
At a node the same estimate uses complete cells and the
instantaneous additions contribute no action. Taking the negative
logarithm proves the claim. The same original schedules serve
every fixed observation date. When we later fix an edit admitting
a replay, inserting it into these lists gives the preceding
fresh limit as well.

### Every partition under the budget

Take $m>0$ and assume
$$
3\left(\int_0^H X(f(r))\,dr+X(d)\right)\leq G(x)-m.
$$
Section 3 with $R=X(d)$ constructs the two continuous arcs.
For each cell the integrated kick has size at most
$\int_c^b X(f(r))\,dr$. Thus three times the sum of all kick
sizes, including the edit, is at most $G(x)-m$. By the advance
guarantee of Section 2 each attained prefix leaves a positive
discounted reading and hence a global unforced future for the
next coast. Every partition runs to completion, with final
discounted reading at least $m$. Omitting the edit leaves at
least $m+3X(d)$. As the widths tend to zero the actual edited
histories have the three limits proved above.
