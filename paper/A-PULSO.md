# A pulso: What if we turned the force off?

Adam (adam@adampunk.com)

**Abstract.** TBD

> “Back and forth. Back and forth. Tidal wave!”\
> \- Calvin, experimenting on boundary conditions.\
> Bill Watterson, *Calvin and Hobbes*. October 7th, 1986

## 1. The question at a clock

Stop the film at a frame in which the water is still. If we leave it alone from here on, it will stay still. Wind back a little. Give the water one push, let everything that was going to act on it act on it again, and stop at the same clock time. What will the water do if we leave it alone **now**?

We can answer the first question with a photograph of the velocity. We shall find out how much of the film the second question can require.

Fix a time $H\geq0$. Our prescription for the force uses the clock. We can play it twice, even when the second velocity differs from the first. We make no assumption that a strong solution continues to every requested date. For each run we first ask **did it reach $H$?** If so we can ask **would the unforced flow from there last forever?** A single real number at the attained state will answer the second question. Our separating examples will distinguish the *sizes* of the readings in cases where both unforced flows last forever.

We start with a coast and a kick. Sections 3 and 4 let us keep a prescribed force running while we change one kick. In Sections 5 and 6 the film is taken away *before* we are told where to make that change. In Sections 7 and 8 we follow the motion of a single signed Fourier coefficient to see what one frame can hide and what one instant can reveal. Section 9 returns to the film. We follow the particles themselves through the push and into the unforced motion.

### The velocity and the two clocks

Work on $(\mathbb R/2\pi\mathbb Z)^3$ with normalized volume and viscosity one. A state is a real, mean-zero, divergence-free velocity of class $H^5$. Write $\xi=(x,y,z)$ and use $e_x,e_y,e_z$ for the coordinate unit vectors. In the expansion $u(\xi)=\sum_{k\in\mathbb Z^3}\widehat u(k)e^{ik\cdot\xi}$ call $k$ a key and its term a Fourier row. Opposite keys have conjugate coefficients and $k\cdot\widehat u(k)=0$. Count both members of each pair. Use Euclidean length for keys and coefficients. Write
$$
 \|u\|_s^2=\sum_{k\ne0}|k|^{2s}|\widehat u(k)|^2,\qquad
 W_j(u)=\sum_{k\ne0}|k|^j|\widehat u(k)|.
$$
Thus $\|u\|_0$ is the root mean square speed. The mass $W_0$ is the sum of the coefficient lengths. Let $\Pi$ project each nonzero row orthogonally onto $k^\perp$, dropping the mean. With projected force $f$ the equation is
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
Call $A$ the **action** and $q$ the **discount**. Actions add across successive pieces and discounts multiply. At an attained clock $t$ the **fresh reading** is $G(u(t))$. If we start measuring action at time zero, the **discounted reading** is
$$
 Q(t)=q_u(0,t)G(u(t)).
$$
On a path with jumps sum the actions of the pieces and keep the two fresh readings at a jump separate. A missing endpoint has no reading. A **terminal test** is a real function of the endpoint state. For estimates we shall sometimes multiply its value by the discount on arrival and assign zero on failure. We shall always retain the attainment question.

### What we take from the unforced theory

We use Toromi's *A two-sided certificate for a Navier–Stokes lifetime observable*\
[at revision `21497d2c5f175259ac7baea1776362e619e45592`](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/paper/lifetime-observable.rst).
Here are the facts we need and the form of the comparison argument that will travel with us.

Every state starts a unique maximal strong flow of positive lifetime. On each attained prefix it is an arc with $f=0$. For $0\le h<T_a$ and $s\ge0$, the restarted flow from $S_h a$ reaches $s$ exactly when $h+s<T_a$. In that case
$$
 S_s(S_h a)=S_{h+s}a,\qquad I_a(h+s)=I_a(h)+I_{S_h a}(s).
$$
On each attained prefix $\|S_h a\|_3\le e^{32 I_a(h)}\|a\|_3$. Bounded action excludes finite breakdown. The lifetime and restart laws for the reading are
$$
 \begin{aligned}
 0\le G(a)\le 1,\qquad &G(a)>0\ \Longleftrightarrow\ T_a=\infty,\\
 G(a)&=e^{-I_a(h)}G(S_h a)\qquad (0\le h<T_a).
 \end{aligned}
$$
In particular the discount tends to zero at a finite maximal endpoint. At rest $G(0)=1$. Any nonzero state has positive $W_0$ on a short interval by continuity, so its reading is strictly below one.

For a reference arc $V$ on $[0,h]$ write $\rho=V'-\Delta V-B(V,V)$ row by row. The residual $\rho$ need only be given by its coefficients. Require a continuous nonnegative $r$ on $[0,h]$ that bounds every finite partial sum in $W_{-1}(\rho)$ on $[0,h)$. We call a bound on the error in the reading a **price**. The **residual price** $r$ bounds $W_{-1}(\rho)$ and must cover even frequencies missing from $V$. With $p(t)=q_V(0,t)$ the comparison laws are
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

Let $a=e_y\cos x$. Its fresh reading is $e^{-1/2}$. Coast for $h>0$. The amplitude is now $e^{-h}$ and the discount is
$$
 p=\exp[-(1-e^{-2h})/2].
$$
Add $(1-e^{-h})a$. The photograph is exactly the initial one. The discounted reading is now $p e^{-1/2}$. In particular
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

It follows that $K_h\phi$ is itself stable. Compare with the coast from the other input if it arrives, interchanging the inputs as needed. Two failures give equal extended values. A common kick preserves stability by translation. For any finite remaining list $C$, let $J_C(a)$ be its final discounted $G$ starting from $a$ with discount one, extended by zero on failure. Start with $G$ at the end of the list. Reading backwards, a coast applies $K_h$ to the current test and a kick translates its input. Thus $J_C$ is stable **for every list**. In (3) we can use $J_C$ as the terminal test. A long sequence of later interventions still costs just three times the original discrepancy. This is where we use a price for a join to reason about changing the past.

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
remaining squared norm give strong continuity in each of $H^3$ and
$H^5$. Thus $g$ is continuous in $H^5$ and has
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
Here is a derivation of the bound. For a finite Fourier sum use transversality to put the derivative on the output $k=l+m$. The inequality $|k|^3\le4(|l|^3+|m|^3)$ then gives
$$
 \|B(b,c)\|_2\le4\big(\|b\|_3 W_0(c)+W_0(b)\|c\|_3\big).
$$
Indeed each of the two convolutions is a sum of translates of a square-summable sequence, with the sum of the absolute multipliers given by the other mass. Apply the triangle inequality and then the lattice bound of Section 1. The missing derivative costs at most $1/(2\sqrt\ell)$, since $e^{x^2}\ge1+x^2\ge2x$ for $x\ge0$. This suffices for the displayed constant. Approximate by finite sums in order three. The bounds give convergence locally uniformly for positive lags, and continuity follows from the finite sums and bilinearity.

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
$[0,H]$. For $0\leq c\leq r\leq H$, put $P_c(r)=P(r)-P(c)$.
The triangle inequality in the Hilbert space, and in each
finite weighted sum before taking its supremum, gives
$$
\begin{aligned}
\|P_c(r)\|_3&\leq K(r-c),\\
X(P_c(r))&\leq\int_c^r X(f(\sigma))\,d\sigma,\\
W_j(P_c(r))&\leq F(r-c)\qquad(j=0,1).
\end{aligned}
$$

Let $[c,b]$ be a cell of length at most $h$. On any subinterval
of the cell with a supplied arc $z$, let $M$ bound $W_0(z)$ and
set $y(r)=z(r)-P_c(r)$. The reference $y$ has state values,
is continuous in $H^3$ and satisfies
$$
\partial_r^+ y=\mathcal N(y)+\rho,\qquad
\rho=\mathcal N(z)-\mathcal N(y).
$$
The order $-1$ product bounds from Section 1 and
$X(\Delta P_c)=W_1(P_c)$ give, writing $P_c=P_c(r)$,
$$
X(\rho)\leq W_1(P_c)+M W_0(P_c)+\tfrac12 W_0(P_c)^2 .
$$
The density error satisfies
$$
|W_0(y)^2-W_0(z)^2|\leq 2M W_0(P_c)+W_0(P_c)^2 .
$$
Use $W_j(P_c)\leq Fh$ for one factor and $W_0(P_c)\leq FH$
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
interval. On $[c,b]$ coast for $b-c$ and add $P_c(b)$.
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
$\|P_c(b)\|_3\leq K(b-c)$. Summing gives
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
the corrected reference $z(r)-P_c(r)$, where $z$ is the applicable
arc and $P_c(r)=P(r)-P(c)$. The reference regains $z(b)$ upon
delivery of the impulse. The allowance is $5C_h(b-c)$ with
target discount $q_z(c,b)$.

On the split cell the impulse already accumulated at $\tau$ is
still due. Subtract it on **both** sides of the edit. Then
$$
v(\tau)-P_c(\tau)=u(\tau)-P_c(\tau)+d .
$$
The first coast tracks the corrected $u$ and the edit is exactly
the same addition in the two fields being compared. The second
coast tracks $v(r)-P_c(r)$ starting at $\tau$. The estimate of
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
reference value before any impulse at $t$ is $u(t)-P_c(t)$.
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

## 5. What the future remembers

### All continuation answers

Stop an attained finite history at a cut with velocity $u$ and accumulated
action $A$. Allow a reader to propose any finite list of kicks and coasts
from the cut. Each proposal begins afresh there. Report the final $Q$,
including the action already spent before the cut. Give a separate
failure symbol if any requested duration is unattained. If an attained
state had a finite unforced lifetime, we would report the number zero
there. We do not assume such a state exists.

**The continuation answers determine exactly $(u,A)$.** Even the
one-kick answers suffice. For every admissible $d$ they give
$$
R(d)=e^{-A}G(u+d).
$$
Indeed $G(v)=1$ exactly at rest. If $G(v)=1$, the unforced flow is
global. A nonzero coefficient of $v$ would stay nonzero for a short
interval by continuity, giving positive action and a prefix discount
strictly below one, an upper bound for $G(v)$. Conversely the zero
solution stays zero. Hence $R$ attains its maximum $e^{-A}$ uniquely
at $d=-u$. These tests allow unrestricted admissible kicks. In the
other direction, matching pairs $(u,A)$ continue to match after each
instruction. A kick adds the same field, and a coast has the same
attainment status and, if attained, the same endpoint and action
increment. This proves the assertion by induction.

It follows that an answer about the past can be recovered from all
continuation answers exactly when it is constant at fixed $(u,A)$.
Necessity follows by applying the same reader to equal data. For
sufficiency assign the common answer to each realized record. The
answer itself may be a function of a question named later. We impose
no computational restriction on the reader.

### Opening the past to one edit

Give the reader still more information. After **each** operation retain
the physical time, $W_{-1}$ and $W_0$ of the current field, $G$, the
action so far and the cumulative discounted price of the kicks. Mark
each kick with its $W_{-1}$ size and keep the rows in order, including
successive operations at a single clock. Also retain the signed sum of
all kicks and every continuation answer from the endpoint. Call this
the **public record**.

The writer sees the whole history. After the writer commits the record
and any extra message, remove the signed instructions from the reader's
view. Only then specify an additional kick $d$ at a marked cut. Its
answer is defined by the original history kept for replay. Insert $d$,
keep all subsequent durations and signed increments, and recompute the
velocities. Ask for fresh $G$ of the new endpoint. The next construction
ensures attainment and positive $G$ for every allowed edit.

**Matching records.** Fix a time ceiling $T>0$ and a radius
$0<R\le 1/24$. Given any positive integer $n$ and any $\eta>0$, there
are $n$ histories from rest to rest of the same duration $H=2h\le T$,
with kicks at $0,h,2h$, and $n$ test kicks $d_j$ of size at most $R$
in $W_{-1}$. All histories have the same public record, zero net impulse
and total kick size at most $1/4$. Insert $d_j$ immediately after the
second kick in history $i$, at $\tau=h$. Write $F_{ij}(s)$ for fresh
$G$ after replay and a further unforced wait $s\ge0$, so $F_{ij}(0)$
answers the question above. One choice works for all waits, with
$$
\begin{aligned}
|F_{ii}(s)-g_R(s)|&<\eta,& |F_{ij}(s)-1|&<\eta\quad(i\ne j),\\
g_R(s)&=\exp\!\left[-\tfrac12(e^{-2s}R/128)^2\right].
\end{aligned}
$$
In particular, at any preassigned finite wait, sufficiently small
$\eta$ separates each history from all the others by one common test
on that pair.

### An equal return in many directions

Choose $n$ distinct rational
unit vectors with positive first coordinate in the $xz$ plane, for
example
$$
\frac{(2l,0,l^2-1)}{1+l^2},\qquad l=1,\ldots,n.
$$
The ratio of one plus the third coordinate to the first recovers $l$.
Clear denominators by a common positive integer and multiply again by
$2M$, with $M$ any positive integer. The resulting vectors
$p_i=(x_i,0,z_i)$ have common length $N=MD$, where $D$ is twice the
common denominator. Each $x_i\ge M$, and distinct vectors differ by
at least $2M$ in some coordinate.

In history $i$ use multiples of $U_i=N e_y\cos(p_i\cdot\xi)$.
A multiple $\alpha U_i$ has $W_{-1}=|\alpha|$, $W_0=N|\alpha|$
and $G=e^{-\alpha^2/2}$ by the plane-wave calculation. During a coast
its coefficient decays at rate $N^2$. Put $\delta=e^{-N^2 h}$ and
choose the three increments in units of $U_i$ to be
$$
-\frac1{16},\qquad \frac{1+\delta}{16},\qquad -\frac{\delta}{16}.
$$
They sum to zero, with total absolute value $(1+\delta)/8\le1/4$.
The successive outgoing coefficients are $-1/16,1/16,0$.
Each coast contributes $(1-\delta^2)/512$ to the action, by integration
of $W_0^2$. Thus
$$
A_u(0,2h)=\frac{1-\delta^2}{256}.
$$
All scalar rows and the signed net impulse match. Equality of the
endpoint pair gives the remaining part of the record.

### A difference frequency survives

Write $\ell=(1,1,0)$, $q_j=p_j+\ell$ and $\gamma=R/2$. Use
$$
v_j=\left(-\frac1{1+x_j},1,0\right),\qquad
d_j=N\gamma v_j\cos(q_j\cdot\xi).
$$
Here $v_j\cdot q_j=0$, $|v_j|\le2$ and
$|q_j|^2=N^2+2x_j+2\ge N^2$. Thus $W_{-1}(d_j)\le R$.
For every kick of this allowed size the price bound from rest is
$3(1/4+R)\le 1-1/8$. By Section 2 the edited run is attained and
its final $Q$ is at least $1/8$. This also pays for the entire
unforced future at the endpoint.

Set $a=U_i/16+d_j$, the opening field of the second coast. Its two
waves have vanishing self-advection. In the cross terms, expanding
products of a sine and a cosine gives two sines at $q_j\pm p_i$.
In $B(a,a)$ the corresponding vector amplitudes are
$$
\frac{N^2\gamma}{32}\,
P_{q_j\pm p_i}\big((e_y\cdot q_j)v_j
                  \ \pm\ (v_j\cdot p_i)e_y\big),
$$
where $P_k$ projects orthogonally to $k^\perp$. The first dot product
is $1$, the second $-x_i/(1+x_j)$, of magnitude at most $D$.
When $i=j$ the difference frequency is $\ell$. Before projection the
vector in parentheses is $(-1,1+2x_j,0)/(1+x_j)$. Subtracting its
component along $\ell$ gives $(-1,1,0)$ exactly.

The sum frequency has first coordinate at least $M$. For distinct
indices the difference frequency has length at least $M$, since the
shift changes each coordinate by at most one. Set
$$
b=\begin{cases}
(R/128)(-1,1,0)\sin(\ell\cdot\xi),& i=j,\\
0,& i\ne j.
\end{cases}
$$
On the diagonal $W_{-1}(b)=R/128$, since both $|\ell|$ and the
length of $(-1,1,0)$ are $\sqrt2$.
The matching difference term is $2N^2 b$. Each remaining sine has
$W_{-1}$ at most $N^2\gamma(2+D)/(32M)$ by contractivity of $P_k$.
Hence
$$
W_{-1}\big(B(a,a)-2N^2 b\big)\le E,\qquad
E=\frac{N^2(2+D)}{M}.
$$

### Controlling the complete second coast

On the elapsed clock $0\le t\le h$ compare the true coast from $a$
with the smooth finite Fourier sum
$$
V(t)=\lambda(t)a+(1-\lambda(t)^2)b,\qquad
\lambda(t)=e^{-N^2t}.
$$
Its residual against the unforced equation has $W_{-1}$ at most
$7N+E$. Indeed, in comparing $V'$ with the vector field at
$\lambda a$, the term $2N^2\lambda^2 b$ cancels the low part of the
interaction up to the error $\lambda^2 E$. The common heat rate on
the two opening waves costs at most
$$
\lambda\big||q_j|^2-N^2\big| W_{-1}(d_j)\le 4N,
$$
since $2x_j+2\le4N$. Moving the vector field from $\lambda a$ to
$V$ costs at most $1+N+1/2\le3N$ by the field difference bound in
Section 1. Indeed $W_0(a)\le N(1/16+2\gamma)\le N$,
$W_0(b)\le1$ and $W_1(b)\le1$. This comparison includes all further
interactions in the true solution.

Let $u_*$ be the edited endpoint after the closing kick, and let $v_*$
be the endpoint obtained by applying that same kick to $V(h)$. Then
$$
v_*-b=\delta d_j-\delta^2 b,\qquad
48W_{-1}(v_*-b)\le 9\delta
$$
by $W_{-1}(b)\le1/8$ and $R\le1/24$. Write $p$ and $q$ for the
discounts along the true second coast and the reference respectively,
each starting at one. For any common continuation $C$ let $J_C$ be
its discounted reply with initial discount one, extended by zero on
failure for this estimate. Section 2 gives
$$
|pJ_C(u_*)-qJ_C(b)|\le
3h(7N+E)+3W_{-1}(v_*-b)=:\rho.
$$
In fact the residual comparison with the closing kick followed by $C$
gives the first term with $v_*$ in place of $b$, since $V(0)=a$ and
the reference discount never exceeds one. The second term uses the
$3$-Lipschitz bound for $J_C$ and $q\le1$.

Take $C$ to be a wait of length $s$ followed by any single kick.
Both waits are attained, by the price margin for $u_*$ and the
plane-wave formula for $b$. Write $p_s,q_s$ for the discounts
including these waits. Restart gives $p_s\ge pG(u_*)\ge1/8$,
since including the earlier part of the edited run can only reduce
the discounted reply. Maximizing over the last kick as at the start
of this section gives $|p_s-q_s|\le\rho$. Using the zero kick and
$G\le1$ now gives
$$
p_s\,|F_{ij}(s)-G(b_s)|\le2\rho,
$$
where $b_s=e^{-2s}b$. The plane-wave formula gives $G(b_s)=g_R(s)$
on the diagonal and $1$ elsewhere. The error is therefore bounded by
$48h(7N+E)+9\delta$.

Finally take $h=c/N^2$. The bound becomes
$$
48c\left(\frac7N+\frac{2+D}{M}\right)+9e^{-c}.
$$
Choose $c>0$ large enough to put the last term below $\eta/2$,
then $M$ large enough for the first term to be below $\eta/2$ and
$2h\le T$. The action can thus be spent in an arbitrarily short
interval while the separation at a chosen finite wait persists.

## 6. What finite precision changes

How much of the difference in Section 5 survives a fixed tolerance? We will
see why the original velocity's action during the first moments of
the edit matters.

### The message precedes the question

Fix a time ceiling $T>0$, a radius $R\ge0$, a margin $m>0$ and an
absolute error $\varepsilon>0$. Consider an attained finite schedule
from $u_0$ with velocity $u$, duration $H\le T$ and final field $b$.
We use the reserve
$$
Q=q_u(0,H)G(b)\ge m+3R.
$$
By Section 2 this holds, in particular, if the scheduled increments $d_j$
satisfy $3(\sum_j W_{-1}(d_j)+R)\le G(u_0)-m$.

Initially take the class of all such schedules with the stated
reserve. We will also consider families within this class.
A writer inspects the schedule and leaves a word of $n$ bits.
Erase the schedule. The reader knows $u_0,H,b$ and the word. Only
now choose $\tau\in[0,H]$ and an admissible $d$ with $W_{-1}(d)\le R$.
Insert $d$ at $\tau$ and keep all the old times and increments.
A coast can be split at $\tau$ by restart. Simultaneous additions
commute and cost no time. Write $x_{\tau,d}$ for the edited endpoint.
The required answer is
$$
F(\tau,d)=G(x_{\tau,d}).
$$
The writer and reader are fixed for the class. If the word for a
history is $w$, we require
$$
|\operatorname{read}(u_0,H,b,w,\tau,d)-F(\tau,d)|\le\varepsilon
$$
simultaneously for every allowed question on that history. We count
only additional bits. The public data and question are exact, and the
reader may solve unforced equations.

To see that every answer exists, use Section 2 on the suffix from $\tau$.
Its discounted terminal value, extended by zero on failure, takes
values in $[0,1]$ and is $3$-Lipschitz in $W_{-1}$. Multiplication by
the common prefix discount can only decrease the difference. Thus the
edited discounted value is at least $Q-3W_{-1}(d)\ge m$. This proves
attainment and a global unforced future there. The reader estimates
the fresh $G$ alone.

For any fixed public data, two histories given the same word must
have answers within $2\varepsilon$ at every question. This follows
by the triangle inequality and also suffices. For each question the
midpoint between the infimum and supremum of the compatible answers
has error at most $\varepsilon$. Unused words can be assigned any
value. A gap greater than $2\varepsilon$ on just one question
forces different words for the pair.

### Two tolerances for the same returns

Take $0<R\le1/24$. Start and end at rest, use three kicks at
$0,h,2h=H\le T$ with $h>0$, zero net impulse and
$\sum_j W_{-1}(d_j)\le1/4$. Then $Q\ge1/4$, so $m=1/8$ works.
Give the reader the entire additional record in Section 5, including the
scalar data at every operation, the net impulse and every future
reply. Fix the cut just after the second kick, at $\tau=h$. The
query now consists of $d$ alone.

**At error $R^2/100000$ no finite width suffices.** Put
$x=(R/128)^2/2$. The inequality $e^x\ge1+x$ and $0<x\le1/2$ give
$$
1-e^{-x}\ge\frac{x}{1+x}\ge\frac{2x}{3}>
2\,\frac{R^2}{100000}.
$$
Indeed, take any $\varepsilon$ with $2\varepsilon<1-e^{-x}$.
Choose $\beta>0$ with $2\beta+2\varepsilon<1-e^{-x}$. For a
proposed width $n$, Section 5 at wait zero gives $2^n+1$ such returns sharing the
same record and equally many allowed probes. For probe $i$ the
fresh answer on return $i$ is within $\beta$ of $e^{-x}$, and on
any other return it is within $\beta$ of $1$. Two returns must share
a word. The probe of either separates them by more than
$2\varepsilon$.

**One fixed finishing time.** In that argument the duration $2h$
can shrink as the proposed width grows. Now fix any $H>0$ in advance
and allow one visible coast at rest before the first kick. Use the
same construction with $2h\le H$ and put all the spare time first.
The kicks are at $H-2h,H-h,H$. The public record gains one common
row and all the old dates shift by $H-2h$. The initial coast spends
zero action and the fluid is still at its end. The cut after the
second kick moves from position three to position four. Every
edited answer is unchanged. Thus the same fine tolerance fails at
this fixed $H$. The time of the edit can still depend on the family.

**Both clocks fixed.** Prescribe $0<\tau<H$ before choosing the
width. Allow visible coasts at rest on both sides of the original
return. No finite width guarantees error
$$
\varepsilon=\frac{R^2 e^{-4(H-\tau)}}{100000}.
$$
Indeed use Section 5 with time ceiling $\min(\tau,H-\tau)$
and put the three kicks at $\tau-h,\tau,\tau+h$. The second
kick now falls exactly at the prescribed edit time. The original
waits at rest up to the first kick and from the last kick to $H$.
The two extra coasts preserve equality of the public records.

The edited fluid must travel the last $s=H-\tau-h$ units of time
under its own motion. Section 5 controls this wait with the same
error $\beta$ as at wait zero. Since $0\le s\le H-\tau$,
$$
1-g_R(s)\ge 1-g_R(H-\tau)>2\varepsilon.
$$
The last inequality is the previous calculation with radius
$R e^{-2(H-\tau)}$. Thus we can choose
$2\beta<1-g_R(H-\tau)-2\varepsilon$ before constructing the family.
As before, two returns sharing a word give answers more than
$2\varepsilon$ apart on a single question.

This conclusion stops at the horizon itself. When $\tau=H$ the
reader knows $b$ and the exact answer is $G(b+d)$. No extra bits
are needed.

**At error $16R^2$ the constant $1-16R^2$ suffices.** To prove this
bound for all these families of returns, consider the field difference after
insertion and let $X(t)$ be its $W_{-1}$ norm. The two runs are
attained. While $X\le1/3$, the stopped comparison of Section 1 with the
original coast as reference and zero residual gives
$$
q_u(\tau,t)X(t)\le W_{-1}(d).
$$
Indeed, discard the nonnegative discount gap on each coast, multiply
by the original discount from $\tau$ to its start, and iterate.
Common kicks preserve the field difference. Since $q_u(\tau,t)\ge Q$
and $3W_{-1}(d)<Q$, the estimate excludes a first contact with
$1/3$ by continuity. At the terminal rest of the original run it
gives $W_{-1}(x_{\tau,d})\le R/Q\le4R$.

This is at most $1/3$, so the small-data bound
$1-G(y)\le2W_{-1}(y)^2$ of Section 1 gives
$1-32R^2\le F(\tau,d)\le1$, proving the claim.
The argument also works at other insertion times.

These bounds leave a gap between the tolerances. In the
separating family one can keep the heat factor $\delta$ fixed and
small while $2h$ tends to zero by dilating the frequencies. The
action $(1-\delta^2)/256$ is spent entirely in this shrinking
interval.

### A common bound on short intervals

Return to the general experiment with reserve $Q\ge m+3R$. Fix
$$
\chi=\frac{m\varepsilon}{68},\qquad \eta=\min(\chi^2,\chi).
$$
Fix $\delta_0>0$. Take **all** schedules with the stated time ceiling
and reserve that also satisfy
$$
A_u(s,t)\le\eta\qquad
(0\le s\le t\le H,\ t-s\le\delta_0).
$$
This hypothesis concerns only the originals. Splitting a coast into
two at any physical time preserves these conditions. A reader for
this full class serves any family with the same bounds, including a
family that does not itself contain the split schedules.

**One finite width suffices at error $\varepsilon$.** It can
be chosen from $T,R,m,\varepsilon,\delta_0$ before choosing even $u_0$.
For each $u_0$ one reader serves every such schedule, using only the
word and $H,b,\tau,d$. Every physical time is allowed, including
both endpoints. With the word and other inputs fixed, the reader
can be made $3$-Lipschitz in $b$ for $W_{-1}$.

In particular a common modulus, meaning a bound
$A_u(s,t)\le\omega(t-s)$ with $\omega(0)=0$ and
$\omega(h)\to0$ as $h\downarrow0$, supplies a scale for each
positive tolerance. By contraposition, if every finite width fails
at a given tolerance then for every $\delta_0>0$ some original
spends more than $\eta$ in an interval of length at most $\delta_0$.
The original can depend on $\delta_0$. This implication alone gives
no test for failure from concentration.

Why retain the exact time? Let the original stay at rest until
$H>0$ and take $R>0$ with $m+3R\le1$. Insert
$d=NR e_y\cos(Nx)$, $N$ a positive integer. After a wait $h$
the coefficient has fallen by the factor $e^{-N^2h}$, so Section 1
gives
$$
F(H-h,d)=\exp\!\left[-R^2e^{-2N^2h}/2\right].
$$
For $h=(\log 2)/N^2<H$ the difference from $F(H,d)$ is
$e^{-R^2/8}-e^{-R^2/2}>0$, independent of $N$. Even with zero
original action there is no uniform continuity in time over these
kicks. We will let the reader handle very short waits directly.

### Comparing fresh readings

Let $p_{\tau,d}$ be the discount accumulated by the edited run up
to $H$, so $p_{\tau,d}\ge m$. As in Section 5, append an arbitrary
terminal kick $g$ in the proof and put
$$
P_{\tau,d}(g)=p_{\tau,d}G(x_{\tau,d}+g).
$$
These auxiliary kicks are unrestricted. They add no input to the
reader. If for states $x,y$ and numbers $p\ge m$, $q\ge0$ we have
$$
|pG(x+g)-qG(y+g)|\le E
$$
for every $g$, then $g=-x,-y$ and $G(0)=1\ge G(v)$ for every $v$ give
$|p-q|\le E$. Taking $g=0$ now gives
$$
m|G(x)-G(y)|\le E+|p-q|G(y)\le2E.
$$
The second weight $q$ may include a further factor.

Apply the suffix bound of Section 2 to two allowed kicks at the same
time. It gives
$$
|P_{\tau,d}(g)-P_{\tau,e}(g)|\le3 W_{-1}(d-e).
$$
It follows that
$m|F(\tau,d)-F(\tau,e)|\le6W_{-1}(d-e)$.

We also need a bound for moving one fixed allowed kick $e$
through an interval $[s,t]$. For every $\lambda>0$ put
$$
c_\lambda(e)=3W_1(e)+\tfrac52(1+\lambda^{-1})W_0(e)^2.
$$
Then, uniformly in $g$,
$$
|P_{s,e}(g)-P_{t,e}(g)|
\le c_\lambda(e)(t-s)+\tfrac52\lambda A_u(s,t).
$$
To see this on one coast use $u+e$ as the comparison path,
starting exactly at the early insertion and ending at the late
one. With $U=W_0(u)$, $V=W_0(e)$ put
$M=\lambda U^2+(1+\lambda^{-1})V^2$. The path has the required
regularity by addition. Its residual is
$-\Delta e-B(u,e)-B(e,u)-B(e,e)$, with continuous
$W_{-1}$ majorant
$$
W_1(e)+UV+V^2/2\le W_1(e)+M/2
$$
by the mixed and self bounds of Section 1. Also
$|W_0(u+e)^2-U^2|\le2UV+V^2\le M$ by the triangle inequality.
Use the discounted reply of the remaining schedule, including $g$,
as the terminal test in Section 2. The residual costs at most
$3\int_s^t(W_1(e)+M/2)$ since the reference discount is at most
one. Replacing that discount by the original costs at most
$\int_s^t M$, since the test is bounded by one and $a\mapsto e^{-a}$
is $1$-Lipschitz on $[0,\infty)$. This proves the bound on one
coast. Move the insertion past successive coasts, splitting at
$s,t$ if needed. At common kicks the two orders of addition agree.
Each step carries a common prefix weight at most one, so the bounds
add to the stated estimate.

### Letting the kick evolve first

For a nonempty class the reserve implies $R\le1/3$. Start the
unforced solution $z$ at $d$ on its own elapsed clock. The
small-data estimates of Section 1 give globality, $W_{-1}(z)\le R$ and
$D(h)=A_z(0,h)\le2R^2\le1$.

Consider $0\le h\le\min(\delta_0,H-\tau)$. We claim, for every $g$,
$$
\begin{aligned}
&|P_{\tau,d}(g)-q_z(0,h)P_{\tau+h,z(h)}(g)|\\
&\qquad\le 3\big(L A_u(\tau,\tau+h)+D(h)/L\big)\le6\chi,
\end{aligned}
$$
where the first bound holds for all $L>0$ and the second uses
$L=1/\chi$ and $A_u(\tau,\tau+h)\le\chi^2$.

Indeed, on each coast use the sum $u(t)+z(t-\tau)$ as reference.
The two paths have the needed regularity and solve the unforced
equation separately. The residual consists of the two omitted
mixed terms with negative sign. It costs at most $UZ$ in $W_{-1}$,
where $U=W_0(u(t))$ and $Z=W_0(z(t-\tau))$ are continuous on this
coast. Also
$$
|W_0(u+z)^2-(U^2+Z^2)|\le2UZ,
$$
since $|U-Z|\le W_0(u+z)\le U+Z$. As above the residual comparison
costs $3\int UZ$, and changing to the product of the two discounts
costs $2\int UZ$. Now $5UZ\le3(LU^2+Z^2/L)$. Move the insertion
across one coast at a time, carrying the new value of $z$ and its
discount to the next step by restart. Original kicks commute with
the inserted field at each cut. The prefix factors from both paths
are at most one. Adding gives the claim. The factor $q_z(0,h)$
keeps track of the action the kick can spend even where the
original spends very little.

For each $d$ fix in advance an elapsed time $s=s(d)$ such that
$$
a=\delta_0 e^{-1/\chi}\le s\le\delta_0,\qquad
sW_1(z(s))\le\chi.
$$
Such a time exists since Section 1 gives $\int_0^{\delta_0} W_1(z)\le2/3$
while $\int_a^{\delta_0} \chi/t\,dt=1$. Thus $e=z(s)$ still satisfies
$W_{-1}(e)\le R$, and interpolation gives
$$
sW_0(e)^2\le\chi,\qquad W_0(e)\le K=\sqrt{\chi/a}.
$$
The time and the new kick depend only on the question and fixed
parameters. There are two cases.

**If $H-\tau\le s$**, use $h=H-\tau$ in the comparison above. Its
second term is $q_z(0,h)q_u(0,H)G(b+z(h)+g)$. Removing the two
weights by the terminal tests gives
$$
|F(\tau,d)-G(b+z(h))|\le12\chi/m\le\varepsilon/2.
$$
This costs no message.

**If $H-\tau>s$**, use $h=s$ and then move $e=z(s)$ back to
$\tau$ by the fixed-kick estimate with $\lambda=1$. This costs
at most
$$
3sW_1(e)+5sW_0(e)^2+\tfrac52 A_u(\tau,\tau+s)
\le11\chi,
$$
since the action is at most $\eta\le\chi$. The same bound holds
after multiplication by $q_z(0,s)\le1$. Hence
$|P_{\tau,d}(g)-q_z(0,s)P_{\tau,e}(g)|\le17\chi$ for every $g$.
Removing the weights gives
$$
|F(\tau,d)-F(\tau,e)|\le34\chi/m=\varepsilon/2.
$$
It remains to store answers for a family with bounded $W_0$.

### Writing one finite word

First allow insertions at the marked cuts of the schedule.
Approximate the kicks $e=z(s(d))$ by a finite list of actual
members of this family within $W_{-1}$ distance
$\rho=m\varepsilon/24$. Indeed, outside the frequency cube
$\max_j|k_j|\le N$ the tail of a difference costs at most
$2K/N$. Choose $N$ large enough that this is at most $\rho/2$.
In the cube the six real coordinates per complex vector are bounded
in absolute value by $K$. Partition their ranges into finitely
many intervals so fine that two fields in the same box differ
at each frequency in Euclidean norm by at most $\rho/(2M)$,
where $M$ counts the frequencies in the cube. The zero row vanishes
and the other weights $|k|^{-1}$ are at most one. Pick one family
member per occupied box. This gives the desired list before the
history is chosen. Every representative is an allowed kick.
The same-time comparison bounds the change in $F$ by
$6\rho/m=\varepsilon/4$.

For each representative $e$ put
$$
\lambda=\frac{m\varepsilon}{40(1+|\log m|)}.
$$
Group marks by the intervals of width $m\varepsilon/16$ containing
$c_\lambda(e)\tau$, starting at zero and including each left
endpoint. There are at most
$1+\lfloor16c_\lambda(e)T/(m\varepsilon)\rfloor$ bins. For two
marks in one bin the time term in the fixed-kick estimate is at
most $m\varepsilon/16$. The action term is at most this much too,
since $A_u(0,H)\le-\log m$ by the reserve. Removing the weights,
the answers for $e$ in this bin differ by at most $\varepsilon/4$.

In each occupied bin take the midpoint of the extreme answers
and record which interval of width $\varepsilon/4$ contains it,
starting at $-1$ and including left endpoints. Use any code for
empty bins. There are at most $1+\lfloor8/\varepsilon\rfloor$
codes per bin. For a long wait the reader finds the representative from $d$
and its bin from $\tau$, then returns the center of the indicated
interval. The midpoint and its rounding each cost at most
$\varepsilon/8$. All these finite tables can be encoded in one
word. For long waits the total error is at most
$\varepsilon/2+\varepsilon/4+\varepsilon/4=\varepsilon$.
For short waits the reader uses $G(b+z(H-\tau))$. This branch is
$3$-Lipschitz in $b$ by Section 1. The other branch is independent of $b$,
as is the choice of branch.

Finally, split coasts at any finite collection of physical times.
Restart preserves the endpoint, action on every interval and
the answer at each requested insertion. The same reader and
width work on this refinement. If every word failed on the
original history, one could select a violating question for each
word and mark all their times in a single refinement. Its word
would answer all those questions, a contradiction. This proves
the assertion for the entire interval.

### The same question under a continuous force

Fix $H\ge0$. Use the prescribed continuous forces of Section 3 and
suppose each original is supplied on $[0,H]$ with
$q_u(0,H)G(u(H))\ge m+3R$ and a common action modulus $\omega$
as above. The writer sees the original and the force. After
erasure the reader has the same data as before, with $b=u(H)$.
The answer is fresh $G$ after the kick at $\tau$ and replay under
the original force. Section 3 gives attainment and edited $Q\ge m$
for every allowed question. **One finite width again suffices**,
chosen from $H,R,m,\varepsilon,\omega$ before the initial state and
force.

At $H=0$ the answer is simply $G(u_0+d)$. For $H>0$ take the
integrated schedules of Section 4 along meshes tending to zero.
Write $b_i,A_i,F_i$ for the original endpoint, original action and
edited fresh answer on the schedules. Section 4 gives
$$
W_{-1}(b_i-b)\to0,\quad A_i(0,t)\to A_u(0,t),\quad
F_i(\tau,d)\to F(\tau,d)
$$
at every fixed $t$ and every fixed question, since the original and
the corresponding replay are attained. The first two limits at $H$
and continuity of $G$ give reserve at least $m/2+3R$ eventually.

Compute $\eta$ with $m/2$ in place of $m$. Choose $\delta_0>0$ so
that $\omega(h)<\eta$ for $0\le h\le3\delta_0$. Fix a finite grid
containing both endpoints with gaps at most $\delta_0$. For every
pair of grid points at distance at most $3\delta_0$, the limiting
action on that interval is strictly below $\eta$. Convergence at
the grid points transfers all these inequalities simultaneously
to sufficiently fine schedules. Every subinterval of length at
most $\delta_0$ lies in such a grid interval by rounding outwards.
By nonnegativity of the action density the required bound follows
there too.

Thus the finite-schedule reader with $T=H$ and margin $m/2$ works
eventually for these schedules. Some word recurs infinitely often. Choose
it before fixing any question. Along that subsequence the reader's
answer converges by its Lipschitz dependence on $b$, and the
edited value converges for the chosen question. The closed error
bound passes to the limit and holds for every question with that
same word.

For example, take common bounds $\|u_0\|_3\le L$ and
$\sup_{[0,H]}\|f\|_3\le K$ and assume
$$
3\left(\int_0^H W_{-1}(f(t))\,dt+R\right)\le G(u_0)-m.
$$
Section 3 supplies the original, the reserve and all replays.
Every original prefix has discount at least $m$. Hence the
estimate of Section 3 gives $\|u(t)\|_3\le(L+KH)/m^{32}$. Using the weaker
bound $W_0(u)\le8\|u\|_3$ implied by Section 1 and integrating its square gives the
common modulus
$$
\omega(h)=\left(\frac{8(L+KH)}{m^{32}}\right)^2h.
$$
This proves the positive result under the displayed budget. The
obstruction above concerns returns made with instantaneous kicks.

## 7. What a signed observation adds

An intervention may produce a new Fourier coefficient, transport its
effect elsewhere, then leave that coefficient exactly zero. We will
arrange such a return for **both** coefficients directly driven at
longitudinal frequency one. A different coefficient will certify a strict inequality of
fresh $G$. In the transverse experiment a single small nonzero kick
and the whole signed trace will instead determine the scalar profile
from the kick through the horizon.

### Transport in the full equation

Call a field **planar** if it is independent of $z$ and horizontal,
and **vertical** if it is independent of $z$ and points along $e_z$.
Two invariance facts hold on any common interval on which the arcs are defined.

* Planar initial velocity and planar force give a planar velocity.
* If a reference velocity is independent of $z$, a vertical difference
  of initial data and a vertical difference of forces give a vertical
  velocity difference throughout.

Here is a proof that also applies to the unforced futures. The
orthogonal projections onto the two classes act separately on each
Fourier coefficient. Both delete all frequencies with $k_z\ne0$.
On the remaining plane they keep respectively the horizontal or
vertical components. They preserve reality, the divergence condition
and mean zero, contract all the norms in use and commute with heat.
A planar field has planar self-interaction, since adding the
frequencies stays in the plane and pressure projection there preserves
horizontality. Adding a vertical field to a field independent of $z$
changes the self-interaction only by transport of the added field.
The latter cannot differentiate either field in its own direction,
and pressure projection preserves its vertical component.

For the first assertion let $e$ be the part of the velocity $v$
outside the planar class. For the second let $e$ be the part of the
difference from the reference outside the vertical class. In either
case put $w=v-e$. The preceding identities give
$$
e_t=\Delta e+n,\qquad
n=P^\perp\big(B(v,v)-B(w,w)\big),
$$
where $P^\perp$ projects onto the corresponding complementary space. In
the second case $w$ is the reference plus a vertical field, so the
reference self-interaction cancels after projection. The force term
also cancels in both cases. By the nonlinear estimate of Section 1,
$$
W_{-1}(n)\le \big(W_0(w)+W_0(e)/2\big)W_0(e)\le K W_0(e)
$$
with $K$ finite on the compact interval by continuity. Write
$X=W_{-1}(e)$ and $Z=W_1(e)$. Since $W_0(e)^2\le XZ$, the source
costs at most $K^2X+Z$. Integrating the norm inequality for each
heat equation and summing with weight $|k|^{-1}$ gives, from the
initial time $s$ with $e(s)=0$,
$$
X(t)+\int_s^t Z\le\int_s^t(K^2X+Z).
$$
Equivalently one may first sum over finitely many rows and then
increase the sets to all rows, using the same integrable source
bound. Thus $Y(t)=\int_s^t X$ has $Y'\le K^2Y$ and $Y(s)=0$.
Multiplication by $e^{-K^2(t-s)}$ gives $Y=0$, hence $e=0$.

### Scaling only the vertical input

Let $h$ be planar with $G(h)>0$. Add **any** admissible vertical field
$w$ and prescribe **any** continuous $H^5$ vertical force $f$ up to
$H$. The run from $h+w$ reaches $H$ and has a global unforced future
there. Here $h$ evolves by unforced motion throughout.

Indeed choose $\lambda>0$ so small that
$$
3\lambda\left(W_{-1}(w)+\int_0^H W_{-1}(f(t))\,dt\right)<G(h).
$$
By the Lipschitz law,
$G(h+\lambda w)\ge G(h)-3\lambda W_{-1}(w)$.
This leaves a strictly positive margin in the force budget of
Section 3 for $\lambda f$. We obtain a run $v$ from $h+\lambda w$
through $H$ and a global unforced coast from $v(H)$. Write $u(t)=S_t h$.
On both pieces $u$ stays planar and $z=v-u$ stays vertical by the
two invariance facts. Its equation up to switch-off is
$$
z'=\Delta z+B(u,z)+\lambda f,
$$
since $B(z,u)=B(z,z)=0$. After switch-off the last term drops out.

Consequently $u+z/\lambda$ is an arc from $h+w$ driven by $f$, with
unforced arcs of every finite length after $H$. Linear combination
preserves the required regularity. On each such unforced arc use
(2) with its own starting state and zero residual. The price is
zero and the reference discount is positive, so the maximal coast
reaches its far end. This proves globality. The same argument works
from any initial date by translating the clock. It transfers existence
without transferring the numerical margin from the small experiment.

**Strict comparison.** Take the initial date itself as the horizon.
We have just proved $G(h+w)>0$. If $w\ne0$ then
$$
0<G(h+w)<G(h).
$$
At each clock the first invariance assertion keeps the reference
horizontal and the second keeps the difference vertical. In every
Fourier row the two components are orthogonal. Summing the row
norms gives ordered $W_0$ values, strictly ordered at time zero
since at least one row of $w$ is nonzero. By continuity the excess
action is positive on a short prefix and can only increase thereafter.
Taking limits of the prefix discounts proves the claim.

### Two orientations of the same excursion

Take $0\le\tau<H$ and a real $C^1$ profile $a$ on the line. The two velocities
$$
u^X(t)=a(t)e_z\cos x,\qquad u^Y(t)=a(t)e_z\cos y
$$
are sustained by replacing $a$ with $a'+a$ in the respective formulas.
These forces are continuous in the required spatial regularity.
Each wave has zero self-advection, heat rate one, action density
$a(t)^2$, fresh value $\exp(-a(t)^2/2)$ and force size $|a'(t)+a(t)|$
in $W_{-1}$. Insert the same kick
$d=\varepsilon e_x\cos y$ at $\tau$, taking $\varepsilon\ne0$.
Each replay keeps its own original force. At $\tau$ take $d$ as
the planar datum. Its fresh reading is $e^{-\varepsilon^2/2}>0$.
Both original velocities at the kick are vertical, as are their
forces. Vertical scaling therefore gives both replays $v^X,v^Y$
through $H$ with positive terminal readings at every amplitude.
For $a(H)=0$ the original terminal reading is one. The comparison
of Section 3 also gives a quantitative bound in either orientation,
$$
G(v(H))\ge 1-3|\varepsilon|\exp\!\left(\int_\tau^H a(t)^2\,dt\right).
$$

Write $p(t)=e^{-(t-\tau)}$ and $h(t)=\varepsilon p(t)e_x\cos y$.
The parallel replay is exactly $v^Y=u^Y+h$, since neither field
transports the other. In the transverse replay the initial difference
from $h$ and the force difference are vertical. Thus
$v^X=u^X+h+w e_z$ for a scalar $w(x,y,t)$ starting at zero.
Using the full projected equation gives
$$
w_t=\Delta w-\varepsilon p(t)\cos y\,\partial_x w
            +\varepsilon p(t)a(t)\sin x\cos y.
$$
The signed observation $\Theta_a(t,\varepsilon)$ is the normalized spatial
mean of $v^X_z\sin x\cos y$. Put $w_m(t)=\widehat w(1,m,0;t)$.
Expanding the sines and cosines and pairing conjugate rows gives
$$
\Theta_a(t,\varepsilon)=-\tfrac12\operatorname{Im}(w_1(t)+w_{-1}(t)).
$$
The original transverse wave makes no contribution. For
$z_m=w_m/\varepsilon$, $m\in\mathbb Z$, the closed equations are
$$
\begin{aligned}
z_m'&=-(1+m^2)z_m-i\,\mathbf1_{|m|=1}\,p a/4\\
    &\hspace{2em}-i\varepsilon p(z_{m-1}+z_{m+1})/2,\qquad
z_m(\tau)=0 .
\end{aligned}
$$
Indeed the factor $\partial_x$ contributes $i$, multiplication by
$\cos y$ averages the neighbors, and $\sin x\cos y$ has coefficient
$1/(4i)$ at each driven row. Every other longitudinal frequency
evolves separately. All these selected rows are bounded uniformly
in $m,t$ by regularity on the compact interval and fixed nonzero
$\varepsilon$.

### What returns and what remains

Use the heat integral
$$
(\mathcal H_m b)(t)=\int_\tau^t e^{-(1+m^2)(t-u)} b(u)\,du,\qquad
R_a=\mathcal H_1(pa/4).
$$
Suppressing transport of $w$ gives just the direct vertical response
with $z_{\pm1}=-iR_a$ and all other selected rows zero. The horizontal
heat evolution $h$ remains present throughout the experiment.

Set $\gamma=|\varepsilon|(H-\tau)<1$ for the following estimates.
Integrating each row with its heat factor costs at most
$J=\int_\tau^H |pa/4|$ for the source. The neighbor term costs at
most $\gamma$ times the supremum of all row magnitudes. That
supremum is therefore at most $J/(1-\gamma)$. In particular
$$
\sup_{m,t}\left|z_m(t)+i\,\mathbf1_{|m|=1}R_a(t)\right|
\le E,\qquad E=\frac{\gamma J}{1-\gamma}.
$$
These integrations follow by the scalar integrating factor, also
for a continuous row with the stated continuous right derivative.
Indeed subtract the integral of that derivative and apply the
zero right derivative criterion componentwise.

The same estimate on differences with zero source gives uniqueness
among bounded row solutions. Thus superposition in $a$ holds at fixed
kick under the displayed restriction on $\gamma$. The common kick is
applied once in each run. Reflection $z_m\mapsto z_{-m}$ and the map
$z_m\mapsto(-1)^m\overline{z_m}$ both preserve the equations and initial
data. For the second map conjugation reverses the sign of $i$ and
adjacent rows have opposite parity. Uniqueness gives
$$
w_1=w_{-1}=-i\Theta_a,\qquad
\left|\Theta_a/\varepsilon-R_a\right|\le E.
$$

A row at the original frequency receives both driven rows. Integrating
its real part gives the exact identity
$$
\operatorname{Re}w_0(H)
=-\varepsilon p(H)\int_\tau^H \Theta_a(t,\varepsilon)\,dt .
$$
Indeed $e^{-(H-t)}p(t)=p(H)$, and the sum of imaginary parts in the
two neighbors is $-2\Theta_a$. This identity holds even without the bound
on $\gamma$, since it uses just the equation in row zero. Let
$$
M_k(a)=\int_\tau^H e^{k(t-H)} R_a(t)\,dt .
$$
The row at $m=2$ has heat rate five and receives rows one and three.
In its real part, after division by $-\varepsilon^2/2$, the integrand
is $p(H)e^{4(t-H)}(-\operatorname{Im}z_1-\operatorname{Im}z_3)$.
The two source estimates therefore yield
$$
\begin{aligned}
\left|-\frac{\operatorname{Re}w_0(H)}{\varepsilon^2}
      -p(H)M_0(a)\right|&\le p(H)(H-\tau)E,\\
\left|-\frac{2\operatorname{Re}w_2(H)}{\varepsilon^2}
      -p(H)M_4(a)\right|&\le 2(H-\tau)E .
\end{aligned}
$$
For a fixed profile both errors tend to zero with the kick magnitude.

### An exact return in the driven rows

Take $\tau=1/2$, $H=1$ and define
$$
P(t)=\max\{0,(t-\tau)(H-t)\}^{5},\qquad
a_*(t)=4(P''(t)+P'(t)).
$$
The fifth-order zeros at the joins make $P$ four times continuously
differentiable. Use $a_*$ and $a_*'$ as the two profiles. Each profile
and its sustaining force vanish through $\tau$ and again at $H$.
Each force has zero signed impulse on $[\tau,H]$, since each profile
integrates to zero and has zero boundary values.

The direct responses are $pP'$ and $pP''$ respectively, by
differentiation and the zero initial conditions. Both vanish at $H$.
Integration by parts, with no boundary contributions, gives
$$
\begin{aligned}
M_k(a_*)&=(1-k)\int_\tau^H e^{k(t-H)}p(t)P(t)\,dt,\\
M_k(a_*')&=(1-k)M_k(a_*).
\end{aligned}
$$
The integral on the first line is positive. In particular one
**fixed** profile $a_*$ gives $\operatorname{Re}w_0(H)<0$ for every
sufficiently small nonzero kick of either sign even as $R_{a_*}(H)=0$.

We can also set the actual terminal test to zero if we choose the
profile **after** the kick is specified. For sufficiently small
nonzero $\varepsilon$, the two estimates above and the signs at
$k=0,4$ give the following signs of the actual terminal coefficients.
$$
\begin{array}{c|cc}
 &a_*&a_*'\\ \hline
\operatorname{Re} w_0(H)&-&-\\
\operatorname{Re} w_2(H)&+&-
\end{array}
$$
The determinant is strictly positive.

Choose $\delta>0$ in advance so small that
$3\delta(1+J_1+J_2)<1$, where $J_1,J_2$ are the integrals on
$[0,1]$ of the absolute sustaining amplitudes for the two profiles.
Restrict further to $0<|\varepsilon|<\delta$. Let $X,Y$ be the
two terminal tests at this kick. Choose $\alpha,\beta$ so that
$$
|\alpha|+|\beta|=\delta,\qquad \alpha X+\beta Y=0 .
$$
Rescale $(Y,-X)$ if nonzero, and take $(\delta,0)$ otherwise.
The combination $a=\alpha a_*+\beta a_*'$ satisfies
$$
3\left(\int_0^1 |a'+a|+|\varepsilon|\right)<1.
$$
Both orientations start from rest. Thus even the strict force
budget in Section 3 holds for the mixed experiments.
Row uniqueness identifies the selected rows of the transverse
change with the same linear combination of the basis rows. Consequently
$R_a(H)=\Theta_a(H,\varepsilon)=w_1(H)=w_{-1}(H)=0$.
The determinant forces a nonzero real part in $w_0(H)$ or $w_2(H)$.
The original vertical wave vanishes there. Strict comparison with
the horizontal reference now gives
$$
0<G(v^X(H))<G(v^Y(H))=G(h(H))
   =\exp\!\left(-\frac{\varepsilon^2}{2e}\right).
$$

Both the direct and actual tests were nonzero somewhere in the
open interval. Identical vanishing of $R_a$ would force $pa/4=0$
by its differential equation. Identical vanishing of $\Theta_a$ would
keep both driven rows zero. Every remaining row would have only
the neighbor term in its heat integral, so the supremum bound with
zero source would force all rows zero. Both possibilities contradict
the surviving coefficient.

In these two runs the original velocities and forces agree through
the kick and at the horizon, and the remaining signed impulses are
zero. The original profiles of force size, accumulated action and
fresh $G$ agree at every clock. One could even supply the terminal
direct response computed from the original vertical $x$ wave and
both complex driven rows of the edited terminal field. These three
data vanish also in the parallel run, which has no such original
wave and ends at $h(H)$. Thus no exact function of this information
can return the edited fresh $G$, even for this prescribed kick.

### Changing the clock or changing the kick

Return to general $0\le\tau<H$ in the transverse geometry. Fix one
nonzero kick with $\gamma<1$ and compare two profiles $a,b$. Their **whole signed traces** agree on $[\tau,H]$
exactly when the profiles agree there. Indeed subtract the row systems.
Equality of the traces sets both driven differences to zero throughout.
All remaining differences then vanish by the same supremum argument.
The equation in row one forces $p(a-b)=0$ up to $H$, and continuity
includes $H$. Conversely equal profiles give equal rows by uniqueness.

Now fix the observation clock $H$ and vary the kick amplitude. Each
profile and its prescribed force stay fixed across its own replays.
We use $\gamma<1$ for a geometric bound on the remainder.
Define real functions
$$
\begin{aligned}
K^a_{0,m}&=\mathbf1_{|m|=1}R_a,\\
K^a_{j+1,m}&=\mathcal H_m\!\left(
p\,\frac{K^a_{j,m-1}+K^a_{j,m+1}}2\right).
\end{aligned}
$$
Iterating the row integrals gives
$$
\left|z_m(t)-\sum_{j=0}^n(-i)^{j+1}\varepsilon^j K^a_{j,m}(t)\right|
\le \gamma^n E.
$$
The case $n=0$ is the direct estimate, and each subsequent error
comes from the previous error through a transfer of norm at most
$\gamma$. Each step changes the row index by one, so $K^a_{j,m}$
vanishes unless $m+j$ is odd. Taking row one yields
$$
\Theta_a(H,\varepsilon)
=\varepsilon\sum_{k\ge0}(-1)^k\varepsilon^{2k} K^a_{2k,1}(H).
$$

Two profiles agree in this test along nonzero amplitudes accumulating
at zero exactly when every $K^{a-b}_{2k,1}(H)$ vanishes. Indeed, if
a first nonzero coefficient exists, divide the difference through that
order by $\varepsilon^{2k+1}$. The remaining error tends to zero by
the displayed estimate at $n=2k$, contradicting agreement. Conversely
if every coefficient vanishes, the series gives equality at every
nonzero amplitude with $\gamma<1$.

Even a finite list of these tests and coefficients can miss a nonzero
profile. For a bound $|a|\le C$ with $C>0$, restrict the listed
nonzero kicks to $\gamma<1$ and $3|\varepsilon|<e^{-(H-\tau)C^2}$.
The second inequality keeps even the general suffix criterion
of Section 3 available on the entire cap. With $n$ listed numbers choose $n+1$ nonzero $C^1$ pulses of magnitude at most
$C$ in disjoint subintervals of $(\tau,H)$, for example squared
products of the distances to the endpoints inside each interval,
scaled down and extended by zero. The $n$ homogeneous linear
equations for their coefficients admit a nonzero solution. Normalize
its sum of absolute coefficients to one. The combined pulse is
nonzero, respects the cap and gives zero in every listed test by
linearity and uniqueness.

**When one profile starts ahead.** Suppose $a\ge b$ on
$[\tau,d]$ for some $d\le H$, with $a(x)>b(x)$ at some $x<d$
in this interval. Allow arbitrarily many crossings after $d$. Then
$K^{a-b}_{2j,1}(H)>0$ for every sufficiently large $j$. In particular,
every sufficiently small nonzero kick separates the two profiles
at the single clock $H$.

To see this split $a-b=f-g$ into its positive and negative parts.
For either input $h$ put $P^h_{j,m}=K^h_{j,m}+K^h_{j+1,m}$. These
pairs obey the same positive recursion and reach both parities.
Use the clock
$$
 C(u,t)=\int_u^t p(y)\,dy,\qquad V_n(u,t)=C(u,t)^n/n!.
$$
Choose $x<B<d$ and then an integer $M>1$ so large that
$\rho C(B,H)>C(d,H)$, where $\rho=1-1/M$.

For $g$ every pair vanishes through $d$. Bound $P^g_{M,m}$ by
a common constant $A$ on $[d,H]$. Only finitely many rows are
occupied at this order. Dropping the heat factors gives
$P^g_{M+n,m}(t)\le A V_n(d,t)$ there by induction, since integrating
$p(t)V_n(d,t)$ from $d$ gives $V_{n+1}(d,t)$.

For $f$ use $w_m=\max(M-|m|,0)$. Its neighbor average is at least
$\rho w_m$. Every row with $w_m>0$ can be reached from a driven
row by $M$ or $M+1$ steps. Since $f(x)>0$, the positive heat kernels
give $P^f_{M,m}(t)>0$ on $[B,H]$ on each such row. Taking finitely
many minima gives $P^f_{M,m}(t)\ge c w_m$ there for some $c>0$.
With $D=1+M^2$ the next transfers give
$$
 P^f_{M+n,m}(t)\ge c w_m e^{-D(t-B)}\rho^n V_n(B,t).
$$
Indeed keep just the integral from $B$ and use
$e^{-(1+m^2)(t-y)} e^{-D(y-B)}\ge e^{-D(t-B)}$ under the tent.
The heat cost is paid once over the elapsed time. At $m=1,t=H$
the lower bound eventually exceeds the upper bound for $g$, since
the factorials cancel. Taking $M+n$ even removes the second term of
each pair by parity. Subtract and apply the coefficient criterion.

A time trace lets us use the derivative in a driven row. Varying
amplitude at one date combines all transfers of each order into a
single integral measurement. Whether all these terminal measurements
together identify every $C^1$ transverse profile remains open here.
The next experiment restricts the unknown to finitely many modes at
release and observes its unforced evolution.

## 8. What one instant can supply

Look again at the still photograph. Suppose it was made by cutting the domain into slabs perpendicular to $x$ and adding up the momentum in each slab. Even all possible cuts give only the transverse mean
$$
 Pu(x)=\frac{1}{(2\pi)^2}\int u(x,y,z)\,dy\,dz .
$$
Integrating this function between two cuts gives the corresponding slab integral up to the volume normalization. A continuous function is recovered from its averages on shrinking intervals. Can successive time derivatives fill in the missing information?

### Silence at release

Set the elapsed time to zero when the force is switched off. Launch from rest by one kick with velocity
$$
 b e_x\cos y+c e_z\cos x\cos(Ny),\qquad
 N\ge1,\quad bc\ne0,\quad 3(|b|+|c|)<1
$$
for an integer $N$. The bound on the price is independent of $N$, since the four vertical coefficients each have length $|c|/4$ and all key lengths are at least one. Hence we have a global coast. By Section 7 the horizontal part simply decays and the vertical part obeys a linear transport and heat equation. At longitudinal frequency one its rows $z_j(t)=\widehat u_z(1,j,0;t)$ satisfy
$$
 z_j'=-(1+j^2)z_j-\frac{ib}{2}e^{-t}(z_{j-1}+z_{j+1}).
$$
Only longitudinal frequencies $\pm1$ occur in the vertical velocity. Indeed every other longitudinal frequency obeys its own homogeneous system with zero initial data. On each short interval its heat integrals bound the supremum by itself times the interval length times the absolute longitudinal frequency times $|b|$. Subdivide until that factor is below one. The mean is therefore $2e_z\operatorname{Re}(e^{ix}z_0)$.

At release $z_N=z_{-N}=c/4$ and all other $z_j$ vanish. Each row has continuous right derivatives of every order at release by repeated use of the equation. Each differentiation can bring a signal at most one row nearer. In particular
$$
 z_0^{(k)}(0^+)=0\quad(0\le k<N),\qquad
 z_0^{(N)}(0^+)=(-ib/2)^N c/2.
$$
To verify the coefficient, expand each derivative by the product rule and the row equations. A term involving initial row $N$ at order $N$ must take the upper neighbor at every step. Differentiating a scalar factor or taking the diagonal would leave too few steps. The lower neighbor gives the single other path, starting from $-N$. Both have the displayed multiplier. Project the last derivative onto its direction at zero. That real projection stays positive for a short time by continuity. Integrating $N$ times from zero shows that $z_0(t)$ is nonzero throughout a short open interval after release.

Replace $c$ by $-c$. The vertical motion changes sign, so every sufficiently short positive delay separates the means. The opposite vertical components have equal lengths and are orthogonal to the horizontal components row by row. Thus $W_0$, the action and the fresh $G$ agree at all elapsed times, the last by taking the infimum on each suffix. One can prescribe any finite depth of silence by choosing $N$ large enough. The pair can depend on the depth.

### Fix the wind and the dates

We now fix the number of available input modes. Replace the cosine wind by a sine, with a sign chosen so the coupling coefficients are real. Write $B_*>0$ for a budget and fix $r$ with
$$
 0<|r|<1/4,\qquad 6|r|<\min(B_*,1-e^{-B_*}).
$$
For example $(1-e^{-B_*})/12$ works. Fix an integer $m\ge1$. One kick from rest launches the horizontal wind and the variable vertical profile
$$
 u_x(0)=-2r\sin y,\quad u_y(0)=0,\quad
 u_z(0)=-4\cos x\sum_{j=0}^{m} (2j+1)b_j\sin((2j+1)y).
$$

The coefficients $b_j$ are real. No further force acts. We will read a single signed number and its rescaling,
$$
 S(t)=\langle u_z(t),\sin x\rangle=-\operatorname{Im}z_0(t),
 \qquad C(t)=e^t S(t),\qquad L=\lim_{t\to\infty} C(t).
$$
The brackets denote the normalized spatial integral of the product. Every release starts with $S(0)=0$. The horizontal wind is a single wave with a global coast, and the rest of the input is vertical. Thus Section 7 gives a global coast for every $b$. We shall prove that $L$ exists and ask what it saves the observer.

**Recovery.** Give the observer any $m+1$ positive dates in nondecreasing order. A block of $p$ copies of a date $T$ means the $p$ observations
$$
 S(T),\, S'(T),\,\ldots,\, S^{(p-1)}(T).
$$
These observations determine $b$ uniquely. In particular, **the value and the first $m$ derivatives at one positive instant suffice**. If $L$ is supplied separately, any $m$ dates suffice under the same rule. We will prove both assertions by counting the positive zeros of $S$ with multiplicity. A nonzero $b$ has at most $m$ such zeros, at most $m-1$ if $L=0$.

The number of observations without $L$ is sharp. Any $m$ scalar readings fixed in advance, each a derivative of $S$ of any chosen order (including zero) at a positive date, can miss a nonzero input even within the budget below.

**Prescription.** For $0<d_1<\cdots<d_m$ there is one scale $c>0$ such that for every $y\in[-1,1]^m$ there is a unique input with
$$
 L=0,\qquad C(d_i)=c y_i,\qquad
 3 W_{-1}(u(0))< B_*,\qquad G(u(0))>e^{-B_*}.
$$
The price and the action of the whole coast are both below $B_*$. The wind can be fixed before $m$ is chosen. A target of alternating signs puts a zero in every intervening gap, exhausting the count. For $m\ge2$ one can place a sign change arbitrarily late by choosing the input after the dates, even though each such input has only finitely many changes.

### Follow the signed rows

The horizontal velocity is $-2re^{-t}e_x\sin y$. The vertical component evolves by heat and transport in this velocity. In the same notation for its rows as above, multiplication by $2r\sin y$ after $\partial_x$ gives
$$
 z_j'=-(1+j^2)z_j+r e^{-t}(z_{j-1}-z_{j+1}),\qquad j\in\mathbb Z. \tag{4}
$$
There is no truncation. On any $[0,T]$ the rows are bounded uniformly by continuity in $\|\cdot\|_3$. Multiply them by $e^t$, integrate with heat rates $j^2$ and take the supremum $M_T$ of these rescaled lengths. Writing $M_0$ for the initial supremum, we have
$$
 M_T\le M_0+2|r|M_T\int_0^T e^{-t}\,dt,\qquad M_T\le2M_0.
$$
The same estimate on differences proves uniqueness for bounded rows on compact intervals. At $j=0$ the rescaled derivative is bounded by $4|r|M_0 e^{-t}$, proving existence of $L$.

Initially $z_{2j+1}(0)=i(2j+1)b_j$ for $0\le j\le m$. The other positive rows and row zero vanish. Negating the index multiplies the initial row by $(-1)^j$ at index $j$. The transformations $z_j\mapsto-\overline{z_j}$ and $z_j\mapsto(-1)^j z_{-j}$ preserve (4) and the data. Thus the rows stay imaginary with this reflection law. Put $v_j=\operatorname{Im}z_j$ for $j\ge0$. The equation at zero is $v_0'=-v_0-2r e^{-t}v_1$. In every row the coefficient of the next row is nonzero. All rows are smooth for $t>0$ by induction on derivative order in (4).

### A fit that can always be made

For each $k\ge0$ let $U_{jk}(t)$ be the solution on the half-line of indices starting with a unit entry at $k$ and zeros elsewhere. To get these columns, use the same wind and specify the vertical coefficients at $(1,k,0)$ and $(1,-k,0)$ to be $i$ and $(-1)^k i$, using a single entry for $k=0$. Complete by conjugacy at opposite keys. These vertical fields are admissible. By vertical scaling every such coast is global. Take the imaginary parts of the vertical rows to get the desired columns. Finite linear combinations of columns satisfy the same equation. By uniqueness they give the solution with the corresponding initial rows. In particular
$$
 v_i(t)=\sum_{j=0}^{m}(2j+1)b_j U_{i,2j+1}(t).
$$
Thus $S=-v_0$, each of its derivatives at a positive date and the limit $L$ are linear in $b$.

**Every leading square block $(U_{jk}(T))_{0\le j,k\le J}$ is invertible at every $T\ge0$.** A vector in its kernel gives a solution $w$ by taking the corresponding linear combination of the first $J+1$ columns. All rows above $J$ are zero initially. All rows through $J$ vanish at $T$. Put
$$
 \mu=1+J^2+1/2,\qquad M=\sup_{j\ge0,\ 0\le t\le T}e^{\mu t}|w_j(t)|.
$$
This is finite for fixed $T$. In the weighted equation the diagonal is $\mu-1-j^2$. It is at least $1/2$ through $J$, at most $-1/2$ above $J$. Integrate the first group backwards from $T$ and the second forwards from zero. Each exponential kernel has integral at most two. The sum of absolute neighbor coefficients is at most $2|r|$, including at zero. Thus $M\le4|r|M$, forcing $M=0$. The initial vector must vanish.

At each clock solve for $a^J(t)$ and denote the last fitted coefficient by $f_J(t)$,
$$
 \sum_{k=0}^J U_{ik}(t)a^J_k(t)=v_i(t)\quad(0\le i\le J),
 \qquad f_J=a^J_J.
$$
The coefficients are continuous up to release and smooth afterwards by the determinant formula. For $t>0$ the crucial implication is
$$
 f'_J(t)=0\quad\Longrightarrow\quad f_{J+1}(t)=0. \tag{5}
$$
Differentiate the equations for $i<J$. Terms differentiating a column cancel the derivative of the fitted row because every neighbor used in that row already agrees. Thus the first $J$ rows of the matrix annihilate $(a^J)'$. If the last component of this derivative is zero, invert the smaller block to conclude that every component is zero. For $J=0$ this is immediate. The differentiated equation for $i=J$ now forces agreement at $J+1$ because its coefficient is nonzero. Appending zero solves the next fit, proving (5).

Two endpoint facts matter. At release $f_J(0)=v_J(0)$, so **each even fit starts at zero**. Also $f_0=v_0/U_{00}$. Applied to column zero, the rescaled bound for (4) gives
$$
 |e^t U_{00}(t)-1|\le 4|r|\int_0^t e^{-s}\,ds\le4|r|<1.
$$
Thus $L=0$ gives $\lim_{t\to\infty} f_0(t)=0$. This is what the extra limiting datum buys.

### Count the zeros, including repeated dates

Suppose $b\ne0$. Assume either that $S$ has $m+1$ positive zeros or that $L=0$ and $S$ has $m$ positive zeros, in both cases counted with multiplicity. A block of $p$ vanishing observations at $T$ means that $v_0$ vanishes through order $p-1$ there. Solving the equation in row zero for $v_1$ gives vanishing through order $p-2$ if $p>1$. Continue along the rows. At step $j$ the term $v_j'$ consumes one derivative, both lower terms have the required vanishing, and division by the smooth nonzero upper coefficient preserves it. Thus $v_i(T)=0$ for $0\le i<p$. Inverting the successive leading blocks gives
$$
 f_0(T)=f_1(T)=\cdots=f_{p-1}(T)=0.
$$

Here is the counting rule. At level $J$ a block of $p$ copies of a positive date stands for zeros of $f_J,\ldots,f_{J+p-1}$ there. Each gap between two different dates gives one interior zero of $f_{J+1}$ by Rolle's theorem and (5). A repeated block gives $p-1$ copies of that date at the next level, since those zeros are already present. Thus $k$ positive entries give $k-1$ at the next level. At an even level we can prepend the zero at release and gain one more positive entry if $k\ge1$.

Start with $m+1$ positive entries. The release zero gives $m+1$ positive entries at level one. This step uses only finite times.

If we start with just $m$ entries and $L=0$, we get $m$ at level one in the same way. Now $f_0$ tends to zero, so we can use one more gap from the last date to infinity. If $f_0$ is identically zero there, any interior point works in (5). Otherwise choose a point with nonzero value and go far enough that the absolute value has fallen below that one. On the closed interval from the last date to this far point, the absolute maximum is nonzero and interior. Hence $f'_0$ vanishes there. This gives an extra positive entry at level one.

Either way we have $m+1$ positive entries at level one. Each pair of further steps loses only one, since the intervening even level contributes the release zero. At level $2j+1$ there are at least $m+1-j$ entries for $0\le j\le m$. If the largest initially occupied row is $J$, it is one of these odd indices. Yet the fit through $J$ uses exactly the initial coefficients at every clock by linearity and uniqueness. Its last coefficient is a nonzero constant. This contradiction proves both zero counts. Apply them to the difference of two inputs. Equal finite observations supply the positive zeros. Equal limiting amplitudes, when supplied, give the zero limit needed for the second count.

### How large a response can we prescribe?

The linear map from $b$ to $L$ and the $m$ readings of $C$ at distinct positive dates is square. Multiplication by $e^t$ preserves zero multiplicity by the product rule and its inverse. The zero count gives trivial kernel, hence invertibility. The same holds with derivatives in place of repeated dates. The remaining constraint on the size of these targets comes from the budget.

Each odd mode $k=2j+1$ contributes four coefficients of length $k|b_j|$ at keys of length $\sqrt{1+k^2}$. Thus
$$
 3W_{-1}(u(0))\le6|r|+12\sum_j|b_j|.
$$
A whole cube $\max_j|b_j|\le\delta$ with $\delta>0$ fits strictly below $\min(B_*,1-e^{-B_*})$ in this estimate. Section 2 then gives $G(u(0))>e^{-B_*}$. Conversely the price bound alone implies $|b_j|\le B_*$ by retaining a single key and using $\sqrt{1+k^2}\le3k$.

This cube also proves sharpness of recovery without $L$. Any $m$ prescribed derivative readings impose only $m$ linear equations on $m+1$ coefficients. Give all of them target zero and choose a nonzero vector in the kernel. Scale it into the cube. The zero profile and this nonzero profile now give identical answers and both meet the budget.

For prescription at fixed distinct dates, apply the inverse to $(0,y)$ and take one positive scale small enough to put the whole image of the target cube inside the first cube. This proves the claim, including the order of choices.

### When the dates become one

Fix $T>0$ and $m$ distinct real offsets $s_i$. Set $d_i=T+h s_i$ for small $h>0$, so the dates are positive. Let $c_*(h)$ be the supremum of the positive scales in the prescription, requiring **every** target in the cube at that scale. Put $n=m-1$. There are constants $\alpha,\beta>0$, independent of $h$, such that for all sufficiently small $h>0$,
$$
 \alpha h^{m-1}\le c_*(h)\le\beta h^{m-1}.
$$
The argument does not require the supremum to be attained.

To prove this, let $J$ send $b$ to $L$ followed by the $m$ entries $C^{(k)}(T)/k!$, $0\le k\le n$. Recovery makes $J$ invertible. The matrix $V_{ik}=s_i^k$ is invertible too, since a polynomial of degree at most $n$ vanishing at $n+1$ distinct points is zero. For $w_i=C(T+h s_i)$, Taylor expansion gives
$$
 w_i=\sum_{k=0}^n s_i^k h^k C^{(k)}(T)/k!+o(h^n).
$$
Indeed, for $n>0$ integrate the continuous $n$th derivative $n$ times from $T$. Replacing it by its value there leaves error bounded by $|hs_i|^n/n!$ times its oscillation over that interval. For $n=0$ use continuity.

Keep $L$ and transform $w$ to the entries $h^{-k}(V^{-1}w)_k$. Applying the expansion to each input basis column shows that the transformed measurement matrix tends to $J$. Its inverse tends to $J^{-1}$ by the determinant formula.

Write $P_h y$ for the linear solution with $L=0$ and $w=h^n y$. Its transformed targets after the first coordinate are $h^{n-k}(V^{-1}y)_k$. Only the last can survive. Consequently, as a limit of matrices,
$$
 P_h y\longrightarrow (V^{-1}y)_n\,J^{-1}e_{\rm last},
$$
where $e_{\rm last}$ is the last coordinate vector. The last row of $V^{-1}$ and the last column of $J^{-1}$ are both nonzero. The limiting map has rank one.

In particular the entries of $P_h$ are bounded. For some fixed $\alpha>0$, $\alpha P_h y$ fits inside the small admissible cube for all $y$ in the target cube and all sufficiently small $h$. This gives the lower bound. Conversely some entry of $P_h$ has magnitude bounded below by a fixed $\kappa>0$. Choose the coordinate target selecting its column. At any successful scale $c$ the input has to be $(c/h^n)$ times that column by uniqueness. The coefficient bound gives $c\le B_*h^n/\kappa$. Taking the supremum proves the upper bound.

For the three dates $T-h,T,T+h$, the surviving functional is $(y_1-2y_2+y_3)/2$, the quadratic coefficient of the interpolating polynomial at $-1,0,1$. Asking the signal to go down and come back up can cost two powers of the spacing. For these four input modes, a value, a slope and a curvature at $T$ recover the input if we know $L$. If we can also measure the third derivative, we can finish at $T$ without observing the distant future.

The first photograph in this paper specified the entire velocity. The photograph here gives a single signed component of a mean. What it can tell us depends on which motions we have left free and what else we have kept. In particular the counting proof used the last occupied row at release. It gives no such conclusion for an arbitrary profile.

## 9. Demonstration

### Two threads

Lay a line of tracers along the diagonal of a horizontal square. Film
the same line in two fluids. In each, a crest rises, a trough falls
and every tracer comes home. Even with the position of every tracer
in all three coordinates at every instant, **the two films agree**.

Wind back to the greatest excursion. Both fluids are everywhere at
rest. Give them the same push. Let each drive finish its own program
and switch off at the old finishing time. In one fluid the whole
thread now moves in its original horizontal plane. In the other,
the particle that occupied the trough is rising and the one that
occupied the crest is falling. Look down from above and the films
still agree.

We will prove these statements for the two particular particles,
including a lower bound on their vertical speeds at switch-off. Along
the way we give a test for an entire class of drives which needs no
such localization.

### The two exposures

Use the two orientations in Section 7, blue for $X$ and gold for $Y$.
The fluid is periodic. The square only selects the tracers. There
are no walls, free surface or gravity waves. Put
$$
 s=\tfrac12,\qquad H=1,\qquad
 P(t)=-\tfrac85\sin^4(\pi t)\quad(0\le t\le1),\qquad a=P',
$$
extending $P$ by zero. The first two derivatives vanish at both ends.
The drives have vertical components $(a'+a)\cos x$ in blue and
$(a'+a)\cos y$ in gold. At $s$ we have $P=-8/5$, $a=0$ and
$a'+a=32\pi^2/5$. The distinction between a velocity and a drive
is visible even at this instant of complete rest.

A tracer moves with the velocity evaluated at its position. We follow
one lifted period, $-\pi/2\le r\le3\pi/2$. In both originals the path
from $(r,r,0)$ is exactly
$$
 (r,r,P(t)\cos r).
$$
Indeed the first two coordinates stay fixed, so both vertical
velocities there are $a(t)\cos r$. Label $0$ occupies the trough
at $s$ and label $\pi$ the crest.

At $s$ add $4\cos y\,e_x$ in both films. This changes the velocity
instantaneously. The positions are continuous. With $p(t)=e^{s-t}$
the common horizontal velocity is $4p(t)\cos y\,e_x$. For $t\ge s$,
including the entire unforced coast, write
$$
 x_r(t)=r+4(1-p(t))\cos r,\qquad y_r(t)=r.
$$
Integration of the horizontal velocity gives exactly these two
coordinates. Both pushes carry the tracers along lines of constant
$y$. In gold this preserves the spatial factor $\cos y$ of the
drive. Each height follows its unedited history $P(t)\cos r$.
In blue the moving tracers cross the bands of the drive $\cos x$.
If $V$ denotes the blue vertical velocity, its height is
$$
 Z_r(t)=P(s)\cos r+\int_s^t V(x_r(b),r,b)\,db.
$$
Section 7 supplies the replays and their global coasts even for
this kick of four. The vertical velocity is independent of height.
It is continuous along the horizontal path by continuity in $H^3$
and the bound on $W_0$ in Section 1. Thus the integral solves the
tracer equation and the successive integrations give uniqueness.

**Cut at the push.** If we stop both drives at $s$ and give the same
push, both heights stay at $P(s)\cos r$. The horizontal motion is
unchanged. From $H$ onward even the whole velocity field in this
experiment agrees with gold in the preceding one. Yet label $0$
is at height $-8/5$ in one film and zero in the other. The two
positions agree exactly at the labels with $\cos r=0$. A photograph
of the velocity can settle every question about its unforced future
and leave this question about its tracers unanswered.

There are two clocks here. The fresh reading of either early cut is
$e^{-8}$ just after the push and $e^{-8/e}$ at the old finish. Indeed
the shear of amplitude $b$ has reading $\exp(-b^2/2)$, and its
amplitude decays from $4$ to $4e^{-1/2}$ between these dates.

### A test before choosing the particles

In Section 7 the estimate for a small kick used
$|\varepsilon|(H-s)<1$. Here the product is two. We first give
a different argument. Allow $0\le s<H$ to vary with
$$
 19(H-s)^2<8.
$$
Use the same kick of four with **any** $C^1$ profile nonnegative
on $[s,H]$ and positive somewhere before $H$. Our profile qualifies
since $P$ increases strictly between $s$ and $H$. We use $a(H)=0$
to turn a change from the original wave into a difference from the
bare shear.

Use the rows $z_m$ of Section 7, so $4z_m$ is the coefficient of
the blue vertical excess over $a\cos x$ at $(1,m,0)$. All start
at zero and obey
$$
 z'_m=-(1+m^2)z_m-2ip(z_{m-1}+z_{m+1})+\tfrac14pa\,d_m,
 \qquad d_m=-i\,\mathbf1_{|m|=1}.
$$
Transport preserves each longitudinal frequency $k$. Within that
frequency there is at most one solution of the row equations for
given initial rows and source among solutions uniformly bounded
in row and time. Indeed, starting with zero difference, the heat
integral bounds the supremum of the row differences by itself
times $4|k|$ times the length of the interval. Subdivide to make
that factor less than one. Section 7 supplies the uniform bound.
Thus only longitudinal frequencies $\pm1$ occur in the vertical
field. Applying the same uniqueness to $z_{-m}$ and
$(-1)^m\overline{z_m}$ gives
$$
 z_{-m}=z_m,\qquad z_m=(-1)^m\overline{z_m}.
$$

**One signed coefficient suffices.** We claim $\operatorname{Re}z_0(H)<0$.
Write
$R_j=\operatorname{Re} z_j$ at even $j$ and
$I_j=\operatorname{Im} z_j$ at odd $j$. Put
$$
 F=-R_0/(4p^2),\quad M=\max_{[s,H]}|F|,\quad
 Y=\sup_{j\ge2,\ s\le t\le H}|z_j(t)|.
$$
The first two equations give
$$
 R'_0=-R_0+4p I_1,\quad I'_1=-2I_1-2p(R_0+R_2)-pa/4,
$$
so
$$
 F'=F-I_1/p,\qquad F''=(1-8p^2)F+2R_2+a/4 .
$$
We need to control $R_2$ without knowing the slope of $F$.
The combination $R_2-R_0/2$ cancels $I_1$ exactly. It has heat rate
five and source $-2R_0+2p I_3$. The heat integral bounds its magnitude
by $(8M+2Y)/5$, since $|R_0|\le4M$. Thus $|R_2|\le(18M+2Y)/5$.
For $j\ge3$ the row has heat rate at least ten and source
bounded by $4Y$, hence magnitude at most $2Y/5$. Taking the supremum
gives $Y\le6M$ and therefore $F''\ge-19M$.

**Why a lower bound gives a sign.** We can stop the estimate at
any $b\in[s,H]$. Thus, with $M_b=\max_{[s,b]}|F|$,
$$
 F(s)=F'(s)=0,\qquad F''\ge-19M_b\quad\text{on }[s,b).
$$
More generally replace $19$ by $K\ge0$ and put $L=H-s$. We show
that if $KL^2<8$ and $F(H)\le0$, then $F$ vanishes throughout.

Take any prefix ending with $F(b)\le0$ and $M_b>0$. The function
$F(t)+KM_bt^2/2$ is convex there. Its chord gives
$$
 F(t)\le KM_b(t-s)(b-t)/2\le KM_b L^2/8<M_b.
$$
So the absolute maximum is attained at a **negative** peak,
$F(x)=-M_b$. If $u\le x$ on this prefix and $F(u),F'(u)\ge0$,
the supporting tangent at $u$ gives
$$
 -M_b\ge -KM_b(x-u)^2/2,\qquad x-u>L/2.
$$
These arguments use only continuous values and slopes with right
derivatives in the interior and at the left endpoint. Indeed a
continuous function with nonnegative right derivative is nondecreasing.
Add a strictly positive slope, take the maximum on any subinterval
and let the added slope tend to zero.

Put $c=s+L/2$. Taking $u=s$ rules out $F(c)<0$. Let $b$ be the
first date at or after $c$ with $F(b)\le0$, which exists if
$F(H)\le0$. If $M_b>0$, its negative peak must occur after $c$.
Continuity would give a zero between $c$ and that peak, earlier
than $b$. Thus $F$ vanishes through $c$ and $F'(c)=0$. Now apply
the same argument to the whole interval. A negative peak must come after $c$, and taking
$u=c$ places it more than half an interval beyond $c$. This is
impossible.

In our case $F\equiv0$ would give $Y=0$ and then $a=0$ by the
equation for $F''$. Hence $F(H)>0$ and
$\operatorname{Re}z_0(H)=-4p(H)^2F(H)<0$. At wavevector $(1,0,0)$
the real vertical coefficient has dropped strictly below $a(H)/2$.

Now take $a(H)=0$. The edited blue field differs from the gold
shear by a nonzero vertical field. By the strict comparison in Section 7, for
the two films with $s=1/2$ and $H=1$ we have
$$
 0<G(v^X(1))<G(v^Y(1))=\exp(-8/e).
$$
These readings concern the unforced futures starting at the end
of the drives.

### Can the thread miss the field?

At $H$ write the blue vertical velocity as
$$
 V(x,y,H)=2\operatorname{Re}\big(e^{ix}L(y)\big),\qquad
 L(y)=\sum_{m\in\mathbb Z} 4z_m(H)e^{imy}.
$$
The series converges absolutely and uniformly. The two row
symmetries give $L(-r)=L(r)$
and $L(\pi-r)=\overline{L(r)}$.

If every particle on the thread had zero vertical speed, periodicity
would give this for all real labels. Consider $r$ and $-r$. They
sample the same $L(r)$ with phases differing by $2r$. Whenever
$\sin(2r)\ne0$, the two vanishing real parts force $L(r)=0$.
By continuity $L$ vanishes everywhere. Integrating against each
exponential gives zero for every row, contrary to the preceding test.
The argument works for any displacement $x_r=r+d\cos r$, since
the phases at $r$ and $-r$ still differ by $2r$. In particular it
works for $d=4(1-e^{s-H})$. Moreover $x_{\pi-r}(H)=\pi-x_r(H)$,
so the two labels $r,\pi-r$
have opposite vertical speeds. This reflection preserves the
displayed interval. Thus the thread itself must rise somewhere
and fall somewhere, whatever the choice of profile in the test.

**Three tests for return to the shear.** Consider any attained
transverse replay of Section 7, allowing a signed profile and any
kick amplitude. At $H$ each of the following is equivalent to
equality of the whole velocity field with the horizontal shear
$h(H)$.

1. Every vertical Fourier coefficient at $(1,m,0)$ vanishes.
2. Every label on the transported diagonal has zero vertical speed.
3. The fresh reading equals $G(h(H))$.

Indeed the longitudinal support and the two symmetries above use
only the row equations, with $2p$ replaced in the transport term by
$\varepsilon p/2$. Apply them to the total vertical field, whose
source is in row zero. Reality supplies longitudinal frequency $-1$,
so the first test removes the entire vertical field. The calculation
with $r,-r$ gives the first test from the second, whatever heights
the particles have reached. Any surviving vertical field strictly
lowers the reading by Section 7. Conversely the shear passes all
three tests.

For our two films the reflection works throughout the replay. Stop
the row argument at any $t\ge s$. The vertical field still has the two
symmetries, including the background $a(t)\cos x$. Since
$x_{\pi-r}(t)=\pi-x_r(t)$, the vertical speeds are opposite at every
such time. The heights were opposite at the push, so integration gives
$Z_{\pi-r}(t)=-Z_r(t)$. Half the labels determine the entire thread.

### The two lights

We return to the specified excursion. Its two lights are the labels
$0$ and $\pi$. We claim
$$
 Z'_0(1)>1,\qquad Z'_\pi(1)<-1 .
$$
The velocity is continuous through switch-off. Hence the same
strict bounds hold on an open interval about $1$, with
$Z'_\pi(t)=-Z'_0(t)$ throughout. The argument gives no specified
duration for this interval.

What makes the first light convenient is the distance it travels
sideways. Its phase $\theta=x_0(1)=4(1-e^{-1/2})$ is within $0.004$
of $\pi/2$. Thus $|\cos\theta|\le0.004$ and $\sin\theta\ge0.999$.
For the numerical inequalities here it suffices to use
$0.6065\le e^{-1/2}\le0.6066$ and $3.1415<\pi<3.1416$.
The alternating exponential series through degrees five and six
gives the first pair. For the second use
$\pi/4=4\arctan(1/5)-\arctan(1/239)$ by the tangent addition
formula. Integrate the geometric series for $1/(1+x^2)$, keeping
through $x^7$ in each arctangent with error at most $x^9/9$.

At $r=0$ all transverse phases are one. Even rows are real, so
their contribution to the vertical speed is suppressed by the small
cosine. Odd rows are imaginary. To exploit this, remove the common
heat decay and separate the direct response. Set
$$
 \begin{aligned}
 D(t)&=\int_s^t e^{b-t}a(b)\,db,\qquad
 E_m=4z_m/p-Dd_m,\\
 X_m&=|E_m|+D|d_m|,\qquad
 \omega_m=\begin{cases}1&m\text{ odd},\\0.004&m\text{ even}.\end{cases}
 \end{aligned}
$$
The two directly driven rows together give
$$
 \frac{Z'_0(1)}{2p(1)}
 \ge 2D(1)\sin\theta-\sum_m\omega_m|E_m(1)|.
 \tag{6}
$$
Indeed $4z_m(1)=p(1)(E_m(1)+D(1)d_m)$, and taking the real part
after multiplication by $e^{i\theta}$ costs at most the indicated
weight on each error. The problem is to estimate this particular
sum over the entire chain.

**Weights running back from the observation.** Since $D'=-D+a$,
the equation for $E_m$ has damping $m^2$ and source
$-2ip\sum_{j=m\pm1}(E_j+Dd_j)$. We have $D\ge0$, $X_m(s)=0$ and
$$
 X'_m\le -m^2 X_m+2p(X_{m-1}+X_{m+1})+a|d_m|.
$$
At a zero of $E_m$ take the right derivative of its modulus,
which equals the modulus of the right derivative. The rows $X_m$
are uniformly bounded on this interval.

Use $x=1-t$ for time left. To bound the observation give the odd
rows a weight $U(x)$ and the even ones $B(x)$. At zero we need
$U(0)=1$, $B(0)=0.004$. For $0\le x\le1/2$ it suffices that both
weights be nonnegative and
$$
 U'+U\ge qB,\qquad B'\ge qU,\qquad
 q(x)=2.44+3.12x\ge 4e^{x-1/2}.
 \tag{7}
$$
The last inequality follows from convexity and the two endpoint
values. To see the use of the first two, let $W_m$ be the weight
of row $m$. Each neighbor has the other weight. An odd row has
damping at least one and an even row at least zero. Consequently
$W'_m+m^2W_m\ge qW_{m+1}$. Define
$$
 b_m=\int_s^1 q(1-t)W_{m+1}(1-t)X_m(t)\,dt,\qquad
 C=\int_s^1 U(1-t)a(t)\,dt.
$$
Multiply the differential inequality by $W_m(1-t)$ and differentiate
the product. Its own row contributes at most $-qW_{m+1}X_m$.
Each neighbor contributes at most half the corresponding quantity
with positive sign for that neighbor. Integration gives
$$
 0\le\omega_m X_m(1)\le
 (b_{m-1}+b_{m+1})/2-b_m+C|d_m|.
$$
There is no boundary cost at infinity. The $b_m$ are bounded.
For $m\ge2$ their successive differences are nondecreasing, so
$b_{m+1}\le b_m$ for $m\ge1$. A positive difference would persist
and violate boundedness. The same holds on the other tail read
outwards. Summing from $-N$ to $N$ for any $N\ge1$ therefore leaves
a nonpositive boundary contribution. Passing to the limit gives
$$
 \sum_m\omega_m|E_m(1)|+2D(1)\le2C .
$$

**A check of the weights.** The following two quartics suffice.
All terminating decimals in the argument denote exact rationals.
$$
 \begin{aligned}
 U(x)&=1-0.989x+3.951x^2-1.005x^3+7.52x^4,\\
 B(x)&=0.004+2.441x+0.354x^2+2.185x^3+5.835x^4 .
 \end{aligned}
$$
Both are positive by grouping the first two and next two terms
of $U$. To check (7) put $y=1-2x$. In order of increasing $j$,
the coefficients on $x^j y^{5-j}$, $0\le j\le5$, are
$$
 \begin{aligned}
 10^5(U'+U-qB)&:\quad 124,\ 95688,\ 6176,\ 14376,\ 1682028,\ 8400,\\
 10^5(B'-qU)&:\quad 100,\ 1116,\ 4952,\ 1357436,\ 3876712,\ 2400 .
 \end{aligned}
$$
Expansion verifies the identities and all the terms are nonnegative.

It remains to show $1.999D(1)-C\ge0.42$. Use the tangent bound
$e^{-x}\ge e^{-0.3}(1.3-x)\ge0.74(1.3-x)$, where the cubic
alternating sum suffices. Put $J(x)=1.999\cdot0.74(1.3-x)-U(x)$.
Since $a\ge0$ on the suffix,
$$
 \begin{aligned}
 1.999D(1)-C
 &\ge \int_s^1 J(1-t)a(t)\,dt\\
 &= -\frac{501971}{5000000}
   +\frac{585129}{80000\pi^2}-\frac{2256}{125\pi^4}>0.42 .
 \end{aligned}
$$
For the equality, $a$ is the derivative of
$(4/5)\cos(2\pi t)-(1/5)\cos(4\pi t)$. A primitive for
$J(1-t)(\cos kt)'$ is
$$
 \left(J-\frac{J''}{k^2}+\frac{J^{(4)}}{k^4}\right)\cos kt
 +\left(\frac{J'}{k}-\frac{J'''}{k^3}\right)\sin kt
$$
with all polynomials evaluated at $1-t$. Substitution gives the
displayed value. Use $0.1\le\pi^{-2}\le0.103$ for the inequality.

Finally (6) gives
$$
 Z'_0(1)\ge4e^{-1/2}\big(1.999D(1)-C\big)
 \ge4\cdot0.6065\cdot0.42>1.
$$
Reflection gives the opposite speed at $\pi$. Gold has zero vertical
speed and horizontal speed $4e^{-1/2}$ at both lights at switch-off.
Look along the push and the whole gold thread appears to have
stopped. Turn the exposure and we can see how much motion was
hidden in that view.

### One velocity and two permanent heights

Can the entire vertical velocity disappear while a particle still
carries a record of it? Keep the two orientations and the kick of
four. Start the clock at the kick, from rest. We will change the
profile and the date of release.

**Claim.** Fix any sufficiently large $H$. Now specify a distance
$L>0$. There is a signed $C^1$ velocity profile $a$, common to the
two orientations, with $a(0)=0$. Both $a$ and its drive $g=a'+a$
vanish from $H$ onward. In the originals the labeled diagonals agree
at all times. In the replays, at every $t\ge H$, the **entire velocity**
in both fluids is
$$
 4e^{-t}\cos y\,e_x .
$$
Yet the particle starting at the origin has permanent lifted heights
$B<0$ in blue and $A>0$ in gold, with $A-B=L$. Taking $L=1$ makes
the positions distinct even modulo the period.

We will make two pulses. Each by itself erases the vertical velocity
in blue. It leaves a small residual wave in the original. The issue is
whether closing that wave with the second pulse also closes the gap
between the particles.

**A pulse in every row.** Write $p=e^{-t}$ and $D=d/dt$.
Construct the **total** blue vertical coefficients at $(1,\pm j,0)$ in the form
$$
 (-i)^j pY_j,\qquad
 Y_j=\frac{(2p)^j j}{(j!)^2}U_j\quad(j\ge1).
$$
Use $pY_0$ at zero. The row equations are
$$
 Y'_0=-4pY_1+g/(2p),\qquad
 Y'_j=-j^2Y_j+2p(Y_{j-1}-Y_{j+1})\quad(j\ge1).
$$
Read the latter equations **towards** row zero. For $j\ge2$ they give
$$
 \begin{aligned}
 U_{j-1}&=U_j+L_j U,\\
 L_j U&=\alpha_j DU_j+\kappa_j p^2U_{j+1},\\
 \alpha_j&=\frac1{j(j-1)},\qquad
 \kappa_j=\frac4{j^2(j^2-1)} .
 \end{aligned}
 \tag{8}
$$
A last occupied row would immediately excite its neighbor. We need
an infinite family even to make a single pulse.

**Descent lemma.** For each delay $d\ge0$ there are smooth solutions
of (8) vanishing with every derivative off $(d,d+1)$. For every $n$
there is a common bound $M_n$ on $|D^nU_j|$, independent of $j,d$.
Moreover for $r\ge0$ there is a $c_r>0$, also independent of $j,d$,
such that
$$
 c_r e^{-rd}\le \int_d^{d+1} e^{-rt}U_j(t)\,dt\le M_0 e^{-rd}.
 \tag{9}
$$

**Proof.** Set $S_0=1$, $S_{n+1}=k^2 S_n/256$ with $k=n+512$.
For row $m+1$ use the weight
$$
 W_{m,n}=S_n\left(\frac{m!(m+2k)!}{(m+k)!^2}\right)^2.
$$
It is at least $S_n$ and satisfies
$$
 \begin{aligned}
 4(n+1)&\le W_{m,n+1}/W_{m,n}\le k^2/16,\\
 W_{m,n}-W_{m+1,n}&\ge
 \frac{k^2}{4(m+1)^2} W_{m+1,n}.
 \end{aligned}
$$
Increasing $k$ by one multiplies the unsquared factorial ratio by
$(m+2k+1)(m+2k+2)/(m+k+1)^2$, between one and four.
For the second comparison put $x=m+1$. The ratio of the two
weights is $((x+k)^2/(x(x+2k)))^2$. Clearing denominators gives
the bound.

Suppose $|D^n V_{m+1}|\le B W_{m,n}$ and all rows vanish off the
indicated interval. Then $|D^n(p^2 V_{m+1})|\le 2B W_{m,n}$.
Indeed the term with $l$ derivatives on $p^2$ costs at most
$2^{-l}/l!$ times $B W_{m,n}$ by the first comparison and the
product rule. Consequently
$$
 \begin{aligned}
 |D^n L_{m+2}V|
 &\le \frac{k^2/16+8}{(m+1)^2} B W_{m+1,n}\\
 &\le \tfrac12 B(W_{m,n}-W_{m+1,n}).
 \end{aligned}
$$
Thus $(TV)_{m+1}=\sum_{j\ge m+2} L_jV$ has the same bounds with
$B$ halved, by telescoping. Every derivative series converges
uniformly.

For the initial family put $V_j(t)=\beta(t-d)$ in **every** row.
On $0<x<1$ use
$$
 \beta(x)=\exp\big(-4096(1/x+1/(1-x))\big)
$$
and extend smoothly by zero. For $\delta=\min(x,1-x)$ the analytic
formula has modulus at most $e^{-512/\delta}$ on the circle of
radius $\delta/2$ about $x$. Indeed for $|z-b|\le b/2$ with $b>0$,
$\operatorname{Re}(1/z)\ge 1/(8b)$. Apply this at both distances
to the endpoints. Cauchy's estimate gives
$$
 |D^n\beta|\le n!(2/\delta)^n e^{-512/\delta}
 \le (n!)^2/256^n\le S_n.
$$
Now take $U=\sum_{i\ge0}T^iV$. The bounds hold with $M_n=2W_{0,n}$.
Subtract consecutive rows. The initial terms cancel, and the
difference in each subsequent term is the first summand of its
tail. This gives (8).

Finally integrate against $e^{-rt}$. Integration by parts replaces
$D$ by $r$, and multiplication by $p^2$ replaces $r$ by $r+2$.
Hence every iterate has nonnegative integrals at every $r\ge0$.
Uniform convergence justifies each summation. The initial term
alone gives (9) with $c_r=\int_0^1 e^{-rx}\beta(x)\,dx>0$.
The upper bound follows from $M_0$.

### Closing the velocity

We still have to satisfy the equations at one and zero. Write a
subscript $d$ on quantities for one pulse when needed. Put
$$
 \begin{aligned}
 Y_0&=DU_1+2p^2U_2,\qquad I(t)=8\int_0^t p^2 U_1,\\
 a_d&=2p(Y_0+I),\qquad g_d=2p(DY_0+8p^2U_1).
 \end{aligned}
$$
Indeed $Y_1=2pU_1$ and $Y_2=2p^2U_2$, so the formula for
$Y_0$ gives the row at one. The row at zero and $g_d=a_d'+a_d$
follow by differentiation. Both $a_d$ and $g_d$ start at zero.
After $d+1$ the drive and all the blue vertical rows vanish.
The original still has amplitude $2p(t)J_d$, where
$$
 J_d=8\int_d^{d+1}p^2 U_1,\qquad 0<J_d\le 8M_0 e^{-2d}
$$
by (9).

These are the rows of the fluid. To see this, Section 7 supplies the
strong replay to every finite time. Uniqueness on overlaps gives a
single path. Its initial vertical rows are all zero. The constructed
ones are bounded, since $2^j j/(j!)^2\le4(1/2)^{j-1}$ for $j\ge1$.
Subtract the two systems. The source cancels and bounded row
uniqueness gives equality. The test for return to the shear now
applies. The same argument works for any linear combination of
these inputs and their rows, keeping **one** copy of the horizontal
wind.

**What gold retains.** Write $R_j=pY_j$ and put
$C_d=\int_d^{d+1}R_0$. Integration by parts gives
$$
 C_d=\int_d^{d+1}(p U_1+2p^3 U_2)\ge c_1 e^{-d}.
$$
For the impulse $A_d=\int_d^{d+1}g_d$ we obtain, again by parts,
$$
 A_d=2C_d+16\int_d^{d+1}p^3 U_1\ge 2c_1 e^{-d}.
$$
The gold height at label zero is $\int_0^t a_d$. At $t\ge d+1$
this equals $A_d-a_d(t)$ by the drive equation. Thus when we close
the original wave the combined impulse will be precisely the gold
height.

**What blue retains.** Label zero moves along $y=0$ with
$x=X(t)=4(1-p(t))$. Its vertical speed is
$$
 V_d(t)=2\operatorname{Re}\left[
 e^{iX(t)}\left(R_0(t)+2\sum_{j\ge1}(-i)^j R_j(t)\right)\right].
$$
The factor of two inside the brackets accounts for the two
transverse frequencies. The one outside includes the conjugate
longitudinal band. This is a
material observation since the vertical velocity is independent of
height. The horizontal path stays fixed as the drive varies, so
this speed too is linear in the input.

For $t\ge0$ write $K=M_1+2M_0$. The formulas give
$$
 |R_0|\le Kp,\qquad \sum_{j\ge1}|R_j|\le 8 M_0 p^2.
$$
As $|\cos X-\cos 4|\le 4p$, we get
$$
 |V_d-2\cos(4) R_0|\le (8K+32M_0)p^2.
$$
The speed vanishes off the pulse. Its entire contribution to
height is therefore
$$
 B_d=\int_d^{d+1} V_d
 \le 2\cos(4)c_1 e^{-d}+(8K+32M_0)e^{-2d},
$$
where we used $\cos 4<0$. The particle has already crossed into a
band with the opposite sign by the time a late pulse arrives.

**Two pulses.** Take $d=H-1>1$. For every quantity linear in the
input form the difference
$$
 [Q]_d=J_0 Q_d-J_d Q_0.
$$
In particular $[J]_d=0$. Use $a=[a]_d$ and $g=[g]_d$.
From $H$ onward both are zero. Both fluids reach every clock
and at $t\ge H$ have exactly the stated shear, with common fresh
reading $\exp(-8e^{-2t})$.

For all sufficiently large $d$ we have
$$
 [B]_d<0<[A]_d .
$$
Indeed the late contributions, multiplied by the fixed $J_0>0$,
have the indicated signs with magnitudes bounded below by a
positive constant times $e^{-d}$ for large $d$. The early
contributions cost at most $8M_0e^{-2d}$ times their fixed
magnitudes. These differences give the two permanent heights.
At time one the combined profile equals $-2p(1)J_dJ_0<0$.
Its integral up to release is positive, so it changes sign.

Finally multiply the vertical input in both orientations by
$L/([A]_d-[B]_d)$. This gives the prescribed separation with the
same push and the same dates. The unedited diagonal still follows
$(r,r,\cos r\int_0^t a)$ in either original, with $a$ now including
this multiplier.

All three tests for return to the shear succeed. Even a film of
the velocity from release onward cannot give the distance between
the two particles. The choice of profile used the prescribed kick.
Changing that kick changes the equations we solved in (8).

## 10. Methodology

This section awaits the account of our methods.
