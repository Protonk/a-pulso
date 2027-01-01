# A pulso: What if we turned the force off?

Adam (adam@adampunk.com)

**Abstract.** We characterize continuation to a finite time $T$ for incompressible Navier–Stokes flow on the three-dimensional torus. The $H^5$ velocity $u$ is continuous in $H^3$ on $[0,T)$ and the prescribed force is continuous in $H^5$ on $[0,T]$. Both are mean-zero and divergence-free.

Fix $0\le r<T$. For each Fourier mode write $e$ for its squared amplitude and $w$ for the nonlinear contribution to $e'$. At time $t\in(r,T)$ select the modes with positive net nonlinear work since $r$, $e(t)>e(r)$, $w(t)<0$ and $e'(t)<0$. Sum the smaller of the two loss rates $-w(t)$ and $-e'(t)$ over these modes. The flow reaches $T$ exactly when this sum times $\sqrt{T-t}$ tends to zero as $t\uparrow T$.

For smooth initial velocity and jointly smooth force, the test characterizes the existence of spatially periodic velocity and pressure jointly smooth in space and time on $[0,T]$. At an attained $T$, Toromi's lifetime observable $G(u(T))$ is positive exactly when the unforced flow from $u(T)$ remains smooth forever.

We construct two flows with different forcing and tracers starting at the origin. From switch-off onward the velocity fields agree everywhere and the tracers stay one unit apart in height.

> “Back and forth. Back and forth. Tidal wave!”\
> \- Calvin, experimenting on boundary conditions.\
> Bill Watterson, *Calvin and Hobbes*. October 7th, 1986

## 0. Introduction

Sections 1, 2 and 3 can be read independently. Begin with the
proofs about switching off a force, Freeboard and its water experiments,
or the instructions for reproducing the work. To try the game of
§1.42, [deal the cards](https://protonk.github.io/a-pulso/ace/).

§1 Switching off the force in Navier–Stokes flow

§2 Freeboard and Waterworks

§3 Methodology and replication

§4 Sources

**Proof steps.** The first page of §1 gives the problem and a map
of the argument. Each numbered step fits on one page. Two consecutive
steps share a page when they are best read together. For example,
§1.3.2 is the second step of the third group. It gives a price that
§1.3.3 uses on the same page.

The numbers in the text lead to the corresponding pages. Numbers in
parentheses refer to equations. Links marked with an A and six digits
lead to the On-Line Encyclopedia of Integer Sequences (OEIS).

**What is smooth?** We mean $C^\infty$ in the variables of the
object named. For initial velocity these are the space coordinates.
For a single Fourier coefficient the variable is time.
The [Clay problem, (11)](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf)
requires joint smoothness of velocity and pressure through time zero.
Our arcs start with the weaker requirements of §1.1.1. See §1.28.3
for the upgrade on an attained interval and a shear that tests the
initial date. A kick supplies a new initial value.

## 1. Switching off the force in Navier–Stokes flow

On the three-dimensional torus, edit a velocity and keep
the prescribed force. Does the motion reach $H$? If so, does
it last forever unforced from there? Our reading $G$ is
positive exactly for an infinite coast.

§1.1 The question at a clock

§1.2 A coast and a kick

§1.3 A force and a change of history

§1.4 From schedules to the forced experiment

§1.5 What the future remembers

§1.6 What finite precision changes

§1.7 What a signed observation adds

§1.8 What one instant can supply

§1.9 Tracer velocities at release

§1.10 Half a movie and one height

§1.11 Playing a flow back to itself

§1.12 The unforced reading from forced runs

§1.13 While a transfer is still in progress

§1.14 What passes through a growing row?

§1.15 What must shrink for the slope to rise?

§1.16 When does a donor help a growing row?

§1.17 Must the recipient be empty?

§1.18 A decision without its direction

§1.19 How often can one row change sides?

§1.20 What can a row do at zero net work?

§1.21 What if we let go just before the stop?

§1.22 What does a difference need from the agreement?

§1.23 How far can a cancellation continue?

§1.24 What does a return cost?

§1.25 Which products must replace what heat removes?

§1.26 Can the same rows cancel everywhere?

§1.27 How many rates must act together?

§1.28 How many derivatives can vanish together?

§1.29 Can a product return without its inputs?

§1.30 How many ways of returning are needed?

§1.31 Which cancellations last a whole coast?

§1.32 Who supplies both inputs?

§1.33 Can every relay use fresh inputs?

§1.34 How far to mark a return?

§1.35 What can the remainder still change?

§1.36 What can a finite part settle?

§1.37 How far away can the answer be?

§1.38 Which choices have to recur?

§1.39 What can we do with a limiting velocity?

§1.40 Can the supply keep changing lines?

§1.41 Can we start again at every cut?

§1.42 Where can the ace play?

### 1.1. The question at a clock

#### 1.1.1. The problem at an attained instant

Stop the film at a frame in which the water is still. If we leave it alone from here on, it will stay still. Wind back a little. Give the water one push, let everything that was going to act on it act on it again, and stop at the same clock time. What will the water do if we leave it alone **now**?

We can answer the first question with a photograph of the velocity. We shall find out how much of the film the second question can require.

Fix a time $H\geq0$. Our prescription for the force uses the clock. We can play it twice, even when the second velocity differs from the first. We make no assumption that a strong solution continues to every requested date. For each run we first ask **did it reach $H$?** If so we can ask **would the unforced flow from there last forever?** A single real number at the attained state will answer the second question. Our separating examples will distinguish the *sizes* of the readings in cases where both unforced flows last forever.

Work on $(\mathbb R/2\pi\mathbb Z)^3$ with normalized volume and viscosity one. A state is a real, mean-zero, divergence-free velocity of class $H^5$. Write $\xi=(x,y,z)$ and use $e_x,e_y,e_z$ for the coordinate unit vectors. In the expansion $u(\xi)=\sum_{k\in\mathbb Z^3}\widehat u(k)e^{ik\cdot\xi}$ call $k$ a key and its term a Fourier row. Opposite keys have conjugate coefficients and $k\cdot\widehat u(k)=0$. Count both members of each pair. Use Euclidean length for keys and coefficients. Write
$$
 \|u\|_s^2=\sum_{k\ne0}|k|^{2s}|\widehat u(k)|^2,\qquad
 W_j(u)=\sum_{k\ne0}|k|^j|\widehat u(k)|.
$$
Thus $\|u\|_0$ is the root mean square speed. Summing the coefficient lengths gives $|u(\xi)|\le W_0(u)$ everywhere. Under $u(\xi)\mapsto n u(n\xi)$ for a positive integer $n$, both keys and coefficients scale by $n$, so $W_{-1}$ stays fixed.

Let $\Pi$ project each nonzero row orthogonally onto $k^\perp$, dropping the mean. On mean-zero fields the part removed is a periodic gradient, since each discarded coefficient is parallel to $k$. This eliminates the pressure gradient from the equation. With projected force $f$ the Navier–Stokes equation is
$$
 u'=\Delta u+B(u,u)+f,\qquad B(u,v)=-\Pi[(u\cdot\nabla)v].
$$
An **arc** on $[s,t]$ takes state values, is continuous there in $\|\cdot\|_3$, and satisfies this equation in every row by right derivatives on $[s,t)$. We can therefore join arcs that meet. A jump requires us to specify two states at the join.

#### 1.1.2. Start a new clock at switch-off

Use $t$ for the clock on the film. From a state $a$ let $S_h a$ be its unforced evolution for elapsed time $h$. This second clock starts at zero every time we pose the question. Write $T_a$ for the maximal unforced lifetime. The attained times are $0\leq h<T_a$. Put
$$
 \begin{aligned}
 A_u(s,t)&=\int_s^t W_0(u(r))^2\,dr,&
 q_u(s,t)&=\exp[-A_u(s,t)],\\
 I_a(h)&=A_{S_\cdot a}(0,h),&
 G(a)&=\inf_{0\leq h<T_a}\exp[-I_a(h)].
 \end{aligned}
$$
Call $A$ the **action** and $q$ the **discount**. Actions add across successive pieces and discounts multiply. Why square $W_0$? On an attained interval $[0,t]$ rescale the path as in §1.1.1 by $u_n(r,\xi)=n u(n^2r,n\xi)$. The factor $n^2$ in $W_0^2$ cancels the change of time, giving $A_{u_n}(0,t/n^2)=A_u(0,t)$.

At an attained clock $t$ the **fresh reading** is $G(u(t))$. If we start measuring action at time zero, the **discounted reading** is
$$
 Q(t)=q_u(0,t)G(u(t)).
$$

On a path with jumps sum the actions of the pieces and keep the two fresh readings at a jump separate. A missing endpoint has no reading.

We use the following unforced laws from Toromi (§4). Every state starts a unique maximal strong flow of positive lifetime. On each attained prefix it is an arc with $f=0$. For $0\le h<T_a$ and $s\ge0$, the restarted flow from $S_h a$ reaches $s$ exactly when $h+s<T_a$. In that case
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
For a global flow $-\log G(a)$ is the entire remaining unforced action. At a finite maximal endpoint the discount tends to zero. Then $G(a)=0$ whatever the duration. At rest $G(0)=1$. Any nonzero state has positive $W_0$ on a short interval by continuity, so its reading is strictly below one.

#### 1.1.3. The price of a residual

Toromi's comparison laws (§4) allow us to use a reference motion even when we do not yet know how far the unforced motion will go. A bound on the error in the reading will be called a **price**.

For a reference arc $V$ on $[0,h]$ write $\rho=V'-\Delta V-B(V,V)$ row by row. The residual $\rho$ need only be given by its coefficients. Require a continuous nonnegative $r$ on $[0,h]$ that bounds every finite partial sum in $W_{-1}(\rho)$ on $[0,h)$. This **residual bound** must cover even frequencies missing from $V$. Put $p(t)=q_V(0,t)$. The residual bound costs $3\int_0^h p r$. The comparison laws are
$$
 \begin{aligned}
 |G(a)-G(b)|&\le 3W_{-1}(a-b),\\
 |G(a)-p(h)G(V(h))|&\le 3W_{-1}(a-V(0))+3\int_0^h p(t)r(t)\,dt.
 \end{aligned}
$$
Only the reference needs to reach $h$ in the second inequality.

Suppose one piece has ended with state $b$ and discount $p_*$, and the next piece starts from $c$. The first inequality charges for the change at the join,
$$
 p_* |G(c)-G(b)|\le 3p_* W_{-1}(c-b).
$$
The rest of the estimate on the second piece also carries the factor $p_*$, since successive discounts multiply. This is the price we shall pay when a kick separates the end of one piece from the beginning of the next.

#### 1.1.4. Pair the two transport terms

Toromi's lattice bound $\sum_{k\ne0}|k|^{-4}\le2519/150$ and Cauchy–Schwarz give $W_j(u)\le5\|u\|_{j+2}$ whenever the right side is finite. In particular $W_{-1},W_0,W_1$ are continuous on arcs and $W_0^2\le W_{-1}W_1$. The heat operator $e^{t\Delta}$ multiplies row $k$ by $e^{-t|k|^2}$. It contracts each of these norms and gains one Sobolev derivative at cost at most $t^{-1/2}$ for $t>0$, by bounding $\sqrt t\,|k|e^{-t|k|^2}$ by one.

To price the nonlinearity, consider a row $k=l+m\ne0$. Since $l\cdot\widehat u(l)=0$, we can replace $m\cdot\widehat u(l)$ by $k\cdot\widehat u(l)$. Hence $W_{-1}(B(u,v))\le W_0(u)W_0(v)$. There is a useful saving when we take both orders together. Split the two input vectors into components parallel and perpendicular to $k$. After projection and division by $|k|$ the two terms have total length bounded by
$$
 |u_\parallel||v_\perp|+|v_\parallel||u_\perp|\le |u||v|.
$$
Here the letters on the right denote the individual input vectors $\widehat u(l),\widehat v(m)$. Summing over the pairs gives the first bound below. Setting the two inputs equal gains a factor of one half for the self-interaction, which gives the second bound.
$$
 \begin{aligned}
 W_{-1}(B(u,v)+B(v,u))&\le W_0(u)W_0(v),\\
 W_{-1}(B(u+w,u+w)-B(u,u))&\le W_0(u)W_0(w)+\tfrac12W_0(w)^2.
 \end{aligned}
$$

#### 1.1.5. Integrate the difference of two arcs

Suppose two arcs $U,V$ are defined on a common interval starting at zero. Their forces may share any common part. Let $r$ bound the remaining difference in the sense of §1.1.3. Write
$$
 x=W_{-1}(U-V),\quad y=W_0(U-V),\quad z=W_1(U-V),\quad a=W_0(V).
$$
We claim that for all $s\le t$ in the interval
$$
 x(t)+\int_s^t z\le x(s)+\int_s^t (ay+y^2/2+r).
$$

Write $w=U-V$ and let $b_k$ be the coefficient of the difference of the two nonlinear terms plus the difference of the forces. For $k\ne0$,
$$
 \partial^+ |\widehat w(k)|\le -|k|^2 |\widehat w(k)|+|b_k|.
$$
At a zero of the coefficient the derivative of the length from the right is the length of the derivative. Divide by $|k|$, take a finite sum and use §1.1.4 to bound the contribution of the $b_k$ by $ay+y^2/2+r$.

A continuous function with upper right derivative bounded by a continuous $g$ increases by at most the integral of $g$. Subtract that primitive and an arbitrarily small positive linear slope. The result decreases immediately to the right of each clock before the endpoint, so its minimum on any closed subinterval occurs at the right endpoint. Now let the slope decrease to zero.

Integrate the finite inequality this way and increase the finite sets to all rows. The continuous bounds $z$ and $ay+y^2/2+r$ dominate the integrals. This proves the claim using only the row equations for the difference.

#### 1.1.6. Stop at the first contact

The estimate on the difference of the velocities must cover the change in the discount as well. Keep $x,y,z,a,r$ from §1.1.5.

Let $q(t)=q_U(0,t)$ and $p(t)=q_V(0,t)$. While $x\le1/3$ throughout $[0,t]$, Toromi's stopped comparison gives
$$
 |p(t)-q(t)|+3p(t)x(t)
 \le 3x(0)+3\int_0^t p r. \tag{1}
$$

To see the constant, put $D=|p-q|$. Since $p'=-a^2p$ and $q'=-W_0(U)^2q$,
$$
 (p-q)'=-W_0(U)^2(p-q)+p\big(W_0(U)^2-a^2\big).
$$
The first term cannot increase $D$. The inequality $|W_0(U)-a|\le y$ bounds the upper right derivative of $D$ by $p(2ay+y^2)$, including at a zero of $D$. The increment bound of §1.1.5 gives the upper right derivative bound $-z+ay+y^2/2+r$ for $x$. Thus the upper right derivative of $D+3px$ is at most
$$
 p(-3z+5ay+\tfrac52 y^2-3a^2x+3r)\le p(-z/12+3r).
$$
Indeed $y^2\le xz\le z/3$ and $5ay\le5a\sqrt{xz}\le3a^2x+25z/12$. Integrating as in §1.1.5 proves (1), including the clock of first contact with $1/3$.

#### 1.1.7. A small initial norm guarantees a global coast

The smallness condition is $W_{-1}(a)\le1/3$. It allows arbitrarily
large $W_0(a)$. For example, $a=(n/3)e_y\cos(nx)$ has
$W_{-1}(a)=1/3$ and $W_0(a)=n/3$ for every positive integer $n$.

Along the unforced flow put $X=W_{-1}$ and $Z=W_1$. Use §1.1.5 with $U=S_\cdot a$, $V=0$ and $r=0$. Before discounting, comparison with rest gives
$$
 X(t)+\int_s^t Z\le X(s)+\tfrac12\int_s^t W_0^2.
$$

Suppose $X(0)=b\le1/3$. Up to a first contact of $X$ with one, interpolation gives $W_0^2\le XZ\le Z$. Consequently
$$
 X(t)+\tfrac12\int_s^t Z\le X(s).
$$
Taking $s=0$ excludes contact. The inequality now holds on every attained prefix. It makes $X$ nonincreasing and gives $\int_0^t Z\le2b$. Interpolate again, now using $X\le b$, to obtain
$$
 I_a(t)=\int_0^t W_0^2\le b\int_0^t Z\le2b^2.
$$
By §1.1.2 the uniform action bound excludes finite breakdown. Taking the infimum of the discounts then gives
$$
 1-G(a)\le 1-e^{-2b^2}\le 2b^2.
$$
We shall use the quadratic loss near rest when a linear price would be too large.

#### 1.1.8. Calibrate the reading on one wave

Consider a state $b$ supported on a single pair of opposite keys $\pm k$. Both coefficient vectors are perpendicular to $k$. Every product in $(b\cdot\nabla)b$ therefore vanishes. The same holds after heat evolution, so the exact unforced solution for all $h\ge0$ is
$$
 S_h b=e^{-|k|^2h}b.
$$
$W_0$ decays by this same factor. Integrate its square and use $W_{-1}(b)=W_0(b)/|k|$ to obtain
$$
 I_b(h)=\frac{W_0(b)^2}{2|k|^2}(1-e^{-2|k|^2h}),\qquad
 G(b)=e^{-W_{-1}(b)^2/2}.
$$

For a cosine with real vector amplitude $c$, each coefficient is $c/2$. A sine has the same two lengths. Thus $W_0=|c|$ in either case, and the formula for $G$ also covers a combination of polarizations on the same pair.

### 1.2. A coast and a kick

#### 1.2.1. Keep the signed changes

There are two instructions. To **coast** for $h\ge0$ from $u$, check $h<T_u$, move to $S_h u$ and add $I_u(h)$ to the action. To **kick** by a state $d$, add it to $u$ at the current clock and leave the action unchanged. A list is a prescription. A history is a list that has actually run from its initial state. A cut records a position in the list, even if several instructions share a clock.

Start at $a$ with zero action. End at $b$ with action $A$ and discount $p=e^{-A}$. At kick $i$ call the two states $u_i^-,u_i^+$, the increment $d_i$ and the discount $p_i$. It includes every coast up to the kick. Write $\Delta_i=p_i(G(u_i^+)-G(u_i^-))$. Then
$$
 \begin{aligned}
 pG(b)-G(a)&=\sum_i\Delta_i,\\
 |pG(b)-G(a)|&\le\sum_i|\Delta_i|\le C,\qquad
 C=3\sum_i p_i W_{-1}(d_i).
 \end{aligned}
$$
Indeed a coast from $u$ with prior discount $p_*$ gives
$$
 p_* e^{-I_u(h)}G(S_h u)=p_*G(u)
$$
by restart (§1.1.2). Thus $Q$ stays constant there. At each kick it changes by exactly $\Delta_i$. Telescope over the kicks and apply §1.1.3 with $u_i^+-u_i^-=d_i$. A kick and its immediate inverse cancel in the signed sum. The price charges for both.

#### 1.2.2. A guarantee before the first instruction

The price $C$ in §1.2.1 uses all the discounts along a history. First see what it buys at the end of an **attained** history from $a$ to $b$, of total action $A$ and discount $p=e^{-A}$.

If $m=G(a)-C>0$, then $pG(b)\ge m$ by the balance. Hence $G(b)>0$ and the entire unforced future from $b$ is available. For **every** $\sigma\ge0$,
$$
 m\le pG(b)\le e^{-A-I_b(\sigma)},\qquad A+I_b(\sigma)\le-\log m.
$$

Now start with just a list of instructions. Suppose the kicks satisfy
$$
 3\sum_i W_{-1}(d_i)<G(a).
$$
For any nonnegative coast lengths the finite list runs to completion. Indeed every attained prefix has paid at most the displayed sum, since its discounts are at most one. The argument above gives a global unforced future at the end of that prefix. Thus any next coast is available, and a kick can always be added. Induction starts with the empty prefix.

#### 1.2.3. Restore the photograph

Let $a=e_y\cos x$. Coast for $h=\log 2$, then kick by $a/2$.
The coast halves the amplitude. Its action is $(1-1/4)/2=3/8$.
Using §1.1.8, follow the velocity, discount $p$, fresh reading $G$
and discounted reading $Q=pG$ through both operations.
$$
\begin{array}{lcccc}
 &u&p&G&Q\\
 \text{start}&a&1&e^{-1/2}&e^{-1/2}\\
 \text{after the coast}&a/2&e^{-3/8}&e^{-1/8}&e^{-1/2}\\
 \text{after the kick}&a&e^{-3/8}&e^{-1/2}&e^{-7/8}
\end{array}
$$
The coast raises $G$ and leaves $Q$ fixed. The kick restores
the photograph and its fresh reading. It lowers $Q$.
Since $W_{-1}(a/2)=1/2$, §1.2.1 gives
$$
 0<e^{-1/2}-e^{-7/8}\le\tfrac32 e^{-3/8}.
$$

The loss in $Q$ is about $0.190$. The price is about $1.031$.
Here the price exceeds the entire initial reading, and yet
the restored wave has a global unforced future.

For any wait $h>0$, kick by $(1-e^{-h})a$ to restore the same photograph. With $p=\exp[-(1-e^{-2h})/2]$ the same comparison gives
$$
 0<(1-p)e^{-1/2}\le3p(1-e^{-h}).
$$

#### 1.2.4. Ensure that a coast reaches its end

Take $V,p,r$ as in §1.1.3 on $[0,h]$ and start a true coast at $a$. Put $x(t)=W_{-1}(S_t a-V(t))$ where defined and $q(t)=e^{-I_a(t)}$. Define the total price
$$
 E=3x(0)+3\int_0^h p r.
$$
If the total price is less than the discount retained by the reference, the coast exists all the way to $h$ and we can compare both velocities there.
$$
 E<p(h)\quad\Longrightarrow\quad
 h<T_a,\qquad |q(h)-p(h)|+3p(h)x(h)\le E. \tag{2}
$$
Indeed $3x(0)\le E<p(h)\le1$. Apply §1.1.6 while $x\le1/3$, using the residual of the reference to bound the difference of forces. At a first contact with $1/3$ on the common interval, the left side of (1) would be at least the reference discount there, hence at least $p(h)$. Its right side is at most $E$. So (1) holds throughout the common interval and $q\ge p(h)-E>0$. Failure at or before $h$ would force $q$ to tend to zero by §1.1.2. This proves (2).

#### 1.2.5. Test the far end even if arrival is uncertain

A **terminal test** is a real function of the endpoint state. For estimates we discount its value on arrival and assign zero on failure. We always retain the attainment question.

Call a test $\phi$ **stable** if it takes values in $[0,1]$ and
$|\phi(a)-\phi(b)|\le3W_{-1}(a-b)$. Both $G$ and the constant one qualify. For $h\ge0$ define
$$
 K_h\phi(a)=
 \begin{cases}
 e^{-I_a(h)}\phi(S_h a),&h<T_a,\\
 0,&h\ge T_a .
 \end{cases}
$$

Use the reference $V$ and $p,r,x,q,E$ of §1.2.4. For **every** stable test, with no smallness condition on the price,
$$
 |K_h\phi(a)-p(h)\phi(V(h))|\le E. \tag{3}
$$
We distinguish three cases according to the separation $x$ and whether the coast arrives.

**Threshold reached.** If $x(0)\ge1/3$, both weights start at $1\le E$. Otherwise at first contact with $1/3$, (1) gives $\max(p,q)\le |p-q|+p\le E$. The weights can only decrease. Both discounted answers lie in $[0,E]$, including the zero assigned on failure.

**Below threshold, arrival missing.** As $t\uparrow T_a\le h$, $q(t)\to0$. Thus (1) gives $p(h)\le p(T_a)\le E$. The coast contributes zero by convention.

**Below threshold, both arrive.** Add and subtract $p(h)\phi(S_h a)$. Stability bounds the left side of (3) by $|q(h)-p(h)|+3p(h)x(h)\le E$ by (1).

#### 1.2.6. Carry the test backwards through a list

Given a stable $\phi$, the test $K_h\phi$ is itself stable. It takes values in $[0,1]$. To compare two initial states $a,b$, suppose the coast from $b$ reaches $h$. Use that coast as $V$ in (3) of §1.2.5. Its residual is zero, so
$$
 |K_h\phi(a)-K_h\phi(b)|\le3W_{-1}(a-b).
$$
If only the coast from $a$ arrives, interchange the inputs. Two failures give equal extended values. A common kick preserves stability by translation.

For any finite remaining list $C$, let $J_C(a)$ be its final discounted $G$ starting from $a$ with discount one, extended by zero on failure. Start with $G$ at the end of the list. Reading backwards, a coast applies $K_h$ to the current test and a kick translates its input. Thus $J_C$ is stable **for every list**. In particular,
$$
 |J_C(a)-J_C(b)|\le3W_{-1}(a-b).
$$
In (3) we can use $J_C$ as the terminal test. A long sequence of later interventions still costs just three times the original discrepancy. This is where we use a price for a join to reason about changing the past.

### 1.3. A force and a change of history

#### 1.3.1. Prescribe the force and choose the edit

Let $H\geq 0$ and prescribe a state-valued force $f$ on $[0,H]$,
continuous in $H^5$. The force at any date is fixed before we
choose an intervention. Write
$$
\mathcal N(a)=\Delta a+B(a,a),\qquad X(a)=W_{-1}(a).
$$
As in §1.1.1 an arc $u$ takes state values on its closed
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

#### 1.3.2. Price the part already travelled

Suppose $u$ has reached $b\leq H$ from $x$ at zero. For
$0\leq s\leq t\leq b$,
$$
|Q_u(t)-Q_u(s)|
\leq 3\int_s^t q_u(0,r)X(f(r))\,dr.
$$
Indeed, use the residual comparison of §1.1.3 starting from
$u(s)$ with reference path $h\mapsto u(s+h)$ on $[0,t-s]$.
The initial error is zero. The residual is $f(s+h)$ and its bound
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

#### 1.3.3. Reserve a kick before choosing it

Before constructing a solution we can bound the discount of every prefix that does exist. Let $x$ be the initial state at time zero and let $f$ be the force prescribed through $H$.

Fix $m>0$ and $R\geq0$. We will call
$$
3\left(\int_0^H X(f(r))\,dr+R\right)\leq G(x)-m
$$
the *force budget*. On every attained prefix the price in §1.3.2
gives
$$
q_u(0,t)\ \geq\ Q_u(t)\ \geq\ m+3R .
$$
Here $G\leq1$ gives the first inequality, and $q_u(0,r)\leq1$ and
$X(f(r))\ge0$ let us use the full force integral in
the second. This gives a single lower bound before we know whether
$H$ is attained.

The term $3R$ will be available for one kick with $X(d)\le R$ at a date of our choosing. We have yet to show that the forced evolution can reach that date.

#### 1.3.4. Recover the equation for a disturbance

Let $u,v$ be two arcs on $[s,t]$ receiving the same force. Subtract
their equations. For the disturbance $w=v-u$ we obtain
$$
\partial_r^+ w=\Delta w+B(u,w)+B(w,u)+B(w,w)
$$
mode by mode. Conversely, if a state-valued $w$ continuous in
$H^3$ satisfies this equation, adding the equation for $u$
gives an arc $v=u+w$ with the same force. In an edit $w(\tau)=d$.
The original velocity transports $w$, and $w$ transports the
original velocity. Once the common force has cancelled, the two
mixed terms still depend on $u$. At fixed $u$, reversing $w$
reverses both mixed terms and leaves $B(w,w)$ unchanged.

In particular we may pose the replay problem using just $u$ on $[\tau,H]$ and the increment $d$. Every solution of the disturbance equation with the indicated regularity gives an edited path, and subtracting $u$ recovers that solution. The size of $u$ will control the comparison of the two paths. To calculate $w$ the equation uses $u$ itself.

#### 1.3.5. Compare two paths under the same force

Take $u,v$ on $[s,t]$ with the same force and put $w=v-u$ as in §1.3.4.

Set $p(r)=q_u(s,r)$ and $q(r)=q_v(s,r)$. Whenever
$3X(w(s))<p(t)$, we have for all $r\in[s,t]$
$$
|q(r)-p(r)|+3p(r)X(w(r))\leq3X(w(s)).
$$
To see this, apply the stopped estimate (1) of §1.1.6 to the difference
equation. The two arcs have the required continuity and their
common force contributes zero residual to the difference. In
particular, the nonlinear term in the difference has $W_{-1}$ norm at
most $W_0(u)W_0(w)+W_0(w)^2/2$. The estimate holds up to any time
through which $X(w)\leq1/3$. We start strictly below $1/3$ since
$p(t)\leq1$. At a first contact at $r$ the left hand side would
be at least $p(r)\geq p(t)$, a contradiction. Continuity of
$X(w)$ excludes a crossing without contact. With equal initial
values this proves uniqueness on the common interval, since
$X$ sees all nonzero modes and the mean is fixed. The converse
in §1.3.4 then gives uniqueness of the disturbance as well.

#### 1.3.6. A local time from bounds at order three

We need two facts to turn a lower bound on the discount into
existence. The first is a local construction from any state $a$
at any start time $s\in[0,H]$. Put $K=\sup_{[0,H]}\|f\|_3$. If
$\|a\|_3\leq L$ with $L\geq0$, let
$$
D=L+K,\qquad \delta=\frac{1}{[512(1+D)]^2}.
$$
Our goal through §1.3.9 is an arc from $a$ reaching $\min(s+\delta,H)$. The length $\delta$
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

It remains to include the nonlinear term in a ball of this space without changing $\delta$.

#### 1.3.7. Integrate the smoothed product

We need Toromi's estimate (§4) for the ordered heat-smoothed product to work in the path space of §1.3.6.
For real, mean-zero, divergence-free $b,c$ in $H^3$ and $\ell>0$, the product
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
Indeed each of the two convolutions is a sum of translates of a square-summable sequence, with the sum of the absolute multipliers given by the other input’s $W_0$ norm. Apply the triangle inequality and then the lattice bound of §1.1.4. The missing derivative costs at most $1/(2\sqrt\ell)$, since $e^{x^2}\ge1+x^2\ge2x$ for $x\ge0$. This suffices for the displayed constant. Approximate by finite sums in order three. The bounds give convergence locally uniformly for positive lags, and continuity follows from the finite sums and bilinearity.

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

#### 1.3.8. Construct the local solution at order three

Let $g$ be the linear path of §1.3.6, $\mathcal K$ the bilinear integral of §1.3.7. Their bounds were
$$
 \|g\|_*\le D,\qquad \|\mathcal K(z,y)\|_*\le c_\delta\|z\|_*\|y\|_*,
 \qquad c_\delta=64\sqrt{\delta}=\frac{1}{8(1+D)}.
$$

On the ball of radius $J=2(1+D)$, the map
$z\mapsto g+\mathcal K(z,z)$ has norm at most
$D+c_\delta J^2\leq J$ and Lipschitz constant at most
$2c_\delta J=1/2$ by bilinearity. Iteration from zero has
successive differences bounded by a geometric sequence and
converges to a fixed point $z$. Thus $z=g+\mathcal K(z,z)$ in the path space. At each mode, multiplication of
the fixed point equation by $e^{|k|^2h}$ gives
$$
e^{|k|^2h}z_k(h)=a_k+\int_0^h e^{|k|^2r}
\big(f_k(s+r)+B(z(r),z(r))_k\big)\,dr .
$$
The product coefficient is continuous, for example by evaluating
the continuous smoothed product at lag one and undoing that fixed
multiplier on this one coefficient. Differentiation gives the
required equation and $z(0)=a$.

We have obtained the equation mode by mode and continuity at order three. To get an arc in the sense of §1.1.1 we still need state values of order five at all times.

#### 1.3.9. Restart from every point of the local solution

Take $z=g+\mathcal K(z,z)$ on $[0,\delta]$ as in §1.3.8. Recall $\|z\|_*\le J$ and $2c_\delta J=1/2$.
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

#### 1.3.10. Join two comparison estimates

The next goal for continuation is the estimate
$$
q_u(s,t)^{32}\|u(t)\|_3\leq\|u(s)\|_3+K(t-s)
$$
on any supplied arc. In §1.3.15 we will get it by approximating just that arc
with coasts and kicks. The estimate for a single coast in §1.1.2
then applies without differentiating the strong norm along the
forced arc. We give the comparison in a form that also permits a
jump inside a cell in §1.4.2.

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

#### 1.3.11. Change the target discount for one coast

To use §1.3.10, we need a coast to follow given reference states while aiming for a discount $p$ that may differ from the discount along the reference path. Write $D_0,D_1$ for the endpoint distances in $X$ and $\alpha$ for the actual coast discount.

Consider a coast of length $\ell$ with reference path $y$ of the
regularity in §1.1.3, residual bound at most $C\geq0$, and
reference discount $\beta=q_y(0,\ell)$ in elapsed time.
Suppose $|\beta-p|\leq C\ell$. Then $E=5C\ell$ works. In fact
$$
3D_0+5C\ell<p
\quad\Longrightarrow\quad
3D_0+3C\ell<\beta .
$$
The left side of the latter inequality bounds the price in (2) of §1.2.4,
since every intermediate discount is at most one. Thus the coast is
attained and $|\alpha-\beta|+3\beta D_1\leq3D_0+3C\ell<\beta$.
In particular $3D_1<1$. Replacing $\beta$ by $p$ in the absolute
difference costs at most $C\ell$, and replacing it in the field
term costs at most $3D_1 C\ell\leq C\ell$. Thus the coast reaches the end and
$$
 |\alpha-p|+3pD_1\le 3D_0+5C\ell.
$$

#### 1.3.12. Measure the impulse held for a cell

An integrated kick can deliver the force of a whole cell at once. First we need bounds on the part of that impulse already due at an intermediate clock. For the force $f$ of §1.3.1 put $K=\sup_{[0,H]}\|f\|_3$ and form the primitive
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

Thus the same primitive controls the increase in the strong norm at a kick, its $X$ norm, and the $W_0,W_1$ norms of the undelivered impulse inside the cell.

#### 1.3.13. Subtract the impulse still due

Use $P_c$ and $F$ from §1.3.12. We will apply §1.3.11 to a reference path that has the impulse for this cell subtracted from it.

Let $[c,b]$ be a cell of length at most $h$. On any subinterval
of the cell with a supplied arc $z$, let $M$ bound $W_0(z)$ and
set $y(r)=z(r)-P_c(r)$. The reference $y$ has state values,
is continuous in $H^3$ and satisfies
$$
\partial_r^+ y=\mathcal N(y)+\rho,\qquad
\rho=\mathcal N(z)-\mathcal N(y).
$$
The order $-1$ product bounds from §1.1.4 and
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

#### 1.3.14. Approximate an attained arc by a schedule

Let $u$ be an arc on $[s,t]\subseteq[0,H]$ with the prescribed force. We have made no assumption on its unforced future. Use the primitive $P$ and the estimate of §1.3.13.

Partition the attained interval $[s,t]$ with cell lengths at most
$h$ and take $z=u$ throughout, using one bound $M$ on this compact
interval. Thus $C_h=(1+2M+FH)Fh$ is common to all the cells. On $[c,b]$ coast for $b-c$ and add $P_c(b)$.
The corrected reference starts at $u(c)$ and ends after the kick
at $u(b)$. Composition (§1.3.10) from the exact start gives, for all
sufficiently small $h$, an attained schedule ending at $b_h$ with
discount $\alpha_h$ and
$$
|\alpha_h-p|+3p X(b_h-u(t))\leq5C_h(t-s),
\qquad p=q_u(s,t).
$$
Indeed $p>0$ is fixed and the allowance tends to zero.
Equal subdivisions already give such a sequence when $s<t$.
For $s=t$ use the empty schedule.

Since $p>0$ and $C_h\to0$, both $\alpha_h\to p$ and $X(b_h-u(t))\to0$. This is enough to pass a strong norm **bound** to the endpoint.

#### 1.3.15. Bound the strong norm at an attained endpoint

Let $K=\sup_{[0,H]}\|f\|_3$. For every attained arc $u$ with this force, we claim
$$
 q_u(s,t)^{32}\|u(t)\|_3\leq\|u(s)\|_3+K(t-s).
$$
Use the schedules of §1.3.14, ending at $b_h$ with discounts $\alpha_h$ tending to $p=q_u(s,t)$.

On each attained coast its discount raised to power $32$ times
the final norm of order three is at most the initial norm, by
§1.1.2. At the following kick the increase of the norm times
the accumulated discount to that power is at most
$\|P_c(b)\|_3\leq K(b-c)$ by §1.3.12. Summing gives
$$
\alpha_h^{32}\|b_h\|_3\leq \|u(s)\|_3+K(t-s).
$$
For $k\ne0$ the coefficient error is at most
$|k|X(b_h-u(t))$, so each coefficient converges. Restrict the
squared estimate to any finite set of modes and pass to the
limit there, using also $\alpha_h\to p$. Taking the supremum over
finite sets proves the claimed endpoint estimate. This argument
uses no strong convergence at order three.

#### 1.3.16. Continue under a uniform lower bound

Fix a state $a$ at $s\in[0,H]$. Suppose some $\eta>0$ satisfies
$q_z(s,t)\geq\eta$ for every $t\in[s,H]$ and every arc $z$
from $a$ at $s$ that reaches $t$. By §1.3.15 each such endpoint obeys
$$
\|z(t)\|_3\leq\frac{\|a\|_3+K(H-s)}{\eta^{32}} .
$$
Use the right hand side as $L$ in the local construction of §1.3.6 through §1.3.9.
Starting with the singleton at $s$, extend by the same positive
$\delta$ at each join, shortening the last step to end at $H$.
Each joined arc is another prefix to which the bound applies.
Finitely many joins suffice. This proves the continuation test.

**Construction from the force budget.** Given $x,f,H,m,R$
satisfying the force budget, §1.3.3
supplies $\eta=m+3R$ at $s=0$. Continuation and uniqueness (§1.3.5) give a unique original
arc $u$ through $H$ with $Q_u(H)\geq m+3R$.

In particular its fresh reading is positive, so the unforced flow from $u(H)$ lasts forever. The lower bound on all shorter attained prefixes was obtained before using this endpoint.

#### 1.3.17. Reach the horizon from an original arc

Suppose an original
$u$ through $H$ is given. For any $\tau\in[0,H]$ a sufficient
condition for the edited arc to reach $H$ is
$$
3X(d)<q_u(\tau,H).
$$
In fact on every already attained edited prefix the comparison
of §1.3.5 with $u$ on $[\tau,t]$ applies since $q_u(\tau,t)\geq q_u(\tau,H)$.
It gives
$$
q_v(\tau,t)\geq q_u(\tau,H)-3X(d)>0 .
$$
This is the required common lower bound at $s=\tau$ with
$a=u(\tau)+d$. Continuation (§1.3.16) constructs the replay, and uniqueness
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

#### 1.3.18. Keep the attainment test separate

Fix the prescribed force $f$ and $0\leq s\leq t\leq H$. Uniqueness (§1.3.5) lets us record the forced endpoint from $a$ at $s$ as the pair
$(q_z(s,t),z(t))$ when the arc exists, and as absent otherwise.
For a real-valued terminal test $\phi$, define
$T^f_{s,t}\phi(a)=q_z(s,t)\phi(z(t))$ on attainment and use
zero at absence for estimates. This convention assigns no
velocity to a missing endpoint. Since the discount on an arc is
positive, $T^f_{s,t}1(a)>0$ is equivalent to attainment.
By the positivity law for $G$, $T^f_{s,t}G(a)>0$ is equivalent
to attainment with a global unforced future from that endpoint.
On attainment the fresh reading is
$T^f_{s,t}G(a)/T^f_{s,t}1(a)$.[^switch_off]

[^switch_off]: Try the kicks of §1.5.1. On arrival $R(d)=q_z(s,t)G(z(t)+d)$. On a miss use $R(d)=0$ for every $d$ here, keeping the failure tag. Thus $\max R=T^f_{s,t}1(a)$ by cancellation, whereas $R(0)=T^f_{s,t}G(a)$. Which of these must be positive under the bound in §1.42.17? [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#switch_off)

The resulting tests satisfy
$$
T^f_{s,H}\phi=T^f_{s,t}(T^f_{t,H}\phi).
$$
Restriction and multiplication of discounts prove this on a
full arc. If there is no full arc, either the first piece fails
or its unique endpoint admits no second piece, since matching
pieces would join. In either case both sides vanish.

#### 1.3.19. Transport a stable test under a force

Suppose $\phi$ is stable in the sense of §1.2.5. The transported
test $T^f_{s,t}\phi$ is stable too. Its range lies in $[0,1]$
since $q_z\leq1$. To bound the loss from $a$ to $b$, a missing arc
from $a$ gives a nonpositive loss. If $a$ reaches $t$ with
discount $p\leq3X(b-a)$, its whole answer is at most this
allowance. Otherwise the nearby start $b$ reaches $t$ by §1.3.17 applied on the translated interval
$[s,t]$ with initial change $b-a$. Write $q$ for its discount and $a',b'$ for the two
endpoints. Then
$$
|p\phi(a')-q\phi(b')|
 \leq |p-q|+3pX(a'-b')\leq3X(b-a)
$$
by the joint comparison. Interchanging the starts proves the
two-sided bound. Also, when both paths exist,
$p|G(a')-G(b')|\leq3X(b-a)$, using the range if
$p\leq3X(b-a)$ and the field term of the comparison otherwise.

#### 1.3.20. Reserve one edit at any date

The discounted test with an edit at $\tau$ is
$$
T^f_{0,\tau}\big(a\mapsto (T^f_{\tau,H}\phi)(a+d)\big)(x).
$$
For a stable test $\phi$, restart (§1.3.18) and the bound for the inner test (§1.3.19) show that this differs from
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
The replay therefore exists by §1.3.17. The discounted test bound for $G$
gives
$$
q_u(0,\tau)q_v(\tau,H)G(v(H))
 \geq Q_u(H)-3q_u(0,\tau)X(d)\geq m.
$$
Thus the edited endpoint also has a global unforced future.
In particular the force budget (§1.3.16) constructs **one original arc**
before the date or the increment is chosen. Its reserve works
for every one of these later choices.

### 1.4. From schedules to the forced experiment

#### 1.4.1. Insert an edit into the partition

Fix $x,f,H$ as in §1.3.1 and one edit $(\tau,d)$. Suppose we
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

Take a partition $0=t_0\leq\cdots\leq t_n=H$ with all widths at
most $h$. Use the primitive $P$ of §1.3.12. On each cell $[c,b]$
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

#### 1.4.2. Carry the unpaid impulse through the edit

On the partition of §1.4.1 with maximum width at most $h$, choose $F$ bounding $W_0(f),W_1(f)$ and $M$ bounding $W_0$ on
both supplied arcs. Compactness and continuity give finite
nonnegative choices. Set
$$
C_h=(1+2M+FH)Fh,\qquad E_h=5C_h H .
$$

On an ordinary cell the comparison of §1.3.13 follows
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
§1.3.13 applies here because $r-c\leq h$ throughout and the
corrected derivative cancels $f$ even with this earlier anchor.
At $b$ the full scheduled impulse restores the reference to
$v(b)$. Thus the target discount is $q_u(c,\tau)q_v(\tau,b)$,
and the allowance is
$$
5C_h(\tau-c)+5C_h(b-\tau)=5C_h(b-c).
$$
For an initial edit the common kick has discount one and allowance
zero.

#### 1.4.3. Convergence of the fresh reading

Keep $p=e^{-A_*}$ from §1.4.1 and $E_h=5C_hH$ from §1.4.2.

**If $E_h<p$, every coast in the edited schedule is attained.**
For terminal field $b_h$ and total action $A_h$ we have
$$
\begin{aligned}
|e^{-A_h}-p|+3pX(b_h-v(H))&\leq E_h,\\
|G(b_h)-G(v(H))|&\leq E_h/p .
\end{aligned}
$$

Multiply the target discounts and add the allowances from §1.4.2. The products give exactly $p$ because the two target arcs run on their own intervals. The sum is $E_h$ because each unit of time is charged once. With initial distance zero the implication of §1.3.10 proves attainment and the first bound. The second follows from the $3$-Lipschitz estimate for $G$ of §1.1.3.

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

#### 1.4.4. Read the action inside a cell

Suppose now that $u$ is given on the whole of $[0,H]$.
Use unedited schedules from $u(0)$ and write $A_h(t)$ for the
action accumulated through time $t$, including the elapsed part of any
unfinished coast. The unedited estimate of §1.3.14 gives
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
a replay, inserting it into these lists gives the
fresh limit of §1.4.3 as well.

#### 1.4.5. Run every partition under the budget

The comparison in §1.4.3 guarantees arrival for sufficiently fine partitions. A budget on the force gives us arrival even on the coarsest partition. Take $m>0$ and assume
$$
3\left(\int_0^H X(f(r))\,dr+X(d)\right)\leq G(x)-m.
$$
§1.3.20 with $R=X(d)$ constructs the two continuous arcs.
For each cell the integrated kick has size at most
$\int_c^b X(f(r))\,dr$. Thus three times the sum of all kick
sizes, including the edit, is at most $G(x)-m$. By the advance
guarantee of §1.2.2 each attained prefix leaves a positive
discounted reading and hence a global unforced future for the
next coast. Every partition runs to completion, with final
discounted reading at least $m$. Omitting the edit leaves at
least $m+3X(d)$. As the widths tend to zero the actual edited
histories have the three limits of §1.4.3.

### 1.5. What the future remembers

#### 1.5.1. Recover exactly the velocity and the action

Stop an attained finite history at a cut with velocity $u$ and accumulated
action $A$. Allow a reader to propose any finite list of kicks and coasts
from the cut. Each proposal begins afresh there. Report the final $Q$,
including the action accumulated before the cut. Give a separate
failure symbol if any requested duration is unattained. If an attained
state had a finite unforced lifetime, we would report the number zero
there. We do not assume such a state exists.

**The continuation answers determine exactly $(u,A)$.** Even the
one-kick answers suffice. For every admissible $d$ they give
$$
R(d)=e^{-A}G(u+d).
$$
Indeed $G(v)=1$ exactly at rest by §1.1.2. Hence $R$ attains
its maximum $e^{-A}$ uniquely at $d=-u$. The maximizing kick
recovers the velocity. The value there recovers the action. These tests allow unrestricted admissible kicks. In the
other direction, matching pairs $(u,A)$ continue to match after each
instruction. A kick adds the same field, and a coast has the same
attainment status and, if attained, the same endpoint and action
increment. This proves the assertion by induction.

It follows that an answer about the past can be recovered from all
continuation answers exactly when it is constant at fixed $(u,A)$.
Necessity follows by applying the same reader to equal data. For
sufficiency assign the common answer to each realized record. The
answer itself may be a function of a question named later. We impose
no computational restriction on the reader.[^peak_recovery]

[^peak_recovery]: Try both cancelling kicks. Agreement there makes each maximum at least the other. Uniqueness then identifies the kicks. Who chooses the two questions in §1.39.3? Try allowing error in §1.6.9. Or fix the questions first. Can the kicks $\pm U_i$ distinguish the two starts $\pm U_j$ of unit weight on disjoint directions of §1.5.3? [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#peak_recovery)

#### 1.5.2. Ask one question after erasing the instructions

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
velocities. Ask for fresh $G$ of the new endpoint. We will arrange
attainment and positive $G$ for every allowed edit.

**Claim.** Fix a time ceiling $T>0$ and a radius
$0<R\le 1/24$. Given any positive integer $n$ and any $\eta>0$, there
are $n$ histories from rest to rest of the same duration $0<H=2h\le T$,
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
In particular, at any preassigned finite wait, choose $2\eta<1-g_R(s)$.
Then $d_i$ separates history $i$ from every other history.

**One bit after the question.** Suppose someone has kept the
instructions and can carry out the requested edit. At one wait $s$
ask about the fresh $G$ of that edited run. Allow error $\delta\ge0$ in measuring the fresh answer, with
$2(\eta+\delta)\le 1-g_R(s)$. Ask for a single bit about the measured
value $z$.
$$
                   z < \tfrac12(1+g_R(s))\quad\text{?}
$$
The claim puts $z$ strictly below the midpoint when $i=j$ and
strictly above it otherwise. So for the same edited run, at **every**
wait $t\ge0$, report $g_R(t)$ on yes and $1$ on no. The error is
less than $\eta$, even at $t=0$.

The bit answers just one question about identity. Did the selected
kick match the hidden direction? A negative answer can leave many
directions possible. All of them give nearly the same answer to this
kick, however long we wait.

This comparison requires access to the edited flow and its unforced
future. The writer in §1.6.3 will have to speak before the kick is
named. We first construct the table.

#### 1.5.3. Give many directions the same record

To realize §1.5.2, hide the choice of a wave direction in a return
to rest. We need the same heat rate in each direction and room
between wavevectors for a later test.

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

How small can we keep the circle? At positive integer radius $r$
take the [lattice point count, A046109](https://oeis.org/A046109),
drop the two points with $x=0$ and halve the rest to keep $x>0$.
Counting the integer roots of $z^2=r^2-x^2$ for $1\le x\le r$
gives $1,5,9,17,29$ directions at the first five
[record radii, A088959](https://oeis.org/A088959),
$1,5,25,65,325$. At radius five take $(x,z)=(5,0)$,
$(4,\pm3)$ and $(3,\pm4)$. Scale by $2M$ for $D=10$.

In history $i$ use multiples of $U_i=N e_y\cos(p_i\cdot\xi)$.
A multiple $\alpha U_i$ has $W_{-1}=|\alpha|$, $W_0=N|\alpha|$
and $G=e^{-\alpha^2/2}$ by §1.1.8. During a coast
its coefficient decays at rate $N^2$. Take $h>0$ for now. Put $\delta=e^{-N^2 h}$ and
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
endpoint pair gives all continuation answers by §1.5.1.
We are free to choose $h$ and $M$ together at the end.[^edited_price]

[^edited_price]: Take $\delta=1/2$. Just after the middle kick add $-R U_j$, $0<R\le1/24$. The waves are independent of $y$ and move along $y$, so both halve by heat alone. The second coast costs $3(1/16\mp R)^2/8$ by integration, with subtraction on a match and addition on disjoint supports. The last kick leaves $-R U_j/2$ either way. Thus fresh $G$ agrees but the two values of $-\log Q$ differ by $3R/32$. For this question the best shared error in $-\log Q$ is $3R/64$ (§1.6.2). What changes for $Q$ itself? Try the same cancelling kick in §1.5.1. [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#edited_price)

#### 1.5.4. Select one direction with a kick

We want the second coast of §1.5.3 to produce a low frequency
only when the probe index $j$ matches the hidden index $i$.
Why low? The wave we seek has heat rate $2$. We can make
$N^2h$ large while $2h$ stays small. Heat alone would then
leave nearly all of this wave and very little of either opening wave.

Write $\ell=(1,1,0)$, $q_j=p_j+\ell$ and $\gamma=R/2$. Use
$$
v_j=\left(-\frac1{1+x_j},1,0\right),\qquad
d_j=N\gamma v_j\cos(q_j\cdot\xi).
$$
Here $v_j\cdot q_j=0$, $|v_j|\le2$ and
$|q_j|^2=N^2+2x_j+2\ge N^2$. Thus $W_{-1}(d_j)\le R$.
For every kick of this allowed size the price bound from rest is
$3(1/4+R)\le 1-1/8$. By §1.2.2 the edited run is attained and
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

#### 1.5.5. Control the residual on the entire second coast

We have isolated one term $2N^2b$ in the initial interaction.
We must still let the fluid evolve for $h$ units of time.

On the elapsed clock $0\le t\le h$ compare the true coast from $a$
with the smooth finite Fourier sum
$$
V(t)=\lambda(t)a+(1-\lambda(t)^2)b,\qquad
\lambda(t)=e^{-N^2t}.
$$
Here $a=U_i/16+d_j$, and $b$ is the sine or the zero field of §1.5.4.
The reference starts at $a$. To bound its residual, first compare
$V'$ with the vector field at $\lambda a$. We have
$$
 V'=-N^2\lambda a+2N^2\lambda^2 b.
$$
By §1.5.4 the second term cancels the low part of the interaction
up to an error at most $\lambda^2 E$ in $W_{-1}$. The common heat rate on
the two opening waves costs at most
$$
\lambda\big||q_j|^2-N^2\big| W_{-1}(d_j)\le 4N,
$$
since $2x_j+2\le4N$. Moving the vector field from $\lambda a$ to
$V$ costs at most $1+N+1/2\le3N$ by the Laplacian term $W_1(b)$ and the mixed and self bounds of
§1.1.4. Indeed $W_0(a)\le N(1/16+2\gamma)\le N$,
$W_0(b)\le1$ and $W_1(b)\le1$. Thus
$$
 W_{-1}(V'-\Delta V-B(V,V))\le 7N+E.
$$
The bound covers every row. We can compare the true solution with
this reference without making a truncation assumption on the true
solution.

#### 1.5.6. Bound the price uniformly over continuations

The closing kick cancels the scheduled high wave exactly in the
reference. We need a bound that will still apply after a further wait,
however long.

Let $u_*$ be the edited endpoint after the closing kick, and let $v_*$
be the endpoint obtained by applying that same kick to $V(h)$.
By §1.5.3 the final increment is $-\delta U_i/16$, and
$V(h)=\delta(U_i/16+d_j)+(1-\delta^2)b$. Hence
$$
v_*-b=\delta d_j-\delta^2 b,\qquad
48W_{-1}(v_*-b)\le 9\delta
$$
by $W_{-1}(b)\le R/128$ and $R\le1/24$. Write $p$ and $q$ for the
discounts along the true second coast and the reference respectively,
each starting at one. For any common continuation $C$ let $J_C$ be
its discounted reply with initial discount one, extended by zero on
failure for this estimate. By §1.2.5 and §1.2.6,
$$
|pJ_C(u_*)-qJ_C(b)|\le
3h(7N+E)+3W_{-1}(v_*-b)=:\rho.
$$
Indeed, use the closing kick followed by $C$ as the terminal test
in (3), with the residual bound of §1.5.5. Since $V(0)=a$ and the
reference discount never exceeds one, this gives
$$
 |pJ_C(u_*)-qJ_C(v_*)|\le3h(7N+E).
$$
The second term follows by the $3$-Lipschitz bound for $J_C$ and $q\le1$.

No part of $\rho$ depends on $C$. This is a bound on discounted
answers. In particular we still have to remove the cost of the
second coast to answer the question of §1.5.2.

#### 1.5.7. Recover the fresh answer after any wait

In §1.5.6 take $C$ to be a wait of length $s$ followed by any single kick.
Both waits are attained, by the price margin for $u_*$ and the
plane-wave formula for $b$. Put $b_s=e^{-2s}b$. Write $p_s,q_s$ for the discounts
including these waits. Restart gives $p_s\ge pG(u_*)$. Including
the first coast can only reduce $pG(u_*)$, and even then the
edited $Q$ is at least $1/8$ by §1.5.4.
Maximizing over the last kick as in §1.5.1 gives
$|p_s-q_s|\le\rho$. Thus with the zero kick,
$$
 |p_s F_{ij}(s)-q_sG(b_s)|\le\rho.
$$
Adding and subtracting $p_sG(b_s)$ and using $G\le1$ now gives
$$
p_s\,|F_{ij}(s)-G(b_s)|\le2\rho.
$$
The plane-wave formula gives $G(b_s)=g_R(s)$
on the diagonal and $1$ elsewhere. Thus the
error in either case is at most
$$
 16\rho\le48h(7N+E)+9\delta.
$$

Finally take $h=c/N^2$. The bound becomes
$$
48c\left(\frac7N+\frac{2+D}{M}\right)+9e^{-c}.
$$
The directions in §1.5.3 fixed $D$, with $N=MD$.
Choose $c>0$ to put the last term below $\eta/2$,
then $M$ large enough for the first term to be below $\eta/2$
and $2h\le T$. This proves §1.5.2.
The action can thus accumulate in an arbitrarily short
interval while the separation at a chosen finite wait persists.

### 1.6. What finite precision changes

#### 1.6.1. Reserve an edit before writing the message

How much of the difference in §1.5 survives a fixed tolerance? We will
see why the original velocity's action during the first moments of
the edit matters.

Fix a time ceiling $T>0$, a radius $R\ge0$, a margin $m>0$ and an
absolute error $\varepsilon>0$. Consider an attained finite schedule
from $u_0$ with velocity $u$, duration $H\le T$ and final field $b$.
We use the reserve
$$
Q=q_u(0,H)G(b)\ge m+3R.
$$
By §1.2.2 this holds, in particular, if the scheduled increments $a_j$
satisfy $3(\sum_j W_{-1}(a_j)+R)\le G(u_0)-m$.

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

To see that every answer exists, use §1.2.6 on the suffix from $\tau$.
Its discounted terminal value, extended by zero on failure, takes
values in $[0,1]$ and is $3$-Lipschitz in $W_{-1}$. Multiplication by
the common prefix discount can only decrease the difference. Thus the
edited discounted value is at least $Q-3W_{-1}(d)\ge m$. This proves
attainment and a global unforced future there. The reader estimates
the fresh $G$ alone.

#### 1.6.2. Decide which histories can share a word

Fix the public data in §1.6.1. The writer partitions all compatible
histories into at most $2^n$ classes according to the word sent.
A reader with error at most $\varepsilon$ exists for this partition
exactly when, for each class and each question, the possible answers
have diameter at most $2\varepsilon$.

For necessity, the same public data, word and question give the same
prediction. Two answers within $\varepsilon$ of that prediction must
lie within $2\varepsilon$ of each other.

For sufficiency let $\mathcal F$ be the set of answers compatible
with one combination of public data, word and question. On each
nonempty such set use
$$
 \operatorname{read}=\tfrac12(\inf\mathcal F+\sup\mathcal F).
$$
Indeed $\mathcal F\subset[0,1]$ and the diameter assumption gives
$\sup\mathcal F-\inf\mathcal F\le2\varepsilon$. Thus every answer
lies within $\varepsilon$ of this midpoint. Empty sets admit any
reply.

Consequently, to force two histories with the same public data
to take different words, we need only one late question on which
their answers differ by more than $2\varepsilon$. The question can
depend on the pair.[^one_word]

[^one_word]: Two possible real answers cost half their gap by the midpoint rule. Try §1.39.3, §1.41.1 or §1.5.3. [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#one_word)

#### 1.6.3. Defeat every finite width at one tolerance

Apply the criterion of §1.6.2 with the reader receiving even more
exact data than in §1.6.1.

Take $0<R\le1/24$. Start and end at rest. Use three scheduled kicks
at $0,h,2h=H\le T$ with $h>0$, zero net impulse and total
$W_{-1}$ size at most $1/4$. Then $Q\ge1/4$, so $m=1/8$ works.
Give the reader the entire additional record in §1.5.2, including the
scalar data at every operation, the net impulse and every future
reply. Fix the cut just after the second kick, at $\tau=h$. The
query now consists of $d$ alone.

At error $R^2/100000$ **no finite width suffices**. Put
$x=(R/128)^2/2$. The inequality $e^x\ge1+x$ and $0<x\le1/2$ give
$$
1-e^{-x}\ge\frac{x}{1+x}\ge\frac{2x}{3}>
2\,\frac{R^2}{100000}.
$$
Indeed take $2\varepsilon<1-e^{-x}$. Choose $0<\beta\le\varepsilon$ with
$2\beta+2\varepsilon<1-e^{-x}$. Use §1.5.2 with accuracy $\beta$
at wait zero and more returns than the $2^n$ available words.
For probe $i$ the answer on return $i$ is within $\beta$ of $e^{-x}$
and on every other return within $\beta$ of $1$.
Two returns must share a word. The probe of either separates
them by more than $2\varepsilon$, contradicting §1.6.2.

**Allow the reader to be unsure.** Let each reply carry its own
radius, valid for every return consistent with the word and question.
On how many returns $i$ can the reader give a radius at most
$\varepsilon$ for the matching probe $i$?

At most $2^n-1$. Each such return needs a word to itself.
Otherwise the interval for its probe has to contain two answers
more than $2\varepsilon$ apart. At least one word serves several
returns. The count is sharp on this table. Name $2^n-1$ returns
separately, tabulate their answers and give the others one word
with interval $[0,1]$.

Try two bits on the five directions at radius five in §1.5.3.
Scale by $2M$, choosing $M,h$ by §1.5.7 with $D=10$.
Give three returns a word apiece. The other two must share
the fourth. Either of their probes exposes the ambiguity.

In §1.5.2 someone with the instructions could try the probe
and send one bit **after** it was named. On this table a match
tells us to answer $e^{-x}$ and a miss $1$, both within
$\beta\le\varepsilon$. Here the word comes **first** and must
serve every probe. For a change of rules with two bits and
public randomness see §4.1.

#### 1.6.4. Fix the finishing time before the width

In §1.6.3 the duration $2h$
can shrink as the proposed width grows. Now fix any $H>0$ in advance
and allow one visible coast at rest before the first kick. For a proposed
width $n$, use §1.5.2 with ceiling $H$ and $2^n+1$ histories, at
the accuracy $\beta$ chosen in §1.6.3. Put all the spare time first.
The new schedule has the form
$$
 \text{rest for } H-2h,\quad a_1,\quad
 \text{coast for } h,\quad a_2,\quad \text{coast for } h,\quad a_3.
$$
Here $a_1,a_2,a_3$ are the original increments. The kicks fall at
$H-2h,H-h,H$.

The public record
gains one common row. The initial coast spends zero action and the
fluid is still at its end. Thus all later dates shift by $H-2h$,
while all other entries agree with the old ones. In particular the
endpoint and final action are unchanged, so all the continuation
answers agree by §1.5.1.

The cut after the second kick moves from position three to position
four. In the edited program too, this extra coast is completed before
any kick, so every edited answer is unchanged. The same separation
as in §1.6.3 forces $2^n+1$ different words of $n$ bits. Hence
the same fine tolerance $R^2/100000$ fails at this fixed $H$.

The position of the cut is fixed here. Its physical time $H-h$
can still depend on the family.

#### 1.6.5. Fix both the edit and the finish

Keep $0<R\le1/24$ and prescribe $0<\tau<H$ before choosing the
width. Allow visible coasts at rest on both sides of the original
return. No finite width guarantees error
$$
\varepsilon=\frac{R^2 e^{-4(H-\tau)}}{100000}.
$$
Indeed use §1.5.2 with time ceiling $\min(\tau,H-\tau)$
and put the three kicks at $\tau-h,\tau,\tau+h$. The second
kick now falls exactly at the prescribed edit time. The original
waits at rest up to the first kick and from the last kick to $H$.
The two extra coasts preserve equality of the public records.

The edited fluid must travel the last $s=H-\tau-h$ units of time
under its own motion. §1.5.7 controls this wait with the same
error $\beta$ as at wait zero. Since $0\le s\le H-\tau$,
$$
1-g_R(s)\ge 1-g_R(H-\tau)>2\varepsilon.
$$
The last inequality is the calculation of §1.6.3 with radius
$R e^{-2(H-\tau)}$. Thus we can choose
$2\beta<1-g_R(H-\tau)-2\varepsilon$ before constructing the family.
Given $n$ bits, take $2^n+1$ returns with this accuracy $\beta$.
As before, two returns sharing a word give answers more than
$2\varepsilon$ apart on a single question.

Thus even if the edit date varies with the width, the same error
$R^2 e^{-4H}/100000\le\varepsilon$ fails for every $0<\tau<H$.
When $\tau=H$ the reader knows $b$ and the exact answer is
$G(b+d)$. No extra bits are needed.

#### 1.6.6. Answer at coarser tolerance with one constant

Keep $0<R\le1/24$ and consider the returns of §1.6.3 through
§1.6.5, with any of the allowed waiting times at rest. The total size of the scheduled
kicks is at most $1/4$, so the reserve satisfies $Q\ge 1/4$.

**At error $16R^2$ the constant $1-16R^2$ suffices.** To prove this
bound for all these families of returns, consider the field difference after
insertion and let $X(t)$ be its $W_{-1}$ norm. The two runs are
attained. While $X\le1/3$, the stopped comparison of §1.1.6 with the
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
$1-G(y)\le2W_{-1}(y)^2$ of §1.1.7 gives
$1-32R^2\le F(\tau,d)\le1$, proving the claim.
The argument also works at other insertion times.

These bounds leave a gap between the tolerances. In the
separating family of §1.5.3 one can keep the heat factor $\delta$ fixed and
small while $2h$ tends to zero by dilating the frequencies. The
action $(1-\delta^2)/256$ accumulates entirely in this shrinking
interval.

#### 1.6.7. Bound the action on every short interval

Return to the general experiment of §1.6.1 with reserve $Q\ge m+3R$. Fix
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

**Claim.** One finite width suffices at error $\varepsilon$. It can
be chosen from $T,R,m,\varepsilon,\delta_0$ before choosing even $u_0$.
For each $u_0$ one reader serves every such schedule, using only the
word and $H,b,\tau,d$. Every physical time is allowed, including
both endpoints. With the word and other inputs fixed, the reader
can be made $3$-Lipschitz in $b$ for $W_{-1}$. Why ask for this
when the reader gets $b$ exactly? In §1.6.18 we will use the
same word on schedules whose endpoints only approach $b$.

In particular a common modulus, meaning a bound
$A_u(s,t)\le\omega(t-s)$ with $\omega(0)=0$ and
$\omega(h)\to0$ as $h\downarrow0$, supplies a scale for each
positive tolerance. By contraposition, if every finite width fails
at a given tolerance then for every $\delta_0>0$ some original
spends more than $\eta$ in an interval of length at most $\delta_0$.
The original can depend on $\delta_0$. This implication alone gives
no test for failure from concentration.

To prove the claim we must first decide how to handle the time
named by the reader. Even for an original at rest, the answer need
not vary slowly over a short interval.

#### 1.6.8. Keep the exact time of the intervention

Let the original stay at rest until
$H>0$ and take $R>0$ with $m+3R\le1$. Insert
$d=NR e_y\cos(Nx)$, $N$ a positive integer. After a wait $h$
the coefficient has fallen by the factor $e^{-N^2h}$, so §1.1.8
gives
$$
F(H-h,d)=\exp\!\left[-R^2e^{-2N^2h}/2\right].
$$
For $h=(\log 2)/N^2<H$ the difference from $F(H,d)$ is
$e^{-R^2/8}-e^{-R^2/2}>0$, independent of $N$. Even with zero
original action there is no uniform continuity in time over these
kicks. In particular, the hypothesis of §1.6.7 controls the original
on short intervals, yet a kick allowed under that very hypothesis
can lose half its velocity amplitude in a time tending to zero.

An approximation that simply rounds the date of every intervention
would need to account for this loss. We will instead use the exact
time when the wait is short enough. When it is longer, we will
first replace the inserted field by a smoother one whose response
admits a common time estimate.

#### 1.6.9. Remove the discount from a comparison

We prove §1.6.7. The common lower bound on the edited discount
will convert all our comparisons of discounted tests into estimates
for fresh $G$.

Let $p_{\tau,d}$ be the discount accumulated by the edited run up
to $H$. By §1.6.1,
$p_{\tau,d}\ge p_{\tau,d}G(x_{\tau,d})\ge m$.
As in §1.5.7, append an arbitrary terminal kick $g$ in the proof and put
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
The second weight $q$ may include a further factor.[^zero_kick]

[^zero_kick]: The two kicks in §1.5.1 control the peak heights. Why ask a third question? On the wave of §1.5.3 take unit weights and amplitudes $7/8,9/8$. Both discrepancies are $E=1-e^{-1/32}<1/32$. At zero the gap is $e^{-81/128}(e^{1/4}-1)>1/8$ since $e^{-81/128}>(1-81/512)^4>1/2$. Even with $m=1/2$ this defeats the desired bound from the first two questions alone. What is special about the two losses in §1.39.3? [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#zero_kick)

Apply the suffix bound of §1.2.6 to two allowed kicks at the same
time. It gives
$$
|P_{\tau,d}(g)-P_{\tau,e}(g)|\le3 W_{-1}(d-e).
$$
Removing the weights yields a comparison at one date,
$$
 m|F(\tau,d)-F(\tau,e)|\le6W_{-1}(d-e).
$$
We can therefore replace a kick by a nearby one. The estimate says
nothing yet about changing the date of the kick.

#### 1.6.10. Move a fixed kick through the schedule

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
by the mixed and self bounds of §1.1.4. Also
$|W_0(u+e)^2-U^2|\le2UV+V^2\le M$ by the triangle inequality.
Use the discounted reply of the remaining schedule, including $g$,
as the terminal test in (3) of §1.2.5. The residual costs at most
$3\int_s^t(W_1(e)+M/2)$ since the reference discount is at most
one. Replacing that discount by the original costs at most
$\int_s^t M$, since the test is bounded by one and $a\mapsto e^{-a}$
is $1$-Lipschitz on $[0,\infty)$. This proves the bound on one
coast. Move the insertion past successive coasts, splitting at
$s,t$ if needed. At common kicks the two orders of addition agree.
Each step carries a common prefix weight at most one, so the bounds
add to the stated estimate.

#### 1.6.11. Let the kick evolve by itself

The coefficient $c_\lambda(e)$ in §1.6.10 involves $W_1(e)$ and
$W_0(e)$. The allowed kicks have only a common $W_{-1}$ bound.
Let a copy of a kick coast from the insertion time on its own.

For a nonempty class the reserve implies $R\le1/3$. Start the
unforced solution $z$ at $d$ on its own elapsed clock. The
small-data estimates of §1.1.7 give globality, $W_{-1}(z)\le R$ and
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

Here is why the first moments matter in §1.6.1. If the original
spends little action just after $\tau$, we can let the kick
coast separately at a cost of at most $6\chi$ in the discounted
reply. The kick may spend much of its own action in those same
moments.

Indeed, on each coast use the sum $u(t)+z(t-\tau)$ as reference.
The two paths have the needed regularity and solve the unforced
equation separately. The residual consists of the two omitted
mixed terms with negative sign. It costs at most $UZ$ in $W_{-1}$,
where $U=W_0(u(t))$ and $Z=W_0(z(t-\tau))$ are continuous on this
coast. Also
$$
|W_0(u+z)^2-(U^2+Z^2)|\le2UZ,
$$
since $|U-Z|\le W_0(u+z)\le U+Z$. As in §1.6.10 the residual comparison
costs $3\int UZ$, and changing to the product of the two discounts
costs $2\int UZ$. Now $5UZ\le3(LU^2+Z^2/L)$. Move the insertion
across one coast at a time, carrying the new value of $z$ and its
discount to the next step by restart. Original kicks commute with
the inserted field at each cut. The prefix factors from both paths
are at most one. Adding gives the claim. The factor $q_z(0,h)$
keeps track of the action the kick can spend even where the
original spends very little.

#### 1.6.12. Choose a time from the kick alone

We need a time at which moving the evolved kick back through the
schedule costs little. It must also be late enough that the new
field has a common $W_0$ bound.

Keep the parameters $\chi=m\varepsilon/68$ and $\delta_0>0$
of §1.6.7. Write $z$ for the coast from $d$ used in §1.6.11.

For each $d$ fix in advance an elapsed time $s=s(d)$ such that
$$
a=\delta_0 e^{-1/\chi}\le s\le\delta_0,\qquad
sW_1(z(s))\le\chi.
$$
Such a time exists since §1.1.7 gives $\int_0^{\delta_0} W_1(z)\le2/3$
while $\int_a^{\delta_0} \chi/t\,dt=1$. Indeed, if
$tW_1(z(t))>\chi$ on $[a,\delta_0]$, integrating would give
$\int_0^{\delta_0} W_1(z)>1$. Thus $e=z(s)$ still satisfies
$W_{-1}(e)\le R$, and $sW_1(e)\le\chi$. Interpolation from §1.1.4 gives
$$
sW_0(e)^2\le\chi,\qquad W_0(e)\le K=\sqrt{\chi/a}.
$$
The time and the new kick depend only on the question and fixed
parameters. In particular $K$ is independent of $d$ and of the original
history. Waiting until this time could take us past $H$. That is
why the reader will have two ways to answer.

#### 1.6.13. Decide what the message must supply

For each question $(\tau,d)$ use $s=s(d)$ and $e=z(s)$ from
§1.6.12. The comparisons are with respect to the same original
schedule and apply to every auxiliary terminal kick $g$.

**If $H-\tau\le s$**, use $h=H-\tau$ in §1.6.11. Its
second term is $q_z(0,h)q_u(0,H)G(b+z(h)+g)$. Removing the two
weights by §1.6.9 gives
$$
|F(\tau,d)-G(b+z(h))|\le12\chi/m\le\varepsilon/2.
$$
This costs no message.

**If $H-\tau>s$**, use $h=s$ and then move $e=z(s)$ back to
$\tau$ by §1.6.10 with $\lambda=1$. This costs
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
It remains to store answers for the family $e=z(s(d))$ with
$W_0(e)\le K$. The message has half the error allowance left.

#### 1.6.14. Make a finite catalogue of kicks

First allow insertions only at marked cuts of the schedule.
For the longer waits in §1.6.13 we can replace the whole family
of evolved kicks by finitely many representatives.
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
The same-time comparison of §1.6.9 bounds the change in $F$ by
$6\rho/m=\varepsilon/4$.

For each proposed $d$, its replacement from §1.6.12 determines a box
and therefore a representative. The reader can use this rule before
consulting the message.

#### 1.6.15. Encode the marked cuts in one finite word

For each representative of §1.6.14 we will group the marks
into time bins and record one answer per occupied bin.
The table size must be independent of the number of marks.

In §1.6.13 we moved the kick back by at most $\delta_0$ and could
use $\lambda=1$. Two marks in a single bin need not be that
close. Choose $\lambda$ in §1.6.10 so that even the **whole**
action costs at most $m\varepsilon/16$. Put
$$
\lambda=\frac{m\varepsilon}{40(1+|\log m|)}.
$$
For each $e$ group marks by the intervals of width
$m\varepsilon/16$ containing $c_\lambda(e)\tau$, starting
at zero and including each left endpoint. There are at most
$1+\lfloor16c_\lambda(e)T/(m\varepsilon)\rfloor$ bins. For two
marks in one bin the time term in §1.6.10 is at
most $m\varepsilon/16$. The action term is at most this much too,
since $A_u(0,H)\le-\log m$ by the reserve. By §1.6.9, after removing the weights,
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
$3$-Lipschitz in $b$ by §1.1.3. The other branch is independent of $b$,
as is the choice of branch.

#### 1.6.16. Use the same reader at all physical times

Turn the reader of §1.6.15 into one for every $\tau\in[0,H]$.
Its inputs are already physical times. The only issue is whether
one message works on the whole interval.

Fix an original schedule. For each finite set of questions we can
find a single word that works on that set.

Split coasts at all the proposed insertion times. By restart, subdivision
preserves the endpoint, the action on each interval and the answer
at each requested insertion. The short-interval bound of §1.6.7 still
holds. The refined schedule therefore admits a word for all its marks, with
the very same reader and width. The reader receives neither the
number nor the positions of the additional marks, and the public
inputs $u_0,H,b$ are unchanged.

If every word failed on the original history, one could select a violating question for each
word and mark all their times in a single refinement. Its word
would answer all those questions, a contradiction.
This proves §1.6.7, including the endpoints and any clock with
several consecutive kicks.

#### 1.6.17. Transfer the action bound to fine schedules

Fix $H\ge0$. Use the prescribed continuous forces of §1.3 and
suppose each original is supplied on $[0,H]$ with
$q_u(0,H)G(u(H))\ge m+3R$ and a common action modulus $\omega$
as in §1.6.7. The writer sees the original and the force. After
erasure the reader has the same data as before, with $b=u(H)$.
The answer is fresh $G$ after the kick at $\tau$ and replay under
the original force. §1.3.20 gives attainment and edited $Q\ge m$
for every allowed question. **One finite width again suffices**,
chosen from $H,R,m,\varepsilon,\omega$ before the initial state and
force.

At $H=0$ the answer is simply $G(u_0+d)$. For $H>0$ take the
integrated schedules of §1.4 along meshes tending to zero.
Write $b_i,A_i,F_i$ for the original endpoint, original action and
edited fresh answer on the schedules. §1.4.3 and §1.4.4 give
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

#### 1.6.18. Choose the message before taking the limit

For a fixed $u_0$ we can use §1.6.7 with $T=H>0$, margin $m/2$
and the scale chosen in §1.6.17. All the sufficiently fine schedules
use the same reader and width. The choice of fine enough schedules
may depend on the original arc.

Give each such schedule a word. Since there are only finitely
many words, some word recurs infinitely often. Choose
it before fixing any question. Along that subsequence the reader's
answer converges by its Lipschitz dependence on $b$,
$$
\begin{aligned}
&|\operatorname{read}(u_0,H,b_i,w,\tau,d)
 -\operatorname{read}(u_0,H,b,w,\tau,d)|\\
&\qquad\le3W_{-1}(b_i-b)\longrightarrow0.
\end{aligned}
$$
For the chosen question the edited value converges too, by §1.4.3.
The bound
$$
 |\operatorname{read}(u_0,H,b_i,w,\tau,d)-F_i(\tau,d)|\le\varepsilon
$$
passes to the limit. The question was arbitrary, so this same word
works for every question.

Thus the mesh threshold for a particular edit can depend on the
edit. No common bound on the regularity of the edited arcs was
needed.

#### 1.6.19. Supply a common modulus from the force budget

Finally start with the initial field and the force alone. Keep
$H,m,R,\varepsilon$ fixed as in §1.6.17. Take common bounds $\|u_0\|_3\le L$ and
$\sup_{[0,H]}\|f\|_3\le K$ and assume
$$
3\left(\int_0^H W_{-1}(f(t))\,dt+R\right)\le G(u_0)-m.
$$
By §1.3.16 the original exists with the required reserve. By
§1.3.20 all the allowed replays exist.
Every original prefix has discount at least $m$. Hence the
estimate of §1.3.15 gives $\|u(t)\|_3\le(L+KH)/m^{32}$. Using the weaker
bound $W_0(u)\le8\|u\|_3$ implied by §1.1.4 and integrating its square gives the
common modulus
$$
\omega(h)=\left(\frac{8(L+KH)}{m^{32}}\right)^2h.
$$
The width in §1.6.18 can now be chosen from
$H,R,m,\varepsilon,L,K$ before choosing even the initial field.
One reader for that field serves every force within these bounds.

Could the returns of §1.6.3 have a common action modulus?
The three kicks were instantaneous. In §1.6.6 we could keep
the heat factor $\delta$ fixed and small while shortening
the two coasts. Together they still spend $(1-\delta^2)/256$
of action as $2h\to0$. This rules out a common modulus.
Here the common bounds on the initial field and force,
together with the reserve, give one.

### 1.7. What a signed observation adds

#### 1.7.1. Keep the difference vertical

An intervention may produce a Fourier coefficient, carry its effect
elsewhere, then leave that coefficient exactly zero. We first isolate
a geometry in which we can follow the transfer. The shear
used by Bardos, Titi and Wiedemann (§4.2) is the basic example.

Call a field **planar** if it is independent of $z$ and horizontal,
and **vertical** if it is independent of $z$ and points along $e_z$.
Two invariances hold on each common interval of existence.

* Planar initial velocity and planar force give a planar velocity.
* If a reference velocity is independent of $z$, a vertical difference
  of initial data and a vertical difference of forces give a vertical
  velocity difference throughout.

Both orthogonal projections delete frequencies with $k_z\ne0$.
On the remaining plane they keep respectively the horizontal or
vertical components. They preserve reality, the divergence condition
and mean zero, contract all the norms in use and commute with heat.
Sums of planar keys still have $k_z=0$. At every such $k\ne0$,
$\Pi$ subtracts $k(k\cdot\widehat u(k))/|k|^2$, a horizontal vector.
Thus planar self-interaction stays planar. For $w$ independent of
$z$ and $h=\psi(x,y)e_z$, $h\cdot\nabla=\psi\partial_z$ vanishes
on both fields. The only added transport is
$(w_x\partial_x\psi+w_y\partial_y\psi)e_z$. Its mean vanishes
since $\nabla\cdot w=0$, and $\Pi$ preserves its vertical rows.

Let $e$ be the part of the velocity $v$ outside the planar class in
the first case, or the part of the difference from the reference
outside the vertical class in the second. Put $w=v-e$. We get
$$
e_t=\Delta e+n,\qquad
n=P^\perp\big(B(v,v)-B(w,w)\big),
$$
where $P^\perp$ projects onto the corresponding complementary space. In
the second case $w$ is the reference plus a vertical field, so the
reference self-interaction cancels after projection. The force term
also cancels in both cases. By the nonlinear estimate of §1.1.4,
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
One can first sum over finite sets and increase them to all rows
using the same integrable bound. Thus $Y(t)=\int_s^t X$ has $Y'\le K^2Y$ and $Y(s)=0$.
Multiplication by $e^{-K^2(t-s)}$ gives $Y=0$, hence $e=0$.

#### 1.7.2. Scale only the vertical input

Let $h$ be planar with $G(h)>0$. Add **any** admissible vertical field
$w$ and prescribe **any** continuous $H^5$ vertical force $f$ up to
$H$. The run from $h+w$ reaches $H$ and has a global unforced future
there. Here $h$ evolves by unforced motion throughout.

Indeed choose $\lambda>0$ so small that
$$
3\lambda\left(W_{-1}(w)+\int_0^H W_{-1}(f(t))\,dt\right)<G(h).
$$
By the Lipschitz law of §1.1.3,
$G(h+\lambda w)\ge G(h)-3\lambda W_{-1}(w)$.
This leaves a strictly positive margin in the force budget of
§1.3.16 for $\lambda f$. We obtain a run $v$ from $h+\lambda w$
through $H$ and a global unforced coast from $v(H)$. Write $u(t)=S_t h$.
On both pieces $u$ stays planar and $z=v-u$ stays vertical by the
two invariances in §1.7.1. Its equation up to switch-off is
$$
z'=\Delta z+B(u,z)+\lambda f,
$$
since $B(z,u)=B(z,z)=0$. After switch-off the last term drops out.

Consequently $u+z/\lambda$ is an arc from $h+w$ driven by $f$, with
unforced arcs of every finite length after $H$. Linear combination
preserves the required regularity. On each such unforced arc use
(2) of §1.2.4 with its own starting state and zero residual. The price is
zero and the reference discount is positive, so the maximal coast
reaches its far end. This proves globality. The same argument works
from any initial date by translating the clock. It transfers existence
without transferring the numerical margin from the small experiment.

#### 1.7.3. Compare fresh readings by orthogonality

Let $h$ be planar with $G(h)>0$ and let $w\ne0$ be vertical. We claim
$$
0<G(h+w)<G(h).
$$
This gives a test for strict ordering that will require us to find
just one surviving Fourier coefficient.

Take the initial date itself as the horizon in §1.7.2. Both unforced
futures exist for all time, in particular $G(h+w)>0$. Write
$$
 u(t)=S_t h,\qquad z(t)=S_t(h+w)-S_t h.
$$
By §1.7.1 the first field stays horizontal and the second stays
vertical. Thus in each Fourier row,
$$
 |\widehat u(k)+\widehat z(k)|
   =\sqrt{|\widehat u(k)|^2+|\widehat z(k)|^2}
   \ge |\widehat u(k)|.
$$
At time zero some row of $w$ is nonzero, so the sum is strictly
larger then. By continuity there is a short prefix $[0,\eta]$ with
positive excess action
$$
 D=I_{h+w}(\eta)-I_h(\eta)>0.
$$
The excess can only increase thereafter by the same row inequality.
Consequently
$$
 e^{-I_{h+w}(t)}\le e^{-D}e^{-I_h(t)}\qquad(t\ge\eta).
$$
Taking limits proves the strict comparison, since $G(h)>0$. Among
terminal velocities differing from $h$ by a vertical field, equality of
the fresh readings therefore characterizes equality of the whole fields.

#### 1.7.4. Replay one push in two orientations

Take $0\le\tau<H$ and a real $C^1$ profile $a$ on the line. The two velocities
$$
u^X(t)=a(t)e_z\cos x,\qquad u^Y(t)=a(t)e_z\cos y
$$
are sustained by replacing $a$ with $a'+a$ in the respective formulas.
These forces are continuous in the required spatial regularity.
Each wave has zero self-advection, heat rate one, action density
$a(t)^2$, fresh value $\exp(-a(t)^2/2)$ and force size $|a'(t)+a(t)|$
in $W_{-1}$.
Insert the same kick
$d=\varepsilon e_x\cos y$ at $\tau$, taking $\varepsilon\ne0$.
Each replay keeps its own original force. At $\tau$ take $d$ as
the planar datum. Its fresh reading is $e^{-\varepsilon^2/2}>0$.
Both original velocities at the kick are vertical, as are their
forces. Vertical scaling in §1.7.2 therefore gives both replays $v^X,v^Y$
through $H$ with positive terminal readings at every amplitude.
For $a(H)=0$ the original terminal reading is one. The comparison
of §1.3.20 also gives a quantitative bound in either orientation,
$$
G(v(H))\ge 1-3|\varepsilon|\exp\!\left(\int_\tau^H a(t)^2\,dt\right).
$$

The suffix criterion of §1.3.17 applies when the right side is positive.
When it is nonpositive the inequality follows from $G\ge0$, while
vertical scaling still gives arrival and positivity.

#### 1.7.5. Identify the two driven rows

In §1.7.4 let $p(t)=e^{-(t-\tau)}$ and $h(t)=\varepsilon p(t)e_x\cos y$.
The parallel replay is exactly $v^Y=u^Y+h$, since neither field
transports the other. In the transverse replay the initial difference
from $h$ and the force difference are vertical. Thus
$v^X=u^X+h+w e_z$ for a scalar $w(x,y,t)$ starting at zero.

Subtract the equations for $u^X$ and $h$ from that for $v^X$.
Only $h$ transports a vertical field, and pressure projection leaves
the result unchanged. We get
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

#### 1.7.6. Uniqueness in a whole band of rows

Subtract two solutions of §1.7.5 with the same profile and
kick. The source cancels. The difference starts at zero.
To bound it in one row we need its two neighbours, then
theirs, with no last row. We can bound them all at once.

**Let the wind keep the time.** Each neighbour can supply
at most $|\varepsilon|p(t)/2$ times its own size. Add the two
multipliers in absolute value and integrate.
$$
 \sigma(t)=|\varepsilon|\int_\tau^t p(b)\,db
           =|\varepsilon|(1-e^{-(t-\tau)}).
$$
This clock is known before the replay. The action of §1.1.2
integrates $W_0(u)^2$ and depends on the motion itself.

Here is the estimate we shall use. On $[\tau,H]$ take continuous
rows $r_m$ uniformly bounded in row and time. Suppose
$$
 r_m'=-h_m r_m+F_m,\qquad h_m\ge0,\qquad
 |F_m(t)|\le\sigma'(t)\sup_n |r_n(t)|,
$$
with constant heat rates, continuous inputs and any continuously
differentiable nondecreasing $\sigma$ starting at zero.
If $|r_m(\tau)|\le B$ for every $m$, then
$$
                   |r_m(t)|\le B e^{\sigma(t)} .
$$

Why the exponential? If every row stays below $S e^{\sigma(t)}$
in magnitude then every input is bounded by the derivative of
that very function. Take the least such $S$,
$$
 S=\sup_{m,t}|r_m(t)|e^{-\sigma(t)}<\infty .
$$
Integrate each row with its heat factor $e^{-h_m(t-b)}\le1$ for $b\le t$.
Right derivatives suffice. After applying the integrating
factor, subtract the integral of the continuous right derivative.
What remains is constant by §1.1.5. We obtain
$$
 |r_m(t)|\le B+S\int_\tau^t \sigma'(b)e^{\sigma(b)}\,db
           =B+S(e^{\sigma(t)}-1).
$$
If $S>B$, divide by $e^{\sigma(t)}$. Every ratio is at most
$S-(S-B)e^{-\sigma(H)}$, short of the supremum by a fixed
positive amount. Hence $S\le B$.

For the difference above take $B=0$ and $h_m=1+m^2$.
Every row vanishes. The same proof works for the total vertical
rows at any fixed longitudinal frequency $k$. The heat rate
is $k^2+m^2$ and the input from each neighbour has multiplier
$-ik\varepsilon p/2$. Use $\sigma'=|k\varepsilon|p$. Uniqueness
requires no restriction on the size of the kick.

Superposition in $a$ for the vertical response follows by adding
the row equations at a fixed kick. The common kick is applied once
in each run.

#### 1.7.7. Recover two complex coefficients from one real number

The observation of §1.7.5 is the real number
$$
 \Theta_a=-\tfrac12\operatorname{Im}(w_1+w_{-1}).
$$
We can use it in place of the two coefficients because of two
symmetries. Recall $z_m=w_m/\varepsilon$ at nonzero amplitude.

Reflection $z_m\mapsto z_{-m}$ and the map
$z_m\mapsto(-1)^m\overline{z_m}$ both preserve the equations and
initial data. For the second map conjugation reverses the sign of
$i$ and adjacent rows have opposite parity. Uniqueness in §1.7.6 gives
$$
 z_m=z_{-m}=(-1)^m\overline{z_m},
 \qquad w_1=w_{-1}=-i\Theta_a .
$$

For the total vertical field we may argue directly at each
longitudinal frequency $k$, without dividing by $\varepsilon$.
The source and initial data
are zero unless $k=\pm1$, where they are real and confined to row
zero. Thus the total vertical field is supported on these two longitudinal
bands and has the same symmetries. The zero source outside the
bands forces zero rows by §1.7.6. Inside either band reflection
and conjugation still preserve the equations. This also works for
$\varepsilon=0$.

#### 1.7.8. Bound the difference from direct heat response

How much of the observation in §1.7.5 would we obtain by letting
the driven rows diffuse without carrying their effect any further?

Use the heat integral
$$
(\mathcal H_m b)(t)=\int_\tau^t e^{-(1+m^2)(t-u)} b(u)\,du,\qquad
R_a=\mathcal H_1(pa/4).
$$
Suppressing transport of $w$ gives just the direct vertical response
with $z_{\pm1}=-iR_a$ and all other selected rows zero. The horizontal
heat evolution $h$ remains present throughout the experiment.

With transport the equation of §1.7.5 gives
$$
 z_m=-i\mathbf1_{|m|=1}R_a
     -i\varepsilon\mathcal H_m\!\left(p\,\frac{z_{m-1}+z_{m+1}}2\right).
$$
Set $\gamma=|\varepsilon|(H-\tau)<1$ for the following estimates.
Integrating each row with its heat factor costs at most
$J=\int_\tau^H |pa/4|$ for the source. The neighbor term costs at
most $\gamma$ times the supremum of all row magnitudes. That
supremum is therefore at most $J/(1-\gamma)$. In particular
$$
\sup_{m,t}\left|z_m(t)+i\,\mathbf1_{|m|=1}R_a(t)\right|
\le E,\qquad E=\frac{\gamma J}{1-\gamma}.
$$
The supremum is finite before this estimate by the regularity of
the replay. In row one, §1.7.7 gives $w_1=-i\Theta_a$ and so
$$
 \left|\Theta_a/\varepsilon-R_a\right|\le E .
$$
At fixed $a$ this error tends to zero with $|\varepsilon|$. The
smallness restriction enters here, after arrival and uniqueness
have been secured.

#### 1.7.9. Read the transferred signal in rows zero and two

Keep the notation of §1.7.8. Even when the response in the two
driven rows vanishes at $H$, the neighboring rows can record its
past.

A row at the original frequency receives both driven rows. Integrating
its real part gives the exact identity
$$
\operatorname{Re}w_0(H)
=-\varepsilon p(H)\int_\tau^H \Theta_a(t,\varepsilon)\,dt .
$$
Indeed $e^{-(H-t)}p(t)=p(H)$, and the sum of imaginary parts in the
two neighbors is $-2\Theta_a$. This identity holds even without the bound
on $\gamma$, since it uses just the equation in row zero.

To compare the two receiving rows put
$$
M_k(a)=\int_\tau^H e^{k(t-H)} R_a(t)\,dt .
$$
The row at $m=2$ has heat rate five and receives rows one and three.
In its real part, after division by $-\varepsilon^2/2$, the integrand
is $p(H)e^{4(t-H)}(-\operatorname{Im}z_1-\operatorname{Im}z_3)$.
With $\gamma<1$, use §1.7.8 in rows one and three, where the
direct signals are respectively $-iR_a$ and zero. Since $p(H)\le1$,
we obtain
$$
\begin{aligned}
\left|-\frac{\operatorname{Re}w_0(H)}{\varepsilon^2}
      -p(H)M_0(a)\right|&\le p(H)(H-\tau)E,\\
\left|-\frac{2\operatorname{Re}w_2(H)}{\varepsilon^2}
      -p(H)M_4(a)\right|&\le 2(H-\tau)E .
\end{aligned}
$$
For a fixed profile both errors tend to zero with the kick magnitude.

#### 1.7.10. Cancel the direct response while retaining a transfer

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
The integral on the first line is positive. In particular by §1.7.9 one
**fixed** profile $a_*$ gives $\operatorname{Re}w_0(H)<0$ for every
sufficiently small nonzero kick of either sign even as $R_{a_*}(H)=0$.

To prepare for cancellation in the actual flow, compare both profiles. For sufficiently small
nonzero $\varepsilon$, the two estimates of §1.7.9 and the signs at
$k=0,4$ give the following signs of the actual terminal coefficients.
$$
\begin{array}{c|cc}
 &a_*&a_*'\\ \hline
\operatorname{Re} w_0(H)&-&-\\
\operatorname{Re} w_2(H)&+&-
\end{array}
$$
The matrix of these real coefficients has strictly positive determinant.
Hence a nontrivial linear combination of these profiles must leave
a signal in at least one of the two receiving rows.

#### 1.7.11. Cancel both actual driven rows at a prescribed kick

This time choose the profile **after** the kick. Use $\tau=1/2$,
$H=1$ and the two profiles of §1.7.10.

Choose $\delta>0$ in advance so small that
$3\delta(1+J_1+J_2)<1$, where $J_1,J_2$ are the integrals on
$[0,1]$ of the absolute sustaining amplitudes for the two profiles.
Restrict to $0<|\varepsilon|<\delta$ sufficiently small for the
determinant in §1.7.10 to be positive. Let $X,Y$ be the terminal
values of $\Theta$ at this kick for $a_*,a_*'$ respectively. Choose $\alpha,\beta$ so that
$$
|\alpha|+|\beta|=\delta,\qquad \alpha X+\beta Y=0 .
$$
Rescale $(Y,-X)$ if nonzero, and take $(\delta,0)$ otherwise.
The combination $a=\alpha a_*+\beta a_*'$ satisfies
$$
3\left(\int_0^1 |a'+a|+|\varepsilon|\right)<1.
$$
Both runs start from rest and satisfy the strict force budget of §1.3.20.

Row uniqueness in §1.7.6 identifies the selected rows of the transverse
change with the same linear combination of the basis rows. Consequently
$R_a(H)=\Theta_a(H,\varepsilon)=w_1(H)=w_{-1}(H)=0$.
The determinant forces a nonzero real part in $w_0(H)$ or $w_2(H)$.
The original vertical wave vanishes there. Strict comparison with
the horizontal reference in §1.7.3 now gives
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

#### 1.7.12. What the shared observations cannot determine

Consider the two orientations in §1.7.11. Could one recover the
edited fresh $G$ from observations of the originals, supplemented
by the two driven rows at the end of the edited run?

The originals agree in velocity and force through the kick and
at the horizon. Both return to rest at $H$. Each profile in
§1.7.10 and hence the combination
has zero signed impulse on the remaining interval. With the common
$a$ the two records of
$$
 |a'+a|,\qquad \int_0^t a(b)^2\,db,\qquad
 e^{-a(t)^2/2}
$$
agree at every clock by §1.7.4. These give the original force size,
accumulated action and fresh reading.

Even if one adds the terminal direct response computed from the
original vertical $x$ wave and both complex driven rows of the
edited terminal field, all three new entries agree. In the transverse
replay they vanish by construction. In the parallel replay there is
no original $x$ wave and the terminal field is $h(H)$.

Yet the two edited fresh readings are strictly ordered. Thus no
exact function of this information can return the edited fresh $G$,
even for this prescribed kick.

#### 1.7.13. Recover the profile from a signed trace

The preceding obstruction used the terminal values of the two
driven rows. What if we keep the same scalar observation throughout
the replay?

Return to general $0\le\tau<H$ in the transverse geometry. Fix one
nonzero kick with $\gamma<1$ and compare two profiles $a,b$. Then
$$
 \Theta_a(t,\varepsilon)=\Theta_b(t,\varepsilon)
 \quad(\tau\le t\le H)
 \quad\Longleftrightarrow\quad
 a=b\text{ on }[\tau,H].
$$
Indeed subtract the row systems of §1.7.5. Write $D_m=z_m^a-z_m^b$.
Equality of the traces gives $D_1=D_{-1}=0$ throughout by
§1.7.7. On every other row integration bounds the difference by
$\gamma$ times the common supremum of all differences. Since the
two omitted differences vanish, that supremum is at most itself
times $\gamma<1$. Hence all rows agree.

The equation in row one now gives
$$
 0=D_1'=-i\,p(a-b)/4\qquad(\tau\le t<H).
$$
The factor $p$ is positive and continuity includes the last clock.
Conversely equal profiles give equal rows by uniqueness.

What the whole trace supplies is the derivative on the left.
We next keep just the final clock and vary the kick instead.

#### 1.7.14. Read the coefficients by varying the kick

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
The case $n=0$ is the direct estimate of §1.7.8, and each subsequent error
comes from the previous error through a transfer of norm at most
$\gamma$. Each step changes the row index by one, so $K^a_{j,m}$
vanishes unless $m+j$ is odd. Taking row one yields
$$
\Theta_a(H,\varepsilon)
=\varepsilon\sum_{k\ge0}(-1)^k\varepsilon^{2k} K^a_{2k,1}(H).
$$

How many terms enter $K^a_{2k,1}$? A walk from $1$ or $-1$ to
$1$ needs $k$ or $k+1$ upward steps among $2k$. This gives
$\binom{2k}{k}+\binom{2k}{k+1}=\binom{2k+1}{k}$
[walks, A001700](https://oeis.org/A001700).
Take absolute row numbers and put a zero at each end. This gives
a Dyck path of $2k+2$ steps, staying at or above zero. If it
returns to zero $r$ times, the last excursion must be positive
and each earlier one can take either sign. The $2^{r-1}$ walks
for this path give the same integral since the heat rate at
row $m$ depends only on $m^2$.
At $k=2$ there are $2,2,1$ paths with one, two and three
[returns, A033184](https://oeis.org/A033184), respectively.
They account for $2+4+4=10$ walks.

Two profiles agree in this test along nonzero amplitudes accumulating
at zero exactly when every $K^{a-b}_{2k,1}(H)$ vanishes. Indeed, if
a first nonzero coefficient exists, divide the difference through that
order by $\varepsilon^{2k+1}$. The remaining error is bounded after division by
$(H-\tau)^{2k}E$ for the difference profile. This tends to zero,
contradicting agreement. Conversely
if every coefficient vanishes, the series gives equality at every
nonzero amplitude with $\gamma<1$.

#### 1.7.15. Defeat a finite list of terminal experiments

In §1.7.14 the observer can vary amplitude at a fixed date. Suppose
only finitely many values $\Theta_a(H,\varepsilon)$ and coefficients
$K^a_{2j,1}(H)$ are requested. We will match all their values for the zero profile with a
nonzero one.

For a bound $|a|\le C$ with $C>0$, restrict the listed
nonzero kicks to $\gamma<1$ and $3|\varepsilon|<e^{-(H-\tau)C^2}$.
The second inequality keeps even the general suffix criterion
of §1.3.17 available on the entire cap.

With $n$ listed numbers choose $n+1$ nonzero $C^1$ pulses of magnitude at most
$C$ in disjoint subintervals of $(\tau,H)$, for example squared
products of the distances to the endpoints inside each interval,
scaled down and extended by zero. Call these pulses $f_1,\ldots,f_{n+1}$ and the listed measurements
$\ell_i$. Each $\ell_i$ is linear by §1.7.6 or the recursion of §1.7.14.
Consequently the $n$ equations
$$
 \sum_{j=1}^{n+1}\lambda_j\ell_i(f_j)=0,\qquad 1\le i\le n,
$$
admit a nonzero vector $\lambda$. Normalize
its sum of absolute coefficients to one. The combined pulse is
nonzero, respects the cap and gives zero in every listed test by
linearity and uniqueness.

Here the profile is chosen after the finite list. A profile that
evaded a whole sequence of kicks accumulating at zero would face
all the coefficient conditions at once.

#### 1.7.16. Bound what a later crossing can undo

Suppose $a\ge b$ on
$[\tau,d]$ for some $d\le H$, with $a(x)>b(x)$ at some $x<d$
in this interval. Allow arbitrarily many crossings after $d$. Then
$K^{a-b}_{2j,1}(H)>0$ for every sufficiently large $j$. In particular,
every sufficiently small nonzero kick separates the two profiles
at the single clock $H$.

Split $a-b=f-g$ into its positive and negative parts.
For either input $h$ put $P^h_{j,m}=K^h_{j,m}+K^h_{j+1,m}$.
The recursion in §1.7.14 preserves nonnegativity for continuous inputs.
Adding adjacent orders gives
$$
 P^h_{j+1,m}=\mathcal H_m\!\left(
 p\,\frac{P^h_{j,m-1}+P^h_{j,m+1}}2\right),
$$
with both parities represented.
At unit kick the clock of §1.7.6 advances between $u$ and $t$ by
$$
 C(u,t)=\sigma(t)-\sigma(u)=\int_u^t p(y)\,dy,\qquad V_n(u,t)=C(u,t)^n/n!.
$$
Choose $x<B<d$ and then an integer $M>1$ so large that
$\rho C(B,H)>C(d,H)$, where $\rho=1-1/M$.
This is possible since $p>0$ and $B<d$.

For $g$ every pair vanishes through $d$. Bound $P^g_{M,m}$ by
a common constant $A$ on $[d,H]$. Only finitely many rows are
occupied at this order. Dropping the heat factors gives
$P^g_{M+n,m}(t)\le A V_n(d,t)$ there by induction, since integrating
$p(t)V_n(d,t)$ from $d$ gives $V_{n+1}(d,t)$.

Can the signal present by $B$ use its longer clock despite heat loss at each transfer?

#### 1.7.17. Preserve the sign of the earlier signal at high orders

For the positive part $f$ of §1.7.16 use $w_m=\max(M-|m|,0)$.
Its neighbor average equals $w_m$
at $0<|m|<M$ and is $M-1$ at zero. Thus everywhere it is at
least $\rho w_m$. Every row with $w_m>0$ can be reached from a driven
row by $M$ or $M+1$ steps. The shorter path to the nearest
driven row has length at most $M$, and we can add pairs of opposite
steps to reach the required length of matching parity. Since $f(x)>0$, the positive heat kernels
give $P^f_{M,m}(t)>0$ on $[B,H]$ on each such row. Taking finitely
many minima gives $P^f_{M,m}(t)\ge c w_m$ there for some $c>0$.
With $D=1+M^2$ the next transfers give
$$
 P^f_{M+n,m}(t)\ge c w_m e^{-D(t-B)}\rho^n V_n(B,t).
$$
Where $w_m>0$, $|m|<M$, so $1+m^2\le D$. Keep the integral from $B$ and use
$e^{-(1+m^2)(t-y)} e^{-D(y-B)}\ge e^{-D(t-B)}$.

At $m=1,t=H$ the difference of pairs, multiplied by $n!$, is
bounded below by
$$
 c w_1 e^{-D(H-B)}(\rho C(B,H))^n-A C(d,H)^n.
$$
This is eventually positive by the choice of $M$. Taking $M+n$ even removes the second term of
each pair by parity. Thus $K^{a-b}_{2j,1}(H)>0$ for all large $j$. By §1.7.14
every sufficiently small nonzero kick separates the two profiles.

A time trace lets us use the derivative in a driven row. Varying
amplitude at one date combines all transfers of each order into a
single integral measurement. Whether all these terminal measurements
together identify every $C^1$ transverse profile remains open here.
The next experiment restricts the unknown to finitely many modes at
release and observes its unforced evolution.

### 1.8. What one instant can supply

#### 1.8.1. What the slabs measure

Look again at the still photograph. Suppose we could measure the
integral of velocity in every slab $a<x<b$. With normalized volume
the result is $(2\pi)^{-1}\int_a^b Pu(x)\,dx$, where
$$
 Pu(x)=\frac{1}{(2\pi)^2}\int u(x,y,z)\,dy\,dz .
$$
Taking averages on shrinking intervals recovers this continuous
transverse mean. Even all possible cuts give only $Pu$. Can
successive time derivatives fill in the missing information?

Set the elapsed time to zero when the force is switched off. Launch from rest by one kick with velocity
$$
 b e_x\cos y+c e_z\cos x\cos(Ny),\qquad
 N\ge1,\quad bc\ne0,\quad 3(|b|+|c|)<1
$$
for an integer $N$. The bound on the price is independent of $N$, since the four vertical coefficients each have length $|c|/4$ and all key lengths are at least one. Hence §1.2.2 gives a global coast. By §1.7.1 the horizontal part simply decays and the vertical part obeys a linear transport and heat equation. At longitudinal frequency one its rows $z_j(t)=\widehat u_z(1,j,0;t)$ satisfy
$$
 z_j'=-(1+j^2)z_j-\frac{ib}{2}e^{-t}(z_{j-1}+z_{j+1}).
$$
Only longitudinal frequencies $\pm1$ occur in the vertical
velocity. At any other frequency $k$ the rows start at zero,
are bounded on compact time intervals by regularity and obey
the homogeneous equation with $\sigma'=|kb|e^{-t}$ in §1.7.6.
They stay zero. The mean is therefore $2e_z\operatorname{Re}(e^{ix}z_0)$.

#### 1.8.2. Delay the first visible derivative

At release only $z_{\pm N}=c/4$ are nonzero. Iterating the row equation
of §1.8.1 gives continuous right derivatives of all orders. Each
differentiation brings the signal at most one row nearer zero. Thus
$$
 z_0^{(k)}(0^+)=0\quad(0\le k<N),\qquad
 z_0^{(N)}(0^+)=(-ib/2)^N c/2.
$$
To verify the coefficient, expand each derivative by the product rule and the row equations. A term involving initial row $N$ at order $N$ must take the upper neighbor at every step. Differentiating a scalar factor or taking the diagonal would leave too few steps. The lower neighbor gives the single other path, starting from $-N$. Each path contributes $(-ib/2)^N c/4$.

Project the last derivative onto its direction at zero. That real projection stays positive for a short time by continuity. Integrating $N$ times from zero shows that $z_0(t)$ is nonzero throughout a short open interval after release.

Replace $c$ by $-c$. The vertical motion changes sign, so every sufficiently short positive delay separates the means. The opposite vertical components have equal lengths and are orthogonal to the horizontal components row by row. Thus $W_0$, the action and the fresh $G$ agree at all elapsed times, the last by taking the infimum on each suffix. One can prescribe any finite depth of silence by choosing $N$ large enough. The pair can depend on the depth.

#### 1.8.3. Fix the wind before choosing the input modes

We now limit the number of available input modes. Replace the cosine wind by a sine, with a sign chosen so the coupling coefficients are real. Write $B_*>0$ for a budget and fix $r$ with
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
The brackets denote the normalized spatial integral of the product. Every release starts with $S(0)=0$. The horizontal wind is a single wave with a global coast, and the rest of the input is vertical. Thus §1.7.2 gives a global coast for every $b$. We shall prove that $L$ exists and ask what it saves the observer.

Give the observer any $m+1$ positive dates in nondecreasing order. A block of $p$ copies of a date $T$ means the $p$ observations
$$
 S(T),\, S'(T),\,\ldots,\, S^{(p-1)}(T).
$$
These observations determine $b$ uniquely. In particular, **the value and the first $m$ derivatives at one positive instant suffice**. If $L$ is supplied separately, any $m$ dates suffice under the same rule. We will prove both assertions by counting the positive zeros of $S$ with multiplicity. A nonzero $b$ has at most $m$ such zeros, at most $m-1$ if $L=0$.

The number of observations without $L$ is sharp. Any $m$ scalar readings fixed in advance, each a derivative of $S$ of any chosen order (including zero) at a positive date, can miss a nonzero input even under the budget of §1.8.11.

We shall also run the question backwards. Once we have the
dates, which lists of readings can we prescribe under the budget?

#### 1.8.4. Prove that the limiting amplitude exists

Use the finite input of §1.8.3, keeping **all** the rows generated
by the evolution. The limit $L$ will follow from a uniform estimate
on those rows.

The horizontal velocity is $-2re^{-t}e_x\sin y$. The vertical component evolves by heat and transport in this velocity. Writing $z_j(t)=\widehat u_z(1,j,0;t)$ as in §1.8.1, multiplication by $2re^{-t}\sin y$ after $\partial_x$ gives
$$
 z_j'=-(1+j^2)z_j+r e^{-t}(z_{j-1}-z_{j+1}),\qquad j\in\mathbb Z. \tag{4}
$$
There is no truncation. On any $[0,T]$ the rows are bounded uniformly by continuity in $\|\cdot\|_3$. Multiply them by $e^t$ and put $Z_j=e^t z_j$.
The common heat decay cancels, giving
$$
 Z_j(t)=e^{-j^2t}Z_j(0)+r\int_0^t
 e^{-j^2(t-s)}e^{-s}(Z_{j-1}-Z_{j+1})(s)\,ds .
$$
Let $M_0$ be the initial supremum of the row magnitudes.
The two neighbours in this integral give $\sigma'=2|r|e^{-t}$ in §1.7.6. On every finite
interval we obtain
$$
 |Z_j(t)|\le M_0 e^{2|r|(1-e^{-t})}\le 2M_0 ,
$$
since $2|r|<1/2$ and $e^{1/2}<2$. Taking zero initial bound
for the difference gives uniqueness among rows uniformly
bounded on each compact time interval.

At $j=0$ there is no heat decay left. Hence
$$
 |Z'_0(t)|\le 4|r|M_0 e^{-t}.
$$
This bound is integrable on $[0,\infty)$ and
$C(t)=-\operatorname{Im} Z_0(t)$ has a finite limit $L$.

#### 1.8.5. Write the observations as linear functions of the input

Initially $z_{2j+1}(0)=i(2j+1)b_j$ for $0\le j\le m$. The other positive rows and row zero vanish. Negating the index multiplies the initial row by $(-1)^j$ at index $j$. The transformations $z_j\mapsto-\overline{z_j}$ and $z_j\mapsto(-1)^j z_{-j}$ preserve (4) and the data. By uniqueness in §1.8.4 the rows stay imaginary with this reflection law. Put $v_j=\operatorname{Im}z_j$ for $j\ge0$. The equation at zero is $v_0'=-v_0-2r e^{-t}v_1$. In every row the coefficient of the next row is nonzero. All rows are smooth for $t>0$ by induction on derivative order in (4).

For each $k\ge0$ let $U_{jk}(t)$ be the solution on the half-line of indices starting with a unit entry at $k$ and zeros elsewhere. To get these columns, use the same wind and specify the vertical coefficients at $(1,k,0)$ and $(1,-k,0)$ to be $i$ and $(-1)^k i$, using a single entry for $k=0$. Complete by conjugacy at opposite keys. These vertical fields are admissible. By vertical scaling in §1.7.2 every such coast is global. The two symmetries hold for these initial rows too. Take the imaginary parts of the vertical rows to get the desired columns. Finite linear combinations of columns satisfy the same equation. By uniqueness they give the solution with the corresponding initial rows. In particular
$$
 v_i(t)=\sum_{j=0}^{m}(2j+1)b_j U_{i,2j+1}(t).
$$
Thus $S=-v_0$, each of its derivatives at a positive date and the limit $L$ are linear in $b$.

#### 1.8.6. Invert every leading square block

At a date $T$ we want to reproduce the first $J+1$ rows of a
solution using only the first $J+1$ columns of §1.8.5. Why should
such a fit be possible when arbitrarily high rows can feed back
into the observed ones?

Take $T\ge0$ and consider the square matrix
$$
 U^J(T)=(U_{jk}(T))_{0\le j,k\le J}.
$$
A vector in its kernel gives a solution $w$ by taking the corresponding linear combination of the first $J+1$ columns. All rows above $J$ are zero initially. All rows through $J$ vanish at $T$. Put
$$
 \mu=1+J^2+1/2,\qquad M=\sup_{j\ge0,\ 0\le t\le T}e^{\mu t}|w_j(t)|.
$$
This is finite for fixed $T$. In the weighted equation the diagonal is $\mu-1-j^2$. It is at least $1/2$ through $J$, at most $-1/2$ above $J$. For the rescaled rows $q_j=e^{\mu t}w_j$, write
$q'_j=\lambda_j q_j+F_j$ with $\lambda_j=\mu-1-j^2$ and
$F_j$ the neighbor term. Use the known zeros at the two ends,
integrating the first group backwards and the second forwards,
$$
 q_j(t)=
 \begin{cases}
 -\int_t^T e^{-\lambda_j(s-t)} F_j(s)\,ds & j\le J,\\
 \phantom{-}\int_0^t e^{\lambda_j(t-s)}F_j(s)\,ds & j>J .
 \end{cases}
$$
Each exponential kernel has integral at most two. The sum of absolute neighbor coefficients is at most $2|r|$, including at zero. Thus $M\le4|r|M$, forcing $M=0$. The initial vector must vanish.
Thus $U^J(T)$ is invertible at every date, including release.

#### 1.8.7. Turn a stationary fitted coefficient into a zero

With §1.8.6 available we can fit the first $J+1$ rows at every
clock. How does the fit change when we include one more row?

Solve for $a^J(t)$ and denote the last fitted coefficient by $f_J(t)$,
$$
 \sum_{k=0}^J U_{ik}(t)a^J_k(t)=v_i(t)\quad(0\le i\le J),
 \qquad f_J=a^J_J.
$$
The coefficients are continuous up to release and smooth afterwards by the determinant formula. For $t>0$ the crucial implication is
$$
 f'_J(t)=0\quad\Longrightarrow\quad f_{J+1}(t)=0. \tag{5}
$$
Differentiate the equations for $i<J$. Terms differentiating a column cancel the derivative of the fitted row because every neighbor used in that row already agrees. Thus the first $J$ rows of the matrix annihilate $(a^J)'$. If the last component of this derivative is zero, invert the smaller block to conclude that every component is zero. For $J=0$ this is immediate.

The differentiated equation for $i=J$ now forces agreement at $J+1$ because its coefficient is nonzero. Appending zero solves the next fit, proving (5).

The step advances by one row without needing the magnitude or sign
of the next coefficient. In particular between two positive zeros
of $f_J$ there is a zero of $f_{J+1}$ by Rolle's theorem.

#### 1.8.8. Read the zeros supplied by the endpoints

We need two boundary values for the fitted coefficients of §1.8.7.
The first comes from the initial support of the input. At release
the column matrix is the identity and
$$
 f_J(0)=v_J(0),
$$
so **each even fit starts at zero**. Consequently if $J$ is even
and $f_J$ vanishes at $T>0$, we can use Rolle's theorem also on
$[0,T]$ to get a positive zero of $f_{J+1}$ before $T$.

The second boundary value comes from the extra observation $L$.
The fit at level zero reads
$$
 f_0(t)=\frac{v_0(t)}{U_{00}(t)}
       =\frac{-C(t)}{e^t U_{00}(t)} .
$$
Apply the rescaled derivative bound of §1.8.4 to column zero,
whose initial supremum is one. We obtain
$$
 |e^t U_{00}(t)-1|\le 4|r|\int_0^t e^{-s}\,ds\le4|r|<1.
$$
Thus $L=0$ gives $\lim_{t\to\infty} f_0(t)=0$.

Suppose $f_0$ vanishes at a positive date $T$ and $L=0$. We can
now use one more gap, from $T$ to infinity. If $f_0$ is identically
zero there, any interior point works in (5). Otherwise choose a
point with nonzero value and go far enough that the absolute value
has fallen below that one. On the closed interval from $T$ to this
far point the absolute maximum is nonzero and interior. Hence
$f'_0$ vanishes there. In either case (5) gives a zero of $f_1$
after $T$.

**Two input rows.** Take $m=1$, with rows one and three.
Suppose $S$ vanishes at two distinct positive dates. So does $f_0$.
Since $f_0(0)=0$, Rolle's theorem and (5) give a zero of $f_1$ before the first
date and another between the dates. Between these lies a zero of
$f_2$. Using $f_2(0)=0$ gives a positive zero of $f_3$.

Thus $f_0,f_1,f_2,f_3$ have at least $2,2,1,1$ positive zeros respectively. But the fit through
row three already contains the entire input, so $f_3\equiv3b_1$.
Its zero forces $b_1=0$. Now the fit through row one is exact
too, so $f_1\equiv b_0$ and $b_0=0$.

#### 1.8.9. Carry a repeated date through the fits

A positive zero of $S$ counts $p$ times if the first $p$ readings
at that date in §1.8.3 vanish. We need to know what remains of
these $p$ zeros after a step of (5).

A block of $p$ vanishing observations at $T$ means that $v_0$ vanishes through order $p-1$ there. Solving the equation in row zero for $v_1$ gives vanishing through order $p-2$ if $p>1$. Indeed
$$
 v_1= -\frac{e^t}{2r}(v_0'+v_0),\qquad
 v_{j+1}=v_{j-1}-\frac{e^t}{r}\big(v'_j+(1+j^2)v_j\big)
 \quad (j\ge1).
$$
Continue along the rows. At step $j$ the term $v_j'$ consumes one derivative, both lower terms have the required vanishing, and division by the smooth nonzero upper coefficient preserves it. Thus $v_i(T)=0$ for $0\le i<p$. Inverting the successive leading blocks gives
$$
 f_0(T)=f_1(T)=\cdots=f_{p-1}(T)=0.
$$

Here is the counting rule. At level $J$ a block of $p$ copies of a positive date stands for zeros of $f_J,\ldots,f_{J+p-1}$ there. Each gap between two different dates gives one interior zero of $f_{J+1}$ by Rolle's theorem and (5). A repeated block gives $p-1$ copies of that date at the next level, since those zeros are already present. For $k\ge1$ entries at $q$ distinct dates this gives $(k-q)+(q-1)=k-1$ entries before endpoint gains.

#### 1.8.10. Count the zeros and recover the input

Suppose $b\ne0$. Assume either that $S$ has $m+1$ positive zeros
or that $L=0$ and $S$ has $m$ positive zeros, counting multiplicity.
We have that many entries at level zero by §1.8.9.

Apply the counting rule of §1.8.9 and the endpoint gains of §1.8.8.
For $m+1$ entries, the gaps and retained entries supply $m$ at
level one. The release zero supplies one more. For $m$ entries and
$L=0$, we get $m-1$ and gain one from release and one from infinity.

Either way we have $m+1$ positive entries at level one. Each pair of further steps loses only one, since the intervening even level contributes the release zero. At level $2j+1$ there are at least $m+1-j$ entries for $0\le j\le m$. If the largest initially occupied row is $J$, it is one of these odd indices. Yet the fit through $J$ uses exactly the initial coefficients at every clock by linearity and uniqueness. Its last coefficient is a nonzero constant. This contradiction proves both zero counts.

Apply the counts to the difference of two inputs, using linearity in §1.8.5. Equal finite observations supply the positive zeros. Equal limiting amplitudes, when supplied, give the zero limit needed for the second count.

This proves the recovery assertions of §1.8.3, including the case
where all dates coincide. With $m+1$ copies of one positive date
we read $S$ and its first $m$ derivatives. Knowing $L$ lets us
stop one derivative earlier.

#### 1.8.11. Fit a nonzero invisible input inside the budget

Fix the wind and modes of §1.8.3. The two budget requirements are
$$
 3W_{-1}(u(0))<B_*,\qquad G(u(0))>e^{-B_*}.
$$
Can some other choice of $m$
scalar observations recover the input without $L$? We will allow
any $m$ preassigned derivatives of $S$ at positive dates, of any
orders including zero, with no condition on repeated dates.

Each odd mode $k=2j+1$ contributes four coefficients of length $k|b_j|$ at keys of length $\sqrt{1+k^2}$. Thus
$$
 3W_{-1}(u(0))\le6|r|+12\sum_j|b_j|.
$$
Choose $\delta>0$ so that
$$
 6|r|+12(m+1)\delta<\min(B_*,1-e^{-B_*}).
$$
The strict inequality for $r$ allows this choice. Thus the whole
cube $\max_j|b_j|\le\delta$ has price below $B_*$ and below
$1-e^{-B_*}$. §1.2.2 then gives $G(u(0))>e^{-B_*}$. Conversely the price bound alone implies $|b_j|\le B_*$ by retaining a single key and using $\sqrt{1+k^2}\le3k$.

By §1.8.5 the $m$ derivative readings impose only $m$ linear equations on $m+1$ coefficients. Give all of them target zero and choose a nonzero vector in the kernel. Scale it into the cube. The zero profile and this nonzero profile now give identical answers and both meet the budget.

Thus even under both restrictions on size, omitting one reading
from the count in §1.8.10 can lose uniqueness.

#### 1.8.12. Choose one scale for every target at fixed dates

We can reverse the recovery argument and prescribe the responses.
Keep the wind fixed as in §1.8.3.

For $0<d_1<\cdots<d_m$ there is one scale $c>0$ such that for every $y\in[-1,1]^m$ there is a unique input with
$$
 L=0,\qquad C(d_i)=c y_i,\qquad
 3 W_{-1}(u(0))< B_*,\qquad G(u(0))>e^{-B_*}.
$$
The price and the action of the whole coast are both below $B_*$. The wind can be fixed before $m$ is chosen.

The linear map from $b$ to $L$ and the $m$ readings of $C$ at distinct positive dates is square. Multiplication by $e^t$ preserves zero multiplicity by the product rule and its inverse. The zero count of §1.8.10 gives trivial kernel, hence invertibility. The same holds with derivatives in place of repeated dates. The remaining constraint on the size of these targets comes from the budget.

For fixed distinct dates apply the inverse to $(0,y)$. As the target
ranges over the compact cube, these inputs have a common bound $D>0$
in maximum norm. Choose $0<c\le\delta/D$ with $\delta$ from §1.8.11.
The input obtained by multiplying by $c$ belongs to the admissible
cube, has $L=0$ and realizes the requested readings. Uniqueness comes
from the inverse. The fresh reading at release bounds the whole
action since the unforced motion is global and the action is
$-\log G(u(0))$.

A target of alternating signs puts a zero in every intervening gap, exhausting the count of $m-1$ when $L=0$. For $m\ge2$ one can place a sign change arbitrarily late by choosing the input after the dates, even though each such input has only finitely many changes.

#### 1.8.13. Turn nearby dates into derivatives

Fix $T>0$ and $m$ distinct real offsets $s_i$, ordered increasingly by relabeling. Set $d_i=T+h s_i$ for small $h>0$, so the dates are positive. Let $c_*(h)$ be the supremum of the positive scales in the prescription of §1.8.12, requiring **every** target in the cube at that scale. Put $n=m-1$. There are constants $\alpha,\beta>0$, independent of $h$, such that for all sufficiently small $h>0$,
$$
 \alpha h^{m-1}\le c_*(h)\le\beta h^{m-1}.
$$
The argument does not require the supremum to be attained.

The first step is to obtain a nonsingular limit for the measurements. Let $J$ send $b$ to $L$ followed by the $m$ entries $C^{(k)}(T)/k!$, $0\le k\le n$. Recovery in §1.8.10 for repeated dates and the product rule make $J$ invertible. The matrix $V_{ik}=s_i^k$ is invertible too, since a polynomial of degree at most $n$ vanishing at $n+1$ distinct points is zero. For $w_i=C(T+h s_i)$, Taylor expansion gives
$$
 w_i=\sum_{k=0}^n s_i^k h^k C^{(k)}(T)/k!+o(h^n).
$$
Indeed, for $n>0$ integrate the continuous $n$th derivative $n$ times from $T$. Replacing it by its value there leaves error bounded by $|hs_i|^n/n!$ times its oscillation over that interval. For $n=0$ use continuity.

Keep $L$ and transform $w$ to the entries $h^{-k}(V^{-1}w)_k$. Applying the expansion to each input basis column shows that the transformed measurement matrix tends to $J$. Indeed the error in coordinate $k$ is $o(h^{n-k})$ and $0\le k\le n$. Its inverse tends to $J^{-1}$ by the determinant formula.

#### 1.8.14. Find the surviving direction in the inverse

Let $n=m-1$ and let $J,V$ be the matrices of §1.8.13. We want
a common bound on the inputs that realize every target in a cube
of side $2h^n$.

Write $P_h y$ for the linear solution with $L=0$ and $w=h^n y$. Its transformed targets after the first coordinate are $h^{n-k}(V^{-1}y)_k$. Only the last can survive as $h$ tends to zero. More precisely,
$$
 \big(0,(h^{n-k}(V^{-1}y)_k)_{k=0}^n\big)
 \longrightarrow (V^{-1}y)_n e_{\rm last}.
$$
The inverse of the transformed measurement matrix tends to $J^{-1}$
by §1.8.13. Consequently, as a limit of matrices,
$$
 P_h y\longrightarrow (V^{-1}y)_n\,J^{-1}e_{\rm last},
$$
where $e_{\rm last}$ is the last coordinate vector. The last row of $V^{-1}$ and the last column of $J^{-1}$ are both nonzero. The limiting map has rank one.

For the three dates $T-h,T,T+h$, the surviving functional is $(y_1-2y_2+y_3)/2$, the quadratic coefficient of the interpolating polynomial at $-1,0,1$. The second difference selects precisely the coordinate that survives the limit. For these four input modes, a value, a slope and a curvature at $T$ recover the input if we know $L$. If we can also measure the third derivative, we can finish at $T$ without observing the distant future.

#### 1.8.15. Prove the sharp power of the spacing

We can now bound the supremum $c_*(h)$ of §1.8.13 from both sides.
The rank-one limit in §1.8.14 is enough. Recall that $P_h y$
produces the samples $h^n y$ with $L=0$, where $n=m-1$.

By convergence the entries of $P_h$ are bounded. For some fixed $\alpha>0$, $\alpha P_h y$ fits inside the small admissible cube of §1.8.11 for all $y$ in the target cube and all sufficiently small $h$. This gives $c_*(h)\ge\alpha h^n$.

Conversely some entry of $P_h$ has magnitude bounded below by a fixed $\kappa>0$. Choose the coordinate target selecting its column. At any successful scale $c$ the input has to be $(c/h^n)$ times that column by uniqueness. The coefficient bound of §1.8.11 gives $c\le B_*h^n/\kappa$. Taking the supremum proves the upper bound.

We have proved
$$
 \alpha h^{m-1}\le c_*(h)\le (B_*/\kappa)h^{m-1}.
$$
For the three dates $T-h,T,T+h$, asking the signal to go down and
come back up can thus cost two powers of the spacing.

The first photograph in this paper specified the entire velocity. The photograph here gives a single signed component of a mean. What it can tell us depends on which motions we have left free and what else we have kept. In particular the counting proof used the last occupied row at release. It gives no such conclusion for an arbitrary profile.

### 1.9. Tracer velocities at release

#### 1.9.1. Two drives give the same labeled motion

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

Use the two orientations in §1.7.4, blue for $X$ and gold for $Y$.
The fluid is periodic. The square only selects the tracers. There
are no walls, free surface or gravity waves. Put
$$
 s=\tfrac12,\qquad H=1,\qquad
 P(t)=-\tfrac85\sin^4(\pi t)\quad(0\le t\le1),\qquad a=P',
$$
extending $P$ by zero. The first two derivatives vanish at both ends.
The two original velocities are
$$
 u^X(t)=a(t)\cos x\,e_z,\qquad
 u^Y(t)=a(t)\cos y\,e_z.
$$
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
velocities there are $a(t)\cos r$. The initial positions agree because $P(0)=0$, and the same identity
at $1$ brings every tracer home. Mark two tracers with lights.
At $s$ the light at label $0$ is in the trough and the one at
label $\pi$ is on the crest. We will follow these same two
particles after the push.

#### 1.9.2. Integrating the paths after the push

At $s=1/2$ every particle in either fluid has stopped. Its position
on the labeled thread is $(r,r,-\tfrac85\cos r)$.
We now let both prescribed drives continue to $H=1$.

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
In blue the tracers with nonzero horizontal speed cross the bands of the drive $\cos x$.
If $V$ denotes the blue vertical velocity, its height is
$$
 Z_r(t)=P(s)\cos r+\int_s^t V(x_r(b),r,b)\,db.
$$
§1.7.4 supplies the replays and their global coasts even for
this kick of four. The vertical velocity is independent of height.
It is continuous along the horizontal path by continuity in $H^3$
and the bound on $W_0$ in §1.1.4. Thus the integral solves the
tracer equation and the successive integrations give uniqueness.

Thus the projection $(x_r,y_r)$ agrees for every label through the
whole replay. To distinguish these motions by position we need the
third coordinate.

#### 1.9.3. Cutting both drives at the push

Compare §1.9.2 with a second intervention at the same clock.
Keep the original history up to $s=1/2$, so that $P(s)=-8/5$ and
the velocity before the push is zero. Write $H=1$ for the old finish.

If we stop both drives at $s$ and give the same
push, both heights stay at $P(s)\cos r$. Indeed the post-kick velocity is now just
$$
 h(t)=4e^{s-t}\cos y\,e_x,\qquad t\ge s,
$$
a single unforced wave. The horizontal motion is unchanged. From $H$ onward even the whole velocity field in this
experiment agrees with gold in the preceding one. Yet label $0$
is at height $-8/5$ in one film and zero in the other. The two
positions agree exactly at the labels with $\cos r=0$. A photograph
of the velocity can settle every question about its unforced future
and leave this question about its tracers unanswered.

There are two clocks here. The fresh reading of either early cut is
$e^{-8}$ just after the push and $e^{-8/e}$ at the old finish. Indeed by §1.1.8
the shear of amplitude $b$ has reading $\exp(-b^2/2)$, and its
amplitude decays from $4$ to $4e^{-1/2}$ between these dates.

The gold replay with the drive retained has this same velocity
at $H$ because $a(H)=0$. At the same fresh reading we see a height difference of $8/5$
at label zero.

#### 1.9.4. The equation for the central coefficient

The estimate in §1.7.8 for a small kick used
$|\varepsilon|(H-s)<1$. Here the product is two. We first give
a different argument. Allow $0\le s<H$ to vary with
$$
 19(H-s)^2<8.
$$
The 19 comes from the curvature bound in §1.9.5 and the 8
from the chord estimate in §1.9.6. In our films $s=1/2$ and
$H=1$, so $19(H-s)^2=19/4<8$.

Use the same kick of four with **any** $C^1$ profile $a$
nonnegative on $[s,H]$ and positive at some $t\in[s,H)$.
In our films $a=P'$ is positive between the push and release.

Use the rows $z_m$ of §1.7.5 and write $p=e^{s-t}$, so $4z_m$ is the coefficient of
the blue vertical excess over $a\cos x$ at $(1,m,0)$. All start
at zero and obey
$$
 z'_m=-(1+m^2)z_m-2ip(z_{m-1}+z_{m+1})+\tfrac14pa\,d_m,
 \qquad d_m=-i\,\mathbf1_{|m|=1}.
$$
By §1.7.7, only
longitudinal frequencies $\pm1$ occur in the vertical field. Reflection
and conjugation give
$$
 z_{-m}=z_m,\qquad z_m=(-1)^m\overline{z_m}.
$$

We seek $\operatorname{Re}z_0(H)<0$.
Write
$R_j=\operatorname{Re} z_j$ at even $j$ and
$I_j=\operatorname{Im} z_j$ at odd $j$. Put
$$
 F=-R_0/(4p^2),\quad M=\max_{[s,H]}|F|,\quad
 Y=\sup_{j\ge2,\ s\le t\le H}|z_j(t)|.
$$
The minus sign reverses our target. We now want **$F(H)>0$**.
When $a(H)=0$ this will give a nonzero vertical field in blue
at release while gold has none.

The first two equations give
$$
 R'_0=-R_0+4p I_1,\quad I'_1=-2I_1-2p(R_0+R_2)-pa/4,
$$
so
$$
 F'=F-I_1/p,\qquad F''=(1-8p^2)F+2R_2+a/4 .
$$

The input enters the curvature with its own sign. The difficulty is
the term $2R_2$, which can have either sign.

#### 1.9.5. Removing the unknown slope

In §1.9.4 we wrote $F=-R_0/(4p^2)$, $M=\max|F|$ and
$Y=\sup_{j\ge2,t}|z_j(t)|$. The supremum is finite by §1.7.5.
We need to control $R_2$ without knowing the slope of $F$.
The equation for $R_2$ also contains $I_1$. Subtract half the
central equation. We get
$$
 (R_2-R_0/2)'=-5(R_2-R_0/2)-2R_0+2pI_3.
$$
The unknown $I_1$ has canceled exactly. The heat integral bounds
$|R_2-R_0/2|$ by $(8M+2Y)/5$, since $|R_0|\le4M$. Thus $|R_2|\le(18M+2Y)/5$.
For $j\ge3$ the row has heat rate at least ten and source
bounded by $4Y$, hence magnitude at most $2Y/5$. Taking the supremum
gives
$$
 Y\le\max\{(18M+2Y)/5,2Y/5\},\qquad Y\le6M.
$$
Since $0<p\le1$ gives $|1-8p^2|\le7$, the equation of §1.9.4
with $a\ge0$ yields $F''\ge-7M-12M=-19M$.

Nothing used the last date. On every prefix $[s,b]$ the very same
argument bounds the curvature there by $-19\max_{[s,b]}|F|$ from
below. This dependence on the prefix will matter.

#### 1.9.6. How far away a negative peak must be

Isolate the consequence of the prefix estimate. In §1.9.5 we have
for every $b\in[s,H]$, with $M_b=\max_{[s,b]}|F|$,
$$
 F(s)=F'(s)=0,\qquad F''\ge-19M_b\quad\text{on }[s,b).
$$
More generally replace $19$ by $K\ge0$ and put $L=H-s$. Assume
$KL^2<8$. We first locate a possible negative peak.

Take any prefix ending with $F(b)\le0$ and $M_b>0$. The function
$F(t)+KM_bt^2/2$ is convex there. Its chord gives
$$
 F(t)\le KM_b(t-s)(b-t)/2\le KM_b L^2/8<M_b.
$$
Thus the absolute maximum is attained at a **negative** peak,
$F(x)=-M_b$ for some $x\in[s,b]$. Take any $u\in[s,x]$ with
$F(u),F'(u)\ge0$. The supporting tangent at $u$ gives
$$
 -M_b=F(x)\ge F(u)+F'(u)(x-u)-KM_b(x-u)^2/2
 \ge -KM_b(x-u)^2/2.
$$
Cancel the positive $M_b$ to obtain the distance bound
$$
 K(x-u)^2\ge2.
$$
In particular $x-u>L/2$, since $K(L/2)^2<2$. As we vary the
endpoint $b$ of the prefix, we take a new maximum $M_b$ each time.
The length $L=H-s$ of the **whole** interval stays fixed.

These arguments use only continuous values and slopes with right
derivatives in the interior and at the left endpoint. Indeed a
continuous function with nonnegative right derivative is nondecreasing.
Add a strictly positive slope, take the maximum on any subinterval
and let the added slope tend to zero.

#### 1.9.7. A clamped start forces a positive finish or silence

Continue under the assumptions of §1.9.6, including the curvature
bound on **every** prefix. We claim
$$
 F(H)\le0\quad\Longrightarrow\quad F=0\ \text{on }[s,H].
$$
Suppose $F(H)\le0$. As before $L=H-s>0$.

Put $c=s+L/2$. If $F(c)<0$, apply the preceding peak estimate to
the prefix ending at $c$. Taking $u=s$ puts the negative peak
strictly after $c$, an impossibility. Thus $F(c)\ge0$. Let $b$ be the
first date at or after $c$ with $F(b)\le0$, which exists by the assumed endpoint sign. If $M_b>0$, its negative peak must occur after $c$.
Continuity would give a zero between $c$ and that peak, earlier
than $b$. Hence $M_b=0$. Thus $F$ vanishes through $c$ and $F'(c)=0$. Now apply
the same argument to the whole interval. A negative peak must come after $c$, and taking
$u=c$ places it more than half an interval beyond $c$. This is
impossible.

We have proved that the only way to finish nonpositive is to vanish
on the whole interval. The estimate on the shorter prefix is essential
to the argument at $c$.

#### 1.9.8. One coefficient orders the two fresh readings

Return to a kick of four. Take $a\ge0$ on $[s,H]$, positive
at some $t\in[s,H)$, and $19(H-s)^2<8$. The normalized central
coefficient $F$ of §1.9.4 starts with zero value and slope because
the excess rows start at zero. Its curvature satisfies the hypothesis
of §1.9.6 by §1.9.5.

Apply §1.9.7. If $F\equiv0$, then $M=0$. By §1.9.5,
$|R_2|\le Y\le6M=0$. The equation for $F''$ would force
$a=0$. Hence $F(H)>0$. At wavevector
$(1,0,0)$ the real vertical coefficient in the edited blue field is
$$
 \frac{a(H)}2+4\operatorname{Re}z_0(H)
 =\frac{a(H)}2-16p(H)^2F(H)<\frac{a(H)}2.
$$
The right side is the coefficient of the original blue wave
$a(H)e_z\cos x$. Gold's wave $a(H)e_z\cos y$ has zero coefficient
at this key.

To compare with the horizontal shear we need a nonzero vertical
field. While $a(H)>0$, a drop from $a(H)/2$ alone leaves open
whether the coefficient has fallen exactly to zero.

Now take $a(H)=0$. Gold is the bare shear and blue's coefficient
is strictly negative. Thus blue differs from gold by a nonzero
vertical field. By the strict comparison in §1.7.3, for
the two films with $s=1/2$ and $H=1$ we have
$$
 0<G(v^X(1))<G(v^Y(1))=\exp(-8/e).
$$
These readings concern the unforced futures starting at the end
of the drives.
The attainment and positivity in blue follow from
§1.7.4. It is the orthogonality argument of §1.7.3 that supplies the strict
upper inequality.

#### 1.9.9. Can the thread miss the field?

Knowing that the **field** has changed leaves a further question.
The diagonal only tests one horizontal point at each transverse
coordinate $y$. We use a reflected label with the same complex
amplitude to recover the missing component.

At $H$ write the blue vertical velocity as
$$
 V(x,y,H)=2\operatorname{Re}\big(e^{ix}L(y)\big),\qquad
 L(y)=\sum_{m\in\mathbb Z} 4z_m(H)e^{imy}.
$$
Here $a(H)=0$, so the excess supplies the entire vertical field.
The series converges absolutely and uniformly by the $W_0$ bound. The two row
symmetries give $L(-r)=L(r)$
and $L(\pi-r)=\overline{L(r)}$.

If every particle on the thread had zero vertical speed, periodicity
would give this for all real labels. Consider $r$ and $-r$. They
sample the same $L(r)$ with phases differing by $2r$. Whenever
$\sin(2r)\ne0$, the two vanishing real parts force $L(r)=0$.
By continuity $L$ vanishes everywhere. Integrating against each
exponential gives zero for every row, contrary to §1.9.8.
The argument works for any displacement $x_r=r+d\cos r$, since
the phases at $r$ and $-r$ still differ by $2r$. In particular it
works for $d=4(1-e^{s-H})$. Moreover $x_{\pi-r}(H)=\pi-x_r(H)$,
so the two labels $r,\pi-r$
have opposite vertical speeds. This reflection preserves the
interval $[-\pi/2,3\pi/2]$. Thus for every profile in the test with
$a(H)=0$, the thread itself must rise somewhere and fall somewhere.

#### 1.9.10. Three tests for return to the shear

Consider any attained transverse replay of §1.7.4, allowing a signed profile and any
kick amplitude, including zero. If the push is at $s$, the diagonal
has displacement parameter $d=\varepsilon(1-e^{s-H})$. At $H$ each of the following is equivalent to
equality of the whole velocity field with the horizontal shear
$h(H)$.

1. Every vertical Fourier coefficient at $(1,m,0)$ vanishes.
2. Every label on the transported diagonal has zero vertical speed.
3. The fresh reading equals $G(h(H))$.

Indeed use the longitudinal support and the two symmetries of the
total vertical field in §1.7.7. No division by $\varepsilon$ is
needed. At $\varepsilon=0$ the transport term vanishes. Reality supplies longitudinal frequency $-1$,
so the first test removes the entire vertical field. The calculation
in §1.9.9 with $r,-r$ gives the first test from the second, whatever heights
the particles have reached. Any surviving vertical field strictly
lowers the reading by §1.7.3. Conversely the shear passes all
three tests.

This is a test of speeds. A record of the heights at release
involves the integral of the speeds at earlier dates. It can still
depend on the whole trip, as in §1.9.3.

#### 1.9.11. Recover one half of the moving thread from the other

We used reflection to locate two opposite speeds at release.
Can we carry the reflection through the whole motion?

For a push of four at $s$, the horizontal coordinate in §1.9.2 is
$$
 x_r(t)=r+4(1-e^{s-t})\cos r.
$$
Replacing $r$ by $\pi-r$ negates the last term and sends the first
to its reflection. The two phases are therefore supplementary.
The total vertical field has the form
$2\operatorname{Re}(e^{ix}L_t(y))$ with
$L_t(\pi-r)=\overline{L_t(r)}$ by §1.7.7.

This assertion includes the background $a(t)\cos x$. Consequently
$$
  e^{ix_{\pi-r}(t)} L_t(\pi-r)
   =-\overline{e^{ix_r(t)}L_t(r)} .
$$
Taking the real parts shows that the vertical speeds are opposite
at every such time. The heights were opposite at the push, so integration gives
$Z_{\pi-r}(t)=-Z_r(t)$. For example, the heights on
$[-\pi/2,\pi/2]$ determine those on $[\pi/2,3\pi/2]$.
In §1.10 we ask what happens if we keep only the speeds.

#### 1.9.12. Locating the two lights in phase

Return to the two lights of §1.9.1 in the blue replay.
Label $0$ was in the trough and label $\pi$ on the crest.
We will show that at release the first rises and the second
falls, each with vertical speed greater than one.
$$
 Z'_0(1)>1,\qquad Z'_\pi(1)<-1 .
$$
The reflection in §1.9.11 reduces both inequalities to the one at zero.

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

In particular the phase is close enough to $\pi/2$ to give
different error allowances for even and odd rows.

#### 1.9.13. The error seen from the trough

At release the original wave is zero. The formula in §1.9.9 gives
$$
 Z'_0(1)=2\operatorname{Re}\left(e^{i\theta}\sum_m4z_m(1)\right),
 \qquad\theta=4(1-e^{-1/2}).
$$
At $r=0$ all transverse phases are one. Even rows are real, so
their contribution to the vertical speed is suppressed by the small
cosine. Odd rows are imaginary. Recall from §1.9.4 that
$d_m=-i$ at $m=\pm1$ and zero elsewhere. Remove the common
heat decay and separate the direct response. Set
$$
 \begin{aligned}
 D(t)&=\int_s^t e^{b-t}a(b)\,db,\qquad
 E_m=4z_m/p-Dd_m,\\
 X_m&=|E_m|+D|d_m|,\qquad
 \omega_m=\begin{cases}1&m\text{ odd},\\0.004&m\text{ even}.\end{cases}
 \end{aligned}
$$
The two direct terms have the same phase, $d_1=d_{-1}=-i$.
Each contributes $D(1)\sin\theta$ since
$\operatorname{Re}(-ie^{i\theta})=\sin\theta$. Thus
$$
 \frac{Z'_0(1)}{2p(1)}
 \ge 2D(1)\sin\theta-\sum_m\omega_m|E_m(1)|.
 \tag{6}
$$
Indeed $4z_m(1)=p(1)(E_m(1)+D(1)d_m)$. Taking the real part
after multiplication by $e^{i\theta}$ costs at most the indicated
weight on each error. We need a bound on this sum over the entire
chain.

#### 1.9.14. Moving the observation weights back through the rows

The central coefficient gave us a sign. To bound the speed
of the light from the trough we need the size of the error in (6).
Return to the rows of §1.9.4,
$$
 z'_m=-(1+m^2)z_m-2ip(z_{m-1}+z_{m+1})+\tfrac14pa\,d_m .
$$
In $E_m=4z_m/p-Dd_m$ dividing by $p$ removes one unit of
damping since $p'=-p$. The direct input cancels since
$D'=-D+a$ and $m^2d_m=d_m$. This leaves damping $m^2$ and input
$-2ip\sum_{j=m\pm1}(E_j+Dd_j)$. With $D\ge0$, the quantities
$X_m=|E_m|+D|d_m|$ start at zero and satisfy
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
The last inequality follows by convexity from the endpoints.
Since $4e^{x-1/2}=4p(t)$, each neighbour costs $2p(t)\le q(x)/2$.
Write $W_m$ for the weight of row $m$.
Both neighbours have the other weight. Damping is at least
one on odd rows and at least zero on even rows, so
$W'_m+m^2W_m\ge qW_{m+1}$. Define
$$
 b_m=\int_s^1 q(1-t)W_{m+1}(1-t)X_m(t)\,dt,\qquad
 C=\int_s^1 U(1-t)a(t)\,dt.
$$
Multiply the differential inequality by $W_m(1-t)$ and differentiate
the product. Its own row contributes at most $-qW_{m+1}X_m$.
Each neighbour contributes at most half the corresponding quantity
with positive sign for that neighbour. Integration gives
$$
 0\le\omega_m X_m(1)\le
 (b_{m-1}+b_{m+1})/2-b_m+C|d_m|.
$$

#### 1.9.15. Summing without a boundary term

To sum the single-row inequality of §1.9.14 over the whole field,
we must account for the terms across the ends of a finite sum.

The $b_m$ are bounded since the $X_m$ are uniformly bounded and
the integrals use just two continuous weights on a compact interval.
For $m\ge2$ their successive differences are nondecreasing, so
$b_{m+1}\le b_m$ for $m\ge1$. A positive difference would persist
and violate boundedness. The same holds on the other tail read
outwards. Summing from $-N$ to $N$ for any $N\ge1$ therefore leaves
a nonpositive boundary contribution
$$
 \tfrac12(b_{N+1}-b_N)+\tfrac12(b_{-N-1}-b_{-N}).
$$
The source adds $2C$ since $|d_m|$ is one just at $\pm1$.
Passing to the limit in the nonnegative partial sums gives
$$
 \sum_m\omega_m|E_m(1)|+2D(1)\le2C .
$$

Here we removed $D(1)$ once for each directly excited row, both
having weight one. We needed no summability assumption on $b_m$.

#### 1.9.16. Two polynomial weights

For (7) in §1.9.14 we need nonnegative functions with $U(0)=1$,
$B(0)=0.004$ and
$$
 U'+U-qB\ge0,\qquad B'-qU\ge0,\qquad q=2.44+3.12x
$$
throughout $0\le x\le1/2$. The following two quartics suffice.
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

Every basis function has a known sign over the full interval.
Thus §1.9.15 applies to these weights all the way back to the push.

#### 1.9.17. Evaluating the weighted impulse

How much of the direct response must survive for label zero
to rise faster than one? The error in (6) costs at most
$2C-2D(1)$ by §1.9.15. With $D(1)\ge0$ and
$\sin\theta\ge0.999$ by §1.9.12,
$$
 \frac{Z'_0(1)}{2p(1)}
 \ge 2D(1)\sin\theta+2D(1)-2C
 \ge 2\big(1.999D(1)-C\big).
$$
Thus $Z'_0(1)\ge4e^{-1/2}\big(1.999D(1)-C\big)$.
It suffices to get $0.42$ inside the bracket since
$4\cdot0.6065\cdot0.42>1$.
We have just one integral to evaluate,
$$
 1.999D(1)-C=\int_s^1\big(1.999 e^{t-1}-U(1-t)\big)a(t)\,dt,
$$
where $s=1/2$ and $U$ is the quartic of §1.9.16.
Use the tangent bound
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
displayed value. By §1.9.12, $0.1\le\pi^{-2}\le0.103$.
Use $0.1$ in the positive term and $0.103^2$ in the
negative quartic term.

#### 1.9.18. The signs persist through switch-off

For the light that was in the trough, §1.9.17 gives
$Z'_0(1)\ge4\cdot0.6065\cdot0.42>1$. Reflection gives the
opposite speed at $\pi$. Gold has zero vertical
speed and horizontal speed $4e^{-1/2}$ at both lights at switch-off.
Look along the push and the whole gold thread appears to have
stopped. Look down from above and the two films still agree
by §1.9.2.

The velocity is continuous along both paths through release by
§1.9.2. There is therefore an open interval about $1$ on which
$$
 Z'_0(t)>1,\qquad Z'_\pi(t)=-Z'_0(t)<-1.
$$
This conclusion gives no specified duration for that interval.

#### 1.9.19. One velocity and two permanent heights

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

Did §1.9.8 rule this out? For a short replay with a nontrivial
$a\ge0$ ending at zero, blue still had a nonzero vertical field
at release. Here we allow a long replay and a change of sign.

We will make two pulses. Each alone erases the vertical velocity
in blue. Each leaves a small wave in the original and therefore
in gold, where the push preserves the vertical amplitude by
§1.9.2. Can we cancel that wave without also cancelling
the gap between the two heights?

Write $p=e^{-t}$ and $D=d/dt$.
Construct the **total** blue vertical coefficients at $(1,\pm j,0)$ in the form
$$
 (-i)^j pY_j,\qquad
 Y_j=\frac{(2p)^j j}{(j!)^2}U_j\quad(j\ge1).
$$
Use $pY_0$ at zero. The total field has its source at zero, so
the equations of §1.7.7 become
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

A pulse solving (8) still has to satisfy rows one and zero. These
will determine the original profile.

#### 1.9.20. Weights for the infinite descent

**Descent lemma.** For each delay $d\ge0$ there are smooth solutions
of (8) vanishing with every derivative off $(d,d+1)$. For every $n$
there is a common bound $M_n$ on $|D^nU_j|$, independent of $j,d$.
Moreover for $r\ge0$ there is a $c_r>0$, also independent of $j,d$,
such that
$$
 c_r e^{-rd}\le \int_d^{d+1} e^{-rt}U_j(t)\,dt\le M_0 e^{-rd}.
 \tag{9}
$$
Why keep $r$ free? The early pulse needed to cancel the leftover
wave will have a multiplier of order $e^{-2d}$, from $r=2$.
The late pulse can still contribute heights of order $e^{-d}$,
from $r=1$.

**The two comparisons.** The point of a row weight is to let one
decrease in row index pay for one more time derivative.
Set $S_0=1$, $S_{n+1}=k^2 S_n/256$ with $k=n+512$.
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
weights is $((x+k)^2/(x(x+2k)))^2$. To see the bound, multiply out
$$
 4(x+k)^4-(4x^2+k^2)(x+2k)^2
 =7x^2 k^2+12xk^3\ge0.
$$

#### 1.9.21. Paying for a time derivative

We want to add the differences $L_j V$ of (8) from a given
row to infinity. The two comparisons in §1.9.20 let the estimate
telescope. Fix $d\ge0$ and write $k=n+512$.

Suppose the rows $V_j$ are smooth, vanish off $(d,d+1)$ and
satisfy $|D^n V_{m+1}|\le B W_{m,n}$ for every $m,n\ge0$. Then $|D^n(p^2 V_{m+1})|\le 2B W_{m,n}$.
Indeed $p^2=e^{-2t}$ and $t\ge0$ on the support. The term
with $l$ derivatives on $p^2$ costs at most
$$
 \binom{n}{l}2^l B W_{m,n-l}
 \le \frac{2^{-l}}{l!} B W_{m,n}
$$
by §1.9.20. Summing gives the factor two. In the notation of (8),
$\alpha_{m+2}\le 1/(m+1)^2$ and $\kappa_{m+2}\le4/(m+1)^2$. Consequently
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

Moreover the new functions and all their derivatives still vanish
off $(d,d+1)$. We can repeat this operation without enlarging
the time interval.

#### 1.9.22. Starting with one smooth pulse

For the operator of §1.9.21 we need an initial family with
$B=1$. We will take the same nonnegative function at each
row and use its translations for every delay $d$.

For the initial family put $V_j(t)=\beta(t-d)$ in **every** row.
On $0<x<1$ use
$$
 \beta(x)=\exp\big(-4096(1/x+1/(1-x))\big)
$$
and extend by zero. This is smooth at each endpoint. Each
derivative on the interior is a rational function with poles
only at the endpoints times $\beta$, which kills every pole. For $\delta=\min(x,1-x)$ the analytic
formula has modulus at most $e^{-512/\delta}$ on the circle of
radius $\delta/2$ about $x$. Indeed for $|z-b|\le b/2$ with $b>0$,
$\operatorname{Re}(1/z)\ge 1/(8b)$. Indeed $\operatorname{Re} z\ge b/2$ and $|z|\le 2b$.
Apply this to the variable and its reflection about $1/2$,
using the nearer endpoint for the exponential gain. Cauchy's estimate gives
$$
 |D^n\beta|\le n!(2/\delta)^n e^{-512/\delta}
 \le (n!)^2/256^n\le S_n.
$$

Here $(512/\delta)^n/n!\le e^{512/\delta}$ gives the middle
inequality. The last one follows by multiplying the factors
of $S_n$ in §1.9.20. Since $S_n\le W_{m,n}$, the same bound
works in every row. The pulse is positive throughout $(d,d+1)$.

#### 1.9.23. Solving all the row equations at once

Start with $V$ from §1.9.22. For fixed $n$ the $i$th iterate
of the operator in §1.9.21 satisfies
$$
 \left|D^n (T^iV)_{m+1}\right|\le 2^{-i}W_{m,n}
 \le 2^{-i} W_{0,n}.
$$
This bound is uniform in time and row. The geometric sum
converges, so we can differentiate the series term by term
at every order. Every summand vanishes with all its derivatives
off the open interval, including at its two endpoints.

Now take $U=\sum_{i\ge0}T^iV$. The bounds hold with $M_n=2W_{0,n}$.
Subtract consecutive rows. The initial terms cancel, and the
difference in each subsequent term is the first summand of its
tail. Explicitly, for $j\ge2$,
$$
 (T^{i+1}V)_{j-1}-(T^{i+1}V)_j=L_j(T^i V).
$$
Summing gives $U_{j-1}-U_j=L_j U$, which is (8).

We have solved the infinite recurrence. It remains possible at
this point in the proof that the corrections have canceled the
initial pulse. We test this by integration.

#### 1.9.24. The moments survive every correction

Let $\ell_r(w)=\int_d^{d+1}e^{-rt}w(t)\,dt$ for $r\ge0$.
We will verify (9) for the rows just constructed. The values of a
row can change sign, so we test the whole family of moments.

Integrate against $e^{-rt}$. Integration by parts replaces
$D$ by $r$, and multiplication by $p^2$ replaces $r$ by $r+2$.
In particular the equations defining the correction give
$$
 \ell_r(L_j V)=\alpha_j r\ell_r(V_j)+\kappa_j\ell_{r+2}(V_{j+1}).
$$
Thus nonnegative integrals for all rows and all $r\ge0$
pass to the next iterate. The family in §1.9.22 has this property.
Uniform convergence justifies each summation. The initial term
alone gives (9) with $c_r=\int_0^1 e^{-rx}\beta(x)\,dx>0$.
The upper bound follows from $M_0$.

This proves the descent lemma of §1.9.20. In particular
every $U_j$ is nonzero as a function. We can now test the
**same pulse** with both $e^{-2t}$ and $e^{-t}$. The first
will tell us how much of the early pulse we need, the second
how much height the late one can leave.

#### 1.9.25. The original wave left by a single pulse

In §1.9.19 we set out to make the blue velocity return to
the bare shear. The higher rows are now available. For the fixed
delay $d$ use $U_j$ from §1.9.23 and
$Y_j=(2p)^j j U_j/(j!)^2$ for $j\ge1$, with $p=e^{-t}$.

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
follow by differentiation. Indeed $4pY_1=8p^2U_1=I'$, so
$$
 Y_0'=-4pY_1+g_d/(2p),\qquad
 a_d'+a_d=2p(Y_0'+I')=g_d.
$$
Both $a_d$ and $g_d$ start at zero.
After $d+1$ the drive and all the blue vertical rows vanish.
The original and the gold replay still have vertical amplitude
$2p(t)J_d$, where
$$
 J_d=8\int_d^{d+1}p^2 U_1,\qquad 0<J_d\le 8M_0 e^{-2d}
$$
by (9) with $r=2$. Compare pulses of delays $0$ and $d$ at
the **same** $t\ge d+1$. The factor $2p(t)$ cancels in the
ratio. To erase the wave left by the late pulse we need to
subtract $J_d/J_0$ times the early pulse.

#### 1.9.26. Identifying the constructed rows with the fluid

We have solved equations for the total vertical rows
$(-i)^j pY_j$ with drive $g_d$. At negative transverse
indices use the same values as at the opposite positive indices.
Reflection then supplies their equations, and both neighbors
enter at zero.

The constructed rows agree with the fluid. Indeed §1.7.4 supplies the
strong replay to every finite time. Uniqueness on overlaps gives a
single path. Its initial vertical rows are all zero. The constructed
ones are uniformly bounded in row and time by §1.9.23 and
the formula for $Y_0$ in §1.9.25. In fact
$$
 \frac{2^j j}{(j!)^2}\le4(1/2)^{j-1},\qquad j\ge1,
$$
since the first two coefficients are both two, and the
ratio $2/(j(j+1))$ is at most $1/2$ for $j\ge2$.
Subtract the two systems. The source cancels and bounded row
uniqueness in §1.7.6 gives equality. The test of §1.9.10
now applies. From $d+1$ onward the transverse replay has
exactly the horizontal velocity $4p\cos y\,e_x$. The same argument works for any linear combination of
these inputs and their rows, keeping **one** copy of the horizontal
wind. The vertical equation is linear once that wind is fixed.
The common push is applied just once.

#### 1.9.27. What gold retains

Consider label zero in the parallel replay. It moves along $y=0$,
where the vertical velocity is $a_d$ even after the push. To
find a contribution which survives closing the original wave,
we estimate the time integral of the drive.

Write $R_j=pY_j$ and put
$C_d=\int_d^{d+1}R_0$. The formulas in §1.9.25 give
$R_0=pU_1'+2p^3U_2$. Since $p'=-p$ and the endpoints of
$U_1$ vanish, integration by parts gives
$$
 C_d=\int_d^{d+1}(p U_1+2p^3 U_2)\ge c_1 e^{-d}.
$$
For the impulse $A_d=\int_d^{d+1}g_d$ we obtain, again by parts using $Y_0=0$ at the two endpoints,
$$
 A_d=2C_d+16\int_d^{d+1}p^3 U_1\ge 2c_1 e^{-d}.
$$
The gold height at label zero is $\int_0^t a_d$. At $t\ge d+1$
this equals $A_d-a_d(t)$ by the drive equation. Thus when we close
the original wave the combined impulse will be precisely the gold
height.

Here (9) with $r=1$ gives the lower bound on the first term
of $C_d$. With $r=3$ it makes both corrections involving $p^3$
positive. Thus $A_d$ retains a term of size $e^{-d}$ while
$J_d$ is at most $8M_0e^{-2d}$.

#### 1.9.28. What blue retains

Label zero in the transverse replay moves along $y=0$ with
$x=X(t)=4(1-p(t))$. Its vertical speed is
$$
 V_d(t)=2\operatorname{Re}\left[
 e^{iX(t)}\left(R_0(t)+2\sum_{j\ge1}(-i)^j R_j(t)\right)\right].
$$
The factor of two inside the brackets accounts for the two
transverse frequencies. The one outside includes the conjugate
longitudinal band. This is a material observation since the vertical velocity is independent of
height. The horizontal path stays fixed as the drive varies, so
this speed too is linear in the input.

Using the coefficient bound in §1.9.26 and $R_j=pY_j$, for
$t\ge0$ write $K=M_1+2M_0$. The formulas give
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
where we used $\cos 4<0$ and $C_d\ge c_1e^{-d}$ from §1.9.27. The particle has already crossed into a
band with the opposite sign by the time a late pulse arrives. The leading term is negative for late pulses and
its magnitude exceeds the error for every sufficiently large delay.

#### 1.9.29. Closing both velocities with the same two pulses

For one pulse the original still has vertical amplitude $2pJ_d$
after release. Let the early pulse have delay zero and the late
pulse have delay $d$. The two positive numbers $J_0$ and $J_d$
are determined by the delay and the fixed wind.

Take $d=H-1>1$. Subtract $J_d/J_0$ times the early pulse
as in §1.9.25 and multiply through by $J_0$. For every
quantity linear in the input this gives
$$
 [Q]_d=J_0 Q_d-J_d Q_0.
$$
In particular $[J]_d=0$. Use $a=[a]_d$ and $g=[g]_d$.
For $t\ge H$ the amplitude in §1.9.25 therefore becomes
$$
 [a]_d(t)=2p(t)(J_0J_d-J_dJ_0)=0.
$$
The early drive $g_0$ vanishes off $(0,1)$ and the late drive
$g_d$ off $(d,d+1)$. Their combination vanishes from $H$ onward. In blue every vertical row after $H$ was
zero already in each summand by §1.9.26. In gold the vertical
velocity is just $[a]_d(t)\cos y$. Both fluids reach every clock
and at $t\ge H$ have exactly the stated shear, with common fresh
reading $\exp(-8e^{-2t})$.

The horizontal coordinates of the two particles starting at the
origin still coincide at $(4(1-e^{-t}),0)$. Their vertical speeds
are now zero. What heights did they reach?

#### 1.9.30. Fix the dates before prescribing the distance

With $[Q]_d=J_0 Q_d-J_d Q_0$ as in §1.9.29, we must keep a
record of the excursion in two heights while canceling the residual
$[J]_d$. The distinct decay rates in §1.9.25, §1.9.27 and §1.9.28
let us do so.

For all sufficiently large $d$ we have
$$
 [B]_d<0<[A]_d .
$$
Indeed the late contributions, multiplied by the fixed $J_0>0$,
have the indicated signs with magnitudes bounded below by a
positive constant times $e^{-d}$ for large $d$. The early
contributions cost at most $8M_0e^{-2d}$ times their fixed
magnitudes. By §1.9.27 the permanent gold height is $[A]_d$, since
the original wave has closed. By §1.9.28 the blue height is $[B]_d$.

At time one the combined profile equals $-2p(1)J_dJ_0<0$.
Its integral up to release is the positive gold height $[A]_d$.
Thus the profile changes sign. It violates the nonnegativity
hypothesis in §1.9.8 as well as the shortness condition.

Finally multiply the vertical input in both orientations by
$L/([A]_d-[B]_d)$. This gives the prescribed separation with the
same push and the same dates. The unedited diagonal still follows
$(r,r,\cos r\int_0^t a)$ in either original, with $a$ now including
this multiplier.

All three tests of §1.9.10 report the bare shear at release.
Every vertical Fourier coefficient vanishes, every label on the
transported diagonal has zero vertical speed and the fresh reading
is $\exp(-8e^{-2H})$. Even a film of the velocity from release onward
cannot give the distance between the two particles. The choice
of profile used the prescribed kick. Changing that kick changes
the equations we solved in (8).

### 1.10. Half a movie and one height

#### 1.10.1. Which labels suffice by reflection?

In §1.9.11 we kept half the labels. Which half? And if we keep
only their vertical **speeds**, how many heights must we remember
to recover the motion?

Use one lifted period $I=[-\pi/2,3\pi/2]$ and write $Rr=\pi-r$.
For this step take any continuous record $f$ of the real label,
with $f(Rr)=-f(r)$ and matching values at the ends of $I$.
The observations on $S\subseteq I$ determine $f$ throughout $I$
for every such record exactly when
$$
 I\subseteq\overline{S\cup R(S)}.
$$
Indeed two records agreeing on $S$ agree on its reflection, and
by continuity on the closure of the union.

Conversely, suppose this closure misses a point of $I$. It then
misses an open interval in the interior. Choose $p$ there with
$p\ne Rp$. Take $\eta>0$ small enough that the tent
$$
 g(r)=\max(0,\eta-|r-p|)
$$
vanishes on the closure, at $Rp$ and at both endpoints. Then
$g(r)-g(Rr)$ obeys the symmetry, agrees with zero on $S$ and
equals $\eta$ at $p$.

In particular $B=[-\pi/2,\pi/2]$ works even with its endpoints
removed. Its reflection covers the other half up to the endpoints.
The equally long window $[0,\pi]$ reflects into itself and leaves
a gap. The tent tests what reflection and continuity alone can
recover. We have made no claim that such a tent occurs in a fluid.

#### 1.10.2. What opposite speeds leave free

Take the blue replay with the push of four at $s=1/2$. Allow any
signed $C^1$ profile in §1.7.4. Work through $T>s$, and call the
vertical speed at the moving label $U_r(t)$. As in §1.9.11,
$U_{Rr}(t)=-U_r(t)$ throughout $[s,T]$.

First let us place tracers at arbitrary lifted heights $z_r$ at
the push. Their horizontal position is still $(x_r(t),r)$
from §1.9.11. The vertical velocity is independent of height.
Consequently the path with height
$$
 Z_r(t)=z_r+D_r(t),\qquad D_r(t)=\int_s^t U_r(u)\,du
$$
follows the fluid for every choice of $z_r$. Adding the two
integrals gives
$$
 Z_r(t)+Z_{Rr}(t)=z_r+z_{Rr}.
$$
Thus a movie of heights on $B$ can be completed by supplying the
initial sum for each pair. In particular, opposite initial heights
make the sum zero.

Now keep only speeds, even on the entire thread. Suppose we know
the initial heights were opposite. Would one height measurement at
label zero suffice?

**No.** Start all tracers at height zero, or start them at the
heights $g(r)-g(Rr)$ of §1.10.1 with the tent supported outside
$[0,\pi]$. This interval reflects into itself, so both terms
vanish there. In the same fluid every speed agrees, and even the
heights on $[0,\pi]$ agree at every clock. At the tip of the
tent the height difference stays $\eta$.

This freedom concerned the placement of tracers at the push.
Our experiment places them **before** the push.

#### 1.10.3. The single unknown in a blue movie

Start at $(r,r,0)$ at time zero. Write the original velocity as
$b(t)e_z\cos x$, sustained by $(b'+b)e_z\cos x$. The signed
$C^1$ profile $b$ is unknown. Each replay reaches $T$ by §1.7.4.
Before the push the horizontal position stays fixed, so at the
push the height is $C_b\cos r$, where
$$
 C_b=\int_0^s b(u)\,du.
$$
The trajectory in §1.10.2 therefore joins the original one with
$$
 Z_r(t)=C_b\cos r+D_r(t),\qquad s\le t\le T.
$$
In the particular film of §1.9.1 we already know $C_b=-8/5$.

At each clock the speed is continuous in the label by absolute
summability of the Fourier series and continuity of the horizontal
position. For the replay velocity $v$, summing absolute values
and applying §1.1.4 gives $|U_r(t)|\le 8\|v(t)\|_3$ uniformly
in the label. The right side is continuous in time. Dominated
convergence on $[s,T]$ gives continuity of $D_r(t)$ in $r$.
Since $\cos(Rr)=-\cos r$, the pair sum in §1.10.2 is zero.
Thus the heights share the reflection law of the speeds.

Let $S$ satisfy the condition of §1.10.1. A frame of heights on
$S$ now determines the whole frame. A movie of speeds on $S$
determines all the speeds, hence all the $D_r(t)$. Two replays
with the same observed speeds can therefore differ in height
only by
$$
 Z_r^{(2)}(t)-Z_r^{(1)}(t)=(C_{b_2}-C_{b_1})\cos r.
$$
The same number serves every label and every time. Can the
equations themselves tell us that number?

#### 1.10.4. Change the past and keep the replay

Fix any one of the profiles in §1.10.3 and its replay. Prescribe
any real number $L$. We will add $L\cos r$ to the lifted heights
throughout the movie, while preserving the **entire velocity**
from the push onward.

In §1.9.1 the height $P$ at label zero returned to zero.
Now play the curve at double speed and use it as a **velocity**.
It keeps one sign, so its integral leaves a displacement. Put
$$
 p(t)=P(2t),\qquad C_p=\int_0^s p(t)\,dt,\qquad
 \widetilde b(t)=b(t)+\frac{L}{C_p}p(t).
$$
Indeed $C_p<0$ since $p\le0$ and $p(1/4)=-8/5$. The pulse and
its derivative vanish at zero and from $s$ onward. Thus
$\widetilde b$ is $C^1$, the initial velocities agree and even
the forces agree at time zero. Between zero and the push we
allow the force to change.

At $s$ the same kick acts on the same velocity. The sustaining
forces agree throughout $[s,T]$, including the join. Consequently
the original replay itself satisfies the new replay problem.
The tracers sample exactly the same speeds because the field
is independent of height.

Yet $C_{\widetilde b}=C_b+L$. The formula of §1.10.3 gives the
claimed change at every clock. Thus every value of the missing
number occurs, even with the subsequent force fixed.

#### 1.10.5. One lifted height at any clock

Keep the speed observations of §1.10.3. Add a single measurement
of $Z_q(\tau)$ at any $q\in I$ and any $\tau\in[s,T]$. Measure
height on the lift, counting complete turns.

**The entire movie of positions from the push through $T$ is
determined exactly when $\cos q\ne0$.**

Indeed we have already recovered the height increments $D$,
even if $q$ is outside the observed set. Hence we can use
$$
 C_b=\frac{Z_q(\tau)-D_q(\tau)}{\cos q},\qquad
 Z_r(t)=C_b\cos r+D_r(t).
$$
The horizontal coordinates are known from §1.9.11. If instead
$\cos q=0$, the construction of §1.10.4 with $L=1$ preserves
even the entire height trace at $q$ while changing the height at
label zero by one.

There is a price for measuring near such a label. With the speeds
exact, an additive error $\delta$ in the one height changes the
reconstructed height at $r$ by
$$
 \frac{\delta}{\cos q}\cos r.
$$
Its largest absolute value in **every** frame is
$|\delta|/|\cos q|$, attained at $r=0$. The choice of label
matters. The choice of clock does not.

#### 1.10.6. Two positions without a turn count

Now the instrument reports only a vertical position **modulo**
$2\pi$. It cannot count turns. Keep the exact speeds from
§1.10.3 and ask again for the lifted movie.

One exact position at label zero and another at $\pi/4$ suffice.
The clocks may be different. Subtract the known increments $D$
modulo $2\pi$. This leaves the two residues
$$
 C_b\pmod{2\pi},\qquad C_b\cos(\pi/4)\pmod{2\pi}.
$$
If two profiles fit, their constants differ by $L=2\pi n$ with
$L\cos(\pi/4)=2\pi m$ for integers $n,m$. Since
$\cos(\pi/4)=\sqrt{2}/2$ is irrational, $n=0$. The same argument
works with any second label whose cosine is irrational.
These exact data single out a unique $C_b$.

No single label $q$ suffices, even if we keep its **whole trace**
modulo $2\pi$. In §1.10.4 choose
$$
 L=2\pi/\cos q\quad\text{if }\cos q\ne0,\qquad
 L=1\quad\text{otherwise}.
$$
The position at $q$ agrees modulo $2\pi$ at every time. Since
$L\ne0$, the positions at zero and $\pi/4$ cannot both agree
modulo $2\pi$, by the calculation above. Thus one trace can miss
even a difference visible on the torus.

#### 1.10.7. How close can two different records be?

The two exact readings in §1.10.6 determine the movie. What
happens if we allow even a little error in the second one?

Fix the original replay, a second label $q$, a tolerance $\epsilon>0$
and a distance $K>0$. We will keep the vertical position at zero
exact modulo $2\pi$ and change the position at $q$ by less than
$\epsilon$ modulo $2\pi$. The **lifted** height at zero will
change by more than $K$. All three statements hold throughout
the movie, with every speed unchanged.

Take a positive integer $d>K/(2\pi)$ and an integer
$N>2\pi/\epsilon$. Divide $[0,1)$ into $N$ equal intervals.
Two of the $N+1$ fractional parts of
$$
 j d\cos q,\qquad 0\le j\le N,
$$
lie in the same interval. Subtracting gives $n=kd$ with
$1\le k\le N$ and an integer $m$ such that
$$
 |n\cos q-m|<1/N.
$$
Use §1.10.4 with $L=2\pi n>K$. At zero this adds exactly $n$
turns. At $q$ it adds $2\pi n\cos q$, within $\epsilon$ of $m$
turns. This proves the claim.

The construction uses the freedom to change the drive before
the push without a common bound on the earlier displacement.
Even at the pair $0,\pi/4$, exact identification in this class
gives no finite bound on the error in the recovered lift at
any positive tolerance.

#### 1.10.8. Fit the possible readings into a semicircle

Suppose we know a bound $|C_b|\le M$ with $M>0$. The speed
observations are still exact. Can we choose **one** label in
advance so that a single reading modulo $2\pi$ suffices? How far
apart could two lifted movies be if those readings are close?

Put
$$
 K=\max\{1,2M/\pi\},\qquad q=\arccos(1/K).
$$
Read at $q$ at any clock $\tau\in[s,T]$. Subtracting $D_q(\tau)$
on the circle leaves $C_b/K$ modulo $2\pi$. Its possible values
lie in $[-M/K,M/K]\subseteq[-\pi/2,\pi/2]$. This interval fits
inside a semicircle. Take the representative in $(-\pi,\pi]$
and multiply by $K$. This recovers $C_b$, which determines the
whole movie by §1.10.3.

There is an exact distance formula. Compare two admissible
movies with the same observed speeds. Between their readings
at $(q,\tau)$ we can go either way around the circle. The two
arc lengths sum to $2\pi$. Write $d$ for the smaller length.

Subtracting a common increment preserves $d$. Here we use the
semicircle a second time. The absolute difference of the chosen
representatives is at most $\pi$, so it gives the shorter arc
length, even at the two extremes. Thus
$$
 d=|C_b-C_c|/K.
$$
At any clock $t$ of the replay, the height difference is
$(C_b-C_c)\cos r$. Hence
$$
 \max_{r\in I}|Z_r^{(b)}(t)-Z_r^{(c)}(t)|=K d.
$$
Label zero attains the maximum in every frame. The factor
$K=1/|\cos q|$ is the error magnification of §1.10.5. Here
we pay it to fit the possible readings into a semicircle,
and $d$ compares two admissible movies.

#### 1.10.9. No single marker can do better

Keep the bound $|C_b|\le M$ and the exact speed observations.
We want the smallest factor $K'\ge0$ such that for every pair
consistent with those speeds, the largest lifted height
difference is at most $K'$ times the circular distance between
their readings at one chosen label and clock.

Fix any replay in §1.10.3. In §1.10.4 use the two shifts
$$
 L_+=M-C_b,\qquad L_-=-M-C_b.
$$
These give two actual profiles at the ends of the permitted range.
They start with the same velocity, receive the same push and
have identical velocity fields from then on. Their lifted
heights at label zero differ by $2M$ throughout the replay.

At **any** label $r$, the lifted readings differ by $2M\cos r$.
The circular distance $d_r$ is at most the absolute difference
of the lifts and at most the diameter $\pi$ of the circle.
Consequently a uniform bound requires
$$
 2M\le K'd_r\le K'\min\{2M,\pi\},
 \qquad K'\ge\max\{1,2M/\pi\}.
$$
The choice in §1.10.8 attains this lower bound.

Up to $M=\pi/2$ we can measure at label zero. Beyond that,
moving the marker towards $\pi/2$ compresses the possible
readings into one semicircle. The factor $2M/\pi$ is the
exact price of that compression.

### 1.11. Playing a flow back to itself

#### 1.11.1. Replace a participant by its recording

In §1.7.1 the horizontal flow transports the vertical velocity
and can continue as if nothing had happened. Can we find a flow
in which the transported change comes back to the wave that made it?

Use the two planar waves
$$
 X=e_x\cos(2y),\qquad Y=e_y\cos x .
$$
Record the unforced motion from $AX$ for a real amplitude $A$.
Give it the kick $\varepsilon Y$ at time zero. In one experiment
let the whole fluid evolve. In the other prescribe the recorded
motion of the part containing $X$, down to its last Fourier row.
We specify the two parts in §1.11.3.

Read the signed amplitude of the kick in any velocity $v$ by
$$
 a(v)=2\operatorname{Re}\widehat v_y(1,0,0).
$$
Call the live answer $a(t)$ and the answer in playback
$a_{\rm rec}(t)$. They start at
$\varepsilon$ with the same derivative $-\varepsilon$. We shall
prove that for $A\varepsilon\ne0$ the live wave keeps its sign and
$$
 |a(t)|>|a_{\rm rec}(t)|=|\varepsilon|e^{-t}
 \qquad(t>0).
$$
There is room here for both amplitudes to fall. We will also show
that for $A=20$ and $0<|\varepsilon|\le10^{-3}$,
$$
 |a(1/8)|>\tfrac{11}{10}|\varepsilon|.
$$
The shear and the kick are supplied at zero. What the fluid
has to produce for itself is the route back. We shall measure
the force on the original wave from the changed part containing
$X$, then control the other interactions without truncating
the motion.

#### 1.11.2. Every planar coast lasts forever

Let $v$ be any planar state and $u(t)=S_t v$. Work first on an
attained prefix. By §1.7.1 the motion stays planar. We claim
$$
 (\|u\|_0^2)'=-2\|u\|_1^2,\qquad
 (\|u\|_1^2)'=-2\|u\|_2^2 .
$$
Pair the equation with $u$ in the real spatial inner product.
Since $\Pi u=u$, periodic integration by parts gives
$$
 \langle u,\Delta u\rangle=-\|u\|_1^2,\qquad
 \langle u,B(u,u)\rangle=-\tfrac12\int u\cdot\nabla|u|^2=0 .
$$
The last equality uses $\nabla\cdot u=0$. These identities pass
from finite Fourier sums by convergence in $H^3$ and hence in
$C^1$. This proves the first law.

For $M_{ij}=\partial_j u_i$, Toromi's enstrophy identity (§4) gives
$$
 (\|u\|_1^2)'=-2\|u\|_2^2-2\int\sum_{i,j,l}M_{ij}M_{lj}M_{il}.
$$
Sum over $l$ first to get $(M^2)_{ij}$. In the planar case
$$
 M=\begin{pmatrix}p&q&0\\ r&-p&0\\0&0&0\end{pmatrix},
 \qquad \sum_{i,j,l}M_{ij}M_{lj}M_{il}=0 .
$$
Indeed, the trace vanishes by incompressibility. The horizontal block
squares to $(p^2+qr)I$, so the sum is $(p^2+qr)(p-p)=0$.

By §1.1.4 we may use $W_0(u)\le8\|u\|_2$. On every such prefix
$$
 \int_0^t W_0(u(s))^2\,ds
 \le 32\big(\|v\|_1^2-\|u(t)\|_1^2\big)
 \le 32\|v\|_1^2 .
$$
The bound is independent of the prefix. The continuation law
of §1.1.2 gives a global coast. This also supplies the positivity
hypothesis on planar states used in §1.7.

In particular the live motion $u=S_t(AX+\varepsilon Y)$ reaches
every finite date. Every fresh unforced start along it has
positive $G$. The comparison in §1.11.1 concerns a single
velocity component and gives no ordering of fresh readings.

#### 1.11.3. Two parts of one fluid

Translation by $\pi$ in $y$ fixes the initial data. Its multiplier
$(-1)^{k_y}$ commutes with diffusion and respects convolution
because keys add. Uniqueness preserves this symmetry. Thus every
occupied key has the form $(m,2j,0)$. Suppress the last index.

Write $u=E+O$ by keeping the rows with $j$ even in $E$ and
those with $j$ odd in $O$. The projection onto divergence-free
fields acts within each row. Sorting the absolutely convergent
convolutions by the two input parities gives
$$
 \begin{aligned}
 E'&=\Delta E+B(E,E)+B(O,O),& E(0)&=\varepsilon Y,\\
 O'&=\Delta O+B(E,O)+B(O,E),& O(0)&=AX.
 \end{aligned}
$$
These equations retain every row. For example, a change made
to $O$ by $E$ can affect $E$ again through $B(O,O)$.

Each wave by itself has zero self-interaction. The recording
from $AX$ has $E=0$ and
$$
 O=U(t)=H(t)X,\qquad H(t)=Ae^{-4t}.
$$
In **playback** prescribe this $O$ in the first equation
after the kick. Then $B(O,O)=0$ throughout. The remaining
equation is an ordinary unforced coast from $\varepsilon Y$,
so its unique solution is $\varepsilon e^{-t}Y$.

In the **live motion** both equations hold. Just at the kick
$B(O,O)$ is still zero, so again $E'(0)=-\varepsilon Y$.
We can tell the experiments apart already in $O'(0)$.
Playback replaces the second equation and makes no claim to
solve it.

#### 1.11.4. What the kick makes in the other part

Put $K=(1,0)$ and $P=(0,2)$. Only mixed terms survive in
$B(u(0),u(0))$. Their keys are $K+P,K-P$ and their negatives.
At $K\pm P$ the two orders in $B$ give, before projection,
$$
 -\frac{iA\varepsilon}{4}(\pm2,1,0).
$$
Indeed the factor $1/4$ comes from the two cosines.
Transport by the kick differentiates the shear in $y$,
giving the signed factor $2$. Transport by the shear
differentiates the kick in $x$, giving $1$.

The projection subtracts the component parallel to
$(1,\pm2,0)$. In its $y$ coordinate the vector in parentheses
becomes $1-8/5=-3/5$. Diffusion contributes zero there. Thus
$$
 \partial_t\widehat O_y(K\pm P,0)=\widehat{B(u(0),u(0))}_y(K\pm P)
 =\frac{3i}{20}A\varepsilon .
$$
In particular, for $A\varepsilon\ne0$ the row at $K+P$ is
nonzero for all sufficiently small positive times. Divide its
coefficient by $t$ and take the right limit at zero.

To get back to $K$, pair $K+P$ with $-P$ and $K-P$ with $P$.
Will the two contributions add or cancel?

#### 1.11.5. Measure the contribution that comes back

Read just the part of $a'$ supplied by the other half,
$$
 R(t)=a\big(B(O(t),O(t))\big).
$$
The recording gives zero at every time. In the live motion
$R(0)=0$. To differentiate it we use a fact valid at the
opening of any coast, with any fixed selection of rows.

Keep the selected rows of the velocity in $V$ and of its
initial rate in $D$. In a fixed output row the right derivative
of $B(V,V)$ at zero is $B(D,V(0))+B(V(0),D)$. Indeed the
strong flow has a right derivative in $\|\cdot\|_3$. The
bilinear map into this row is continuous in those norms.
For a pair of nonzero keys $p+q=k$ the cost after weighting
the inputs by their third powers is at most
$$
 |p|^{-3}|q|^{-2}\le |p|^{-4}+|q|^{-4}.
$$
The smaller length gives the bound. Summation uses §1.1.4
and deleting any pairs preserves summability. This justifies
the product rule before discarding any terms.

At $K$ the projection leaves the $y$ component alone. In the
returning pairs of §1.11.4 only transport **by** the shear
contributes to that component, since the shear itself has
zero $y$ component. Hence
$$
 R'(0)=2\operatorname{Re}\left[
 -i\frac A2\left(\frac{3iA\varepsilon}{20}
                  +\frac{3iA\varepsilon}{20}\right)\right]
       =\frac3{10}A^2\varepsilon .
$$
The derivative from $B(E,E)$ is zero because $E'(0)=-E(0)$
and $B(E(0),E(0))=0$. Adding diffusion gives
$$
 a''(0)=\varepsilon+\tfrac3{10}A^2\varepsilon,\qquad
 a_{\rm rec}''(0)=\varepsilon .
$$
For $A\varepsilon\ne0$ the signs of $R'(0)$ and $a'(0)$ give
$\varepsilon R(t)>0$ and $|a(t)|<|\varepsilon|$ for all
sufficiently small $t>0$. The return is already helping the
kick while the wave is still below its starting size.

#### 1.11.6. Can a later transfer erase the advantage?

Put $d_k=|k|^2$ and set
$$
 J(v)=\|v\|_1^2-4\|v\|_0^2
     =\sum_k(d_k-4)|\widehat v(k)|^2 .
$$
For this balance and the choice of rate compare §4.2.
The entire shell of the shear has weight zero. In the lattice
$(m,2j)$ the only nonzero keys below that shell are $\pm K$.
The number $1$ is their squared length. Use it to remove the
decay that the original wave would suffer in playback.

For any planar coast with this lattice of keys, §1.11.2 gives
$$
 \frac{d}{dt}\left(e^{2t}J(u(t))\right)
 =-2e^{2t}\sum_k(d_k-1)(d_k-4)|\widehat u(k,t)|^2\le0 .
$$
The product vanishes on both original shells. Every
higher shell gives a strict loss whenever it is occupied.
For instance the term at $K+P$ in the sum is
$4|\widehat u(K+P,t)|^2$.

If this row is occupied at $s$, the weighted quantity at
every $t>s$ is strictly below its value at $s$. Equality
would force constancy on $[s,t]$, contrary to the negative
right derivative at $s$. The row may vanish again in the
intervening time.

For our data $J(u(0))=-3\varepsilon^2/2$. Given any $t>0$,
§1.11.4 provides such an $s$ between zero and $t$ if
$A\varepsilon\ne0$. Thus
$$
 J(u(t))<-\tfrac32\varepsilon^2 e^{-2t}.
$$
We have a record of the visit to a higher shell. To read
that record in the original wave we still have to rule out
a change of phase.

#### 1.11.7. Read the loss in the original wave

The symmetry
$$
 \widehat v(k)\longmapsto
 -i^{\,2k_x+k_y}\,\overline{\widehat v(k)}
$$
fixes both initial cosines. The phase multiplies under addition
of keys. Conjugation reverses the sign of $i$ in the derivative
of a Fourier wave, accounting for the leading minus sign.
Projection is real. Thus this map commutes with the equation,
and uniqueness preserves its fixed points.

At $K$ the symmetry makes the coefficient real. Its $x$ component
vanishes by incompressibility and its $z$ component by planarity.
So $\pm K$ together contribute $-3a(t)^2/2$ to $J$. All other
contributions are nonnegative. We keep four of them for the
next step. Write $v_n=\widehat v_y(1,n)$ and put
$$
 c(v)=13\operatorname{Re}(v_4+v_{-4}).
$$
At $(1,n)$ the $x$ component is $-nv_n$. For $n=\pm4$ the row
therefore contributes $13\cdot17|v_n|^2$. Count its negative
key as well. Using $(x+y)^2\le2(x^2+y^2)$ gives
$$
 -\tfrac32 a^2+\tfrac{17}{13}c^2
 \le J(u(t))\le -\tfrac32\varepsilon^2 e^{-2t},
$$
where $a=a(u(t))$ and $c=c(u(t))$.

Hence $|a|\ge|\varepsilon|e^{-t}$. For a nonzero kick,
continuity fixes its sign for the whole coast. By §1.11.6
the comparison is strict when $A\ne0$ and $t>0$.
We also have
$$
 |c|\le\sqrt{39/34}\,|a|\le\tfrac{11}{10}|a|.
$$
These conclusions require no smallness assumption.

#### 1.11.8. Follow the two neighbouring rows

How far can the live wave rise? Keep the entire difference
$w=u-U$ from the unedited shear of §1.11.3. Write
$$
 b(v)=5\operatorname{Im}(v_2+v_{-2}),\qquad
 r_a=a(B(w,w)),\qquad r_b=b(B(w,w)).
$$
As with $a,c$, write $b$ for $b(u(t))$. In this notation
the exact equations at the three keys $K,K\pm P$ give
$$
 \begin{aligned}
 a'&=-a+\tfrac H5 b+r_a,& a(0)&=\varepsilon,\\
 b'&=-5b+\tfrac H2(3a-c)+r_b,& b(0)&=0 .
 \end{aligned}
$$

Recall $B(u,v)=-\Pi[(u\cdot\nabla)v]$ from §1.1.1. Subtract $B(w,w)$
from $B(u,u)$. Only the mixed terms with $U$ remain. At $(1,n)$ they
use $u_{n-2}$ and $u_{n+2}$ because $U$ shifts the second
index by two. For $m=n\pm2$, the incoming velocity is
$(-m,1,0)u_m$. Before projection the two orders together
give
$$
 -i\tfrac H2\big((-m,1,0)+(n-m,0,0)\big)u_m .
$$
Projection onto $(1,n,0)^\perp$ changes the $y$ coordinate
of the vector in parentheses to
$$
 \frac{1+2nm-n^2}{1+n^2}.
$$
At $n=0$ this is one. At $n=\pm2$ the numerator is $-3$
for $m=0$ and $13$ for $m=2n$. Taking the indicated real
and imaginary parts gives both equations.

The rows at transverse frequency four could oppose the transfer.
The bound on $c$ in §1.11.7 limits their effect. It remains to
control the two contributions from $B(w,w)$.

#### 1.11.9. How large can the disturbance grow?

Keep the shear amplitude $A$ free and put $D(t)=\|w(t)\|_0^2$.
The difference of the two coast equations gives
$$
 w'=\Delta w+B(U,w)+B(w,U)+B(w,w).
$$
Apply the cancellation of §1.11.2 to $U+w$ and $U-w$. Adding
the identities and using $B(U,U)=0$ gives
$$
 \langle w,B(U,w)+B(w,U)\rangle
 =-\langle U,B(w,w)\rangle
 =-H\operatorname{Re}\widehat{B(w,w)}_x(P) .
$$
The brackets denote the real spatial inner product. This
reduces the mixed terms to a single Fourier coefficient.

Projection at $P$ leaves the $x$ component unchanged. For
$p+q=P$ replace $q$ by $P$ in the derivative factor as in
§1.1.4. The absolute value of the contribution is bounded by
$$
 2|\widehat w_y(p)|\,|\widehat w_x(q)|
 \le |\widehat w_y(p)|^2+|\widehat w_x(q)|^2 .
$$
As $p$ runs through all keys, so does $q$. Summing costs
at most $D$. By §1.11.2, $\langle w,\Delta w\rangle=-\|w\|_1^2$ and
$\langle w,B(w,w)\rangle=0$. Since $\|w\|_1^2\ge D$,
$$
 D'\le(-2+2|A|e^{-4t})D,\qquad D(0)=\varepsilon^2/2 .
$$
Multiply by the exponential of minus the integral of the
coefficient to get
$$
 D(t)\le\tfrac12\varepsilon^2
            \exp\big[-2t+|A|(1-e^{-4t})/2\big].
$$
**Beat the recording. Can we beat the kick?** Take
$0<|A|\le1$ and $\varepsilon\ne0$. For $t>0$ the exponent
is strictly negative since $1-e^{-4t}<4t$. Both signs of
the kick key occur in $w$ and together contribute at least
$a(t)^2/2$ to $D$. Hence by §1.11.7
$$
              |\varepsilon|e^{-t}<|a(t)|<|\varepsilon|.
$$

Now take $A=20$, $T=1/8$. Drop $-2t$ from the exponent.
Using $e^{-4t}\ge3/5$ for $0\le t\le T$ gives
$$
 D(t)\le\tfrac12 e^{10(1-e^{-4t})}\varepsilon^2
 \le\tfrac12 e^4\varepsilon^2\le28\varepsilon^2.
$$
For both numerical bounds $e<2.72$ suffices.

#### 1.11.10. Bound the remaining interactions

For any key $k$, incompressibility and Cauchy–Schwarz give
$$
 |\widehat{B(w,w)}(k)|
 \le |k|\sum_p|\widehat w(p)|\,|\widehat w(k-p)|
 \le |k|D .
$$
Thus §1.11.9 gives
$$
 |r_a|\le2D\le56\varepsilon^2,\qquad
 |r_b|\le10\sqrt5 D\le700\varepsilon^2 .
$$
No cutoff on the incoming frequencies enters either bound.

Write $\delta=|\varepsilon|$, assume $0<\delta\le10^{-3}$
and take $\sigma=\varepsilon/\delta$. Orient both measurements
along the kick by setting $\alpha=\sigma a$ and $\beta=\sigma b$.
Then $\alpha\ge\delta e^{-t}$ and $\sigma c\le11\alpha/10$
by §1.11.7. In particular
$$
 \tfrac H2(3\alpha-\sigma c)
 \ge19 e^{-4t}\alpha\ge19\delta e^{-5t}.
$$
The errors cost at most $\delta/10$ and $3\delta/4$,
respectively. Since $e^{-5t}\ge1-5t\ge3/8$ on our interval,
the equations of §1.11.8 imply
$$
 \begin{aligned}
 \beta'+5\beta&\ge17\delta e^{-5t},& \beta(0)&=0,\\
 \alpha'+\alpha&\ge4e^{-4t}\beta-\delta/10,& \alpha(0)&=\delta .
 \end{aligned}
$$
The first inequality forces a signal in the neighbouring rows.
The second tells us how much of it must come back.

#### 1.11.11. Above the starting amplitude

Multiply the first inequality of §1.11.10 by $e^{5t}$.
Since $\beta(0)=0$,
$$
 \beta(t)\ge17\delta t e^{-5t}.
$$
The second inequality now gives
$$
 (e^t\alpha(t))'\ge68\delta t e^{-8t}-\tfrac1{10}\delta e^t.
$$
Both comparisons use continuous quantities with right
derivatives. Subtract the indicated antiderivative and use
monotonicity. At $T=1/8$ we obtain
$$
 e^T\alpha(T)\ge\delta\left[
 1+\tfrac{17}{16}(1-2/e)-\tfrac1{10}(e^T-1)\right].
$$
Use $e>27/10$ and $e^T\le8/7$, the latter from
$e^{-T}\ge1-T$. The bracket is at least
$$
 1+\tfrac{17}{16}(1-20/27)-\tfrac1{70}
 > \tfrac{11}{10}\cdot\tfrac87 .
$$
We have proved
$$
 |a_{\rm rec}(T)|<|\varepsilon|
 <\tfrac{11}{10}|\varepsilon|<|a(T)|.
$$

The kick first loses amplitude. While it is still below
its starting size, the odd rows it has changed are already
acting back on it. By $T$ the original wave has gained more
than ten percent, while the sum of squares
$\sum_k|\widehat u(k)|^2$ falls by §1.11.2.

The recording was exact at every time in the unedited motion.
Playing it back removed the ability of $O$ to respond to $E$.
The comparison with playback holds at every positive time.
The gain over the starting amplitude occurs by $T$ without
further forcing.

### 1.12. The unforced reading from forced runs

#### 1.12.1. Keep the force and change the motion past it

Can we recover $G(a)$ without ever switching the force off?
We will use only the accumulated action of forced motions and
the record of which dates they reached.

Fix a state-valued force $g$ continuous in $H^5$ on $[0,\infty)$
with $\int_0^\infty X(g(s))\,ds<\infty$, where $X=W_{-1}$ weights row lengths by $1/|k|$.
$W_0$ sums the lengths and $W_1$ weights them by $|k|$.
Choose $e\in\mathbb R^3$ with $k\cdot e\ne0$ for every nonzero
integer row. Set
$$
 b(t)=\lambda t^2e,\qquad g_\lambda(t,x)=g(t,x+b(t)).
$$
This is the quadratic translation used by Tao (§4.1). The frame
starts at rest. Its acceleration is constant.
The force has exactly its old size $X(g(t))$ at every date.
In §1.12.9 we return to the original force pattern by allowing
a spatial mean velocity and an affine part of the pressure.

**Claim.** Given $\varepsilon>0$, for all sufficiently large
$\lambda$ we have
$$
 \big|T^{g_\lambda}_{0,t}\phi(a)-K_t\phi(a)\big|<\varepsilon
 \tag{10}
$$
for **every** state $a$, date $t\ge0$ and stable test $\phi$.
The two sides of the comparison use the forced and unforced
discounts respectively (§1.3.18 and §1.2.5). If either endpoint
is missing, the estimate uses zero for its reply.

The order of choice matters. After fixing the acceleration we
can choose a date and ask whether its two endpoints are close.
We can even choose the test after seeing one of them.
The comparison takes place in the moving frame.

**What if the force can stand still?** If $e\cdot e_x=0$,
the force $e^{-t}e_y\cos x$ is unchanged by every such
translation. From rest the velocity is $te^{-t}e_y\cos x$,
since the shear does not transport itself. At $t=1$ even
the constant test one detects the loss of discount.

#### 1.12.2. Integrate one row before taking its size

We can take $e=(1,r,r^2)$. Each nonzero integer row rules out
at most two real numbers $r$, so countably many exclusions suffice.

Fix $H\ge0$ and put $P(t)=\int_0^t g_\lambda(s)\,ds$ on
$[0,H]$. Translation multiplies row $k$ by a phase, preserving
all its norms. It acts continuously in $H^5$, as we see by
first truncating the series of a fixed state, then using the
isometry to vary the state. For $k\ne0$ write $c=k\cdot e$.
Then
$$
 P_k(t)=\int_0^{t^2} e^{i\lambda c y}
             \frac{g_k(\sqrt y)}{2\sqrt y}\,dy .
$$
The apparent singularity costs at most
$\sqrt d\,\sup_{[0,H]}|g_k|$ on $0<y<d$. Away from zero,
approximate the continuous factor by a step function in
integral norm. The integral of the exponential on any piece
has modulus at most $2/(\lambda |c|)$ for $\lambda>0$.
This also holds on a piece cut short at $t^2$. Hence each
$P_k$ tends to zero uniformly in $t$.

Put $M=H\sup_{[0,H]}\|g\|_5$. Since $\|P(t)\|_5\le M$,
each $|k|\,|P_k(t)|$ is bounded by $M|k|^{-4}$.
These bounds sum by §1.1.4. Discard a common small tail and
apply the row estimate on the remaining finite set. We have
proved
$$
 \sup_{0\le t\le H}W_1(P(t))\longrightarrow0 .
$$
This also bounds $W_0(P)$ and $X(P)$. We used no common lower
bound on the nonzero frequencies $|c|$.

#### 1.12.3. Subtract the accumulated impulse

Let $u$ be any arc from $a$ under $g_\lambda$ that reaches
$t\le H$. Suppose $W_1(P)\le\delta$ throughout $[0,H]$, with
$0<\delta\le2$. Put
$$
 Y=u-P,\qquad m=W_0(Y),\qquad p(s)=q_Y(0,s).
$$
Unlike a bound on the applied force, the bound on its primitive
allows cancellation over time. As in §1.3.13 the subtraction
removes the force from the derivative. The residual of $Y$
is $\mathcal N(u)-\mathcal N(Y)$. Expand about $Y$ using
$u=Y+P$. The paired product estimate of §1.1.4 gives
$$
 \begin{aligned}
 X(\mathcal N(u)-\mathcal N(Y))
 &\le W_1(P)+mW_0(P)+\tfrac12 W_0(P)^2\\
 &\le\delta(2+\delta/2+m^2)=R(m).
 \end{aligned}
$$

There is no bound on $m$ common to all initial states. But
$p'=-m^2p$ gives $\int_0^t pm^2=1-p(t)\le1$. Hence
$$
 \int_0^t pR(m)\le\delta\big((2+\delta/2)t+1\big)=E(t).
$$
Since $Y(0)=a$, the residual comparison (3) in §1.2.5 yields
$$
 |p(t)\phi(Y(t))-K_t\phi(a)|\le 3E(t)
$$
for every stable $\phi$. It is the discount of the corrected
path that paid for its large $W_0$ norm. We still have to restore
the actual discount.

#### 1.12.4. Restore the discount

Write $M=W_0(u)$ and $q(s)=q_u(0,s)$. The Fourier norms satisfy
$|M-m|\le\delta$. In particular,
$$
 M^2-m^2\le2m\delta+\delta^2\le R(m),
$$
since $2m\le1+m^2$ and $\delta\le2$. Interchanging $m,M$
gives the other bound with $R(M)$.

Let $D=\int_0^t(M^2-m^2)$. The tangent inequality
$1-e^{-D}\le D$ and the decrease of $p$ give
$$
 \begin{aligned}
 p(t)-q(t)&\le p(t)D\le p(t)\int_0^t R(m)\\
           &\le\int_0^t pR(m)\le E(t).
 \end{aligned}
$$
Use $q'=-M^2q$ in the same argument with the roles exchanged.
Thus $|p(t)-q(t)|\le E(t)$.

The change in the terminal test costs at most $3X(P(t))$.
Both the test and the discount are at most one. Adding the
two costs to §1.12.3 gives
$$
 |q(t)\phi(u(t))-K_t\phi(a)|
 \le 4E(t)+3\delta\le\delta(12H+7).
$$
For any prescribed error $r>0$, take
$\delta=\min(2,r/(12H+7))$ and use §1.12.2.
One choice of acceleration now works on every **attained**
prefix through $H$, for every starting state and every stable
test.

#### 1.12.5. Choose one cut for every later observation

Choose $H$ from the force alone once $\varepsilon$ is given,
so that $3\int_H^\infty X(g(s))\,ds\le\varepsilon/3$.
Use §1.12.4 with $r=\varepsilon/3$.

Suppose $u$ reaches $t\ge H$ and abbreviate $q_u(0,s)$
to $q(s)$. We would like to use the estimate ending at $H$,
but the question concerns time $t$. Ask at $H$ for the
unforced wait of length $t-H$ followed by $\phi$.
This test $K_{t-H}\phi$ is stable by §1.2.6, and
$K_H K_{t-H}\phi=K_t\phi$ by restart, including failure.
Thus
$$
 |q(H)K_{t-H}\phi(u(H))-K_t\phi(a)|\le\varepsilon/3 .
$$

On the remaining interval use the actual forced arc, with
clock reset at $H$, as reference for (3). Its residual is
just $g_\lambda$. Multiply by $q(H)$, use multiplication
of discounts and bound each discount by one. This gives
$$
 \begin{aligned}
 &|q(t)\phi(u(t))-q(H)K_{t-H}\phi(u(H))|\\
 &\qquad\le 3\int_H^t X(g_\lambda(s))\,ds
       =3\int_H^t X(g(s))\,ds\le\varepsilon/3 .
 \end{aligned}
$$
We have a price $2\varepsilon/3$ on every attained prefix,
however late it ends. The potentially long wait cost us
nothing in the stability constant of the earlier test.

#### 1.12.6. What if the forced path stops early?

Fix the requested date $t$ and test $\phi$. Put
$A=K_t\phi(a)$ and $d=2\varepsilon/3$. If the forced
endpoint is missing and $A\le d$, (10) already holds.

Suppose instead that $A>d$. At every attained $s\le t$
repeat the question of §1.12.5 with the cut at $s$.
Apply the estimate for attained prefixes to $K_{t-s}\phi$.
Since this test takes values in $[0,1]$,
$$
 q_u(0,s)\ \ge\ q_u(0,s)K_{t-s}\phi(u(s))
 \ \ge\ A-d>0 .
$$
This is the common lower bound required by §1.3.16.
The translated force is continuous in $H^5$ on $[0,t]$.
Consequently the forced arc reaches $t$, proving (10) in
all cases.

**One path for all dates.** Fix $\eta>0$. Choose the
acceleration in (10) for error $\eta/2$. For $G(a)\ge\eta$
use $\phi=G$. Restart gives $K_tG(a)=G(a)$, so every
date is reached and
$$
 q_u(0,t)G(u(t))\ge G(a)-\eta/2>0 .
$$
There is a single global arc. At each $t$ take the endpoint
of a witness on $[0,t]$. By uniqueness (§1.3.5) these
values agree on every $[0,H]$ with the witness for $H$.
Thus they form an arc there. We have both a global forced
run and a global unforced future available at every release.

#### 1.12.7. Test the distance to the answer

What does (10) tell us about the velocities? Fix
$\eta,\alpha>0$ and choose the error in (10) to be
$$
 r=\min\{\alpha,\eta\min(1,\alpha)\}.
$$
Take **any** unforced coast attaining $t$ with discount
$p=e^{-I_a(t)}\ge\eta$. Test with one. The forced reply
is greater than $p-r\ge0$, so it comes from an actual
endpoint $c=u(t)$ with discount $q$ and $|q-p|<\alpha$.

Now choose the test using this very endpoint,
$$
 \phi_c(v)=\min\{1,3X(v-c)\}.
$$
The triangle inequality and truncation give stability. The
forced reply is exactly zero. This time we know why. The
endpoint exists and the test vanishes there. Therefore
$$
 p\min\{1,3X(S_ta-c)\}<r\le p\min(1,\alpha).
$$
It follows that $3X(S_ta-c)<\alpha$. The discount bound
is required only up to the date in question. The estimate
uses no assumption about the unforced future beyond it.

We can also choose a whole program $C$ of subsequent kicks
and coasts. By §1.2.6 its final discounted reading $J_C$ is
stable. Equation (10) therefore controls the replies to all
such continuations at once, with the discounts from the
original starting time included.

#### 1.12.8. Recover the lifetime reading

For the fixed input $g$ and direction $e$, record just
$$
 F_\lambda(a)=\inf_{t\ge0}T^{g_\lambda}_{0,t}1(a).
$$
An unattained date contributes zero. On a global run we
are taking the infimum of the discounts of that run.

The corresponding unforced infimum is $G(a)$. Indeed
$K_t1(a)\ge K_tG(a)=G(a)$ at every date. Restricting to
attained dates gives precisely the discounts defining $G(a)$.
Apply (10) to the constant test $1$ at every date with error
$\varepsilon/2$, then take infima. For all sufficiently large $\lambda$,
$$
 |F_\lambda(a)-G(a)|<\varepsilon
 \qquad\text{for every }a .
$$
The experiment uses no fresh reading as input. It uses the
whole half-line of observations, with no finite cutoff assumed.

**A criterion.** Fix $a$. Its unforced motion lasts forever
exactly when there is a single $\eta>0$ such that, for
arbitrarily large $\lambda$, a global run under $g_\lambda$
from $a$ has $q_u(0,t)\ge\eta$ for all $t\ge0$.

The floor may depend on $a$ but must work for all these runs.

Indeed if $G(a)>0$, §1.12.6 gives the floor $G(a)/2$ for
all sufficiently large $\lambda$. Conversely a common floor
gives $F_\lambda(a)\ge\eta$ along arbitrarily large
$\lambda$, hence $G(a)\ge\eta$. Use §1.1.2 in both directions.

This argument gives no proof that $G(a)>0$ for every smooth
initial state. If $G(a)=0$, it excludes a common positive floor.
It leaves open whether a particular accelerated run lasts forever.

#### 1.12.9. Return to the laboratory

Let $u$ be the global arc of §1.12.6. Return to the original
spatial coordinates by writing the laboratory velocity as
$m(t)+v(t,x)$, where
$$
 m(t)=2\lambda t e,\qquad v(t,x)=u(t,x-b(t)).
$$
Both $b$ and $m$ vanish at zero. The fluctuation $v$ takes
state values and is continuous in $H^3$ by the translation
argument of §1.12.2.

Row $k$ acquires the factor $e^{-ik\cdot b(t)}$. The same
factor multiplies $\mathcal N(u)_k$, since in each product
the two row indices add to $k$ and projection acts row by
row. The force loses its phase. Differentiating the factor
gives exactly the transport by the mean,
$$
 \partial_t^+ v_k=\mathcal N(v)_k+g_k-i(k\cdot m)v_k .
$$

The projected equation already accounts for periodic pressure.
Allow a spatially uniform force $h(t)$ in addition to $g$.
For the mean equation take the affine pressure on the cover
$$
 p_{\rm aff}(t,x)=(h(t)-2\lambda e)\cdot x .
$$
Then $m'=h-\nabla p_{\rm aff}$. In particular, with $h=0$
the acceleration comes entirely from that pressure gradient.

Translation preserves every row length, so the laboratory
fluctuation has $q_v(0,t)=q_u(0,t)$. For $G(a)\ge\eta$ and
the choice of §1.12.6 this is at least $\eta/2$ for every
$t\ge0$. The spatial mean is excluded from this measurement.

This proves the mean balance and the projected row equations
with the original force. Requiring periodic pressure would
remove the free choice of this gradient. The velocity
comparison in §1.12.7 concerns $u$ in the moving frame.
We assert neither convergence at fixed laboratory points nor
joint smoothness of a reconstructed velocity and pressure.

### 1.13. While a transfer is still in progress

#### 1.13.1. What changes if we remove the recipient?

Take the unforced motion from a switch-off state. Can a row be
receiving something from the other rows while its own presence
still makes no difference to them?

At any attained instant abbreviate $\widehat u(k)$ to $u_k$ and
$\widehat{B(u,u)}(k)$ to $B_k(u)$. Put
$$
 w_k(u)=\operatorname{Re}\langle u_k,B_k(u)\rangle,\qquad
 g_k(u)=w_k(u)-|k|^2|u_k|^2 .
$$
Call $w_k$ the work received by row $k$. Its sign is the net result
of all the nonlinear terms there. The actual rate of change of
$|u_k|^2/2$ is $g_k$. A row can receive positive work and still
shrink.

Choose a finite set $S=-S$ of keys. Set its rows to zero,
leaving the rest untouched, to obtain $v$. Compare the rates
at the start of the two coasts. At each surviving row $q$ the
change is
$$
 g_q(v)-g_q(u)=w_q(v)-w_q(u).
$$
The sum of these changes is **exactly** $\sum_{k\in S}w_k(u)$.
Indeed $\sum_q w_q=0$ by the first integration by parts in
§1.11.2, valid in three dimensions. Subtract the two sums and
use $v_k=0$ on $S$. All sums converge absolutely by
Cauchy–Schwarz.

In particular take $S=\{k,-k\}$ with $w_k(u)>0$. Conjugacy
gives $w_{-k}=w_k$. The surviving rates therefore increase by
$2w_k(u)$ in total. At least one increases strictly. Its squared amplitude
starts equal in the two coasts, so it is strictly larger in the
edited coast at every sufficiently short positive wait. Both
starts have positive lifetimes. The effect could be confined
to the very rows that supplied the work.

#### 1.13.2. What an empty row can report

Take two global coasts. Start the first from
$$
 u=32e_x\cos y+16e_z\big(\cos x+\sin(x+y)\big)
$$
and the second from $v$ with the sine removed. Globality follows
from §1.7.2 applied to the shear, which decays by heat.
At key $(1,j,0)$ write $z_j$ for the vertical coefficient.
Initially $z_0=8$, $z_1=-8i$ and all the others vanish.
In the second coast $z_1$ also vanishes at the start.

By §1.8.1 the opening equation in each run is
$$
 z'_j=-(1+j^2)z_j-16i(z_{j-1}+z_{j+1}).
$$
At $k=(1,1,0)$ the first coast has $w_k=1024$ and
$g_k=1024-128=896$. The row is growing. Removing its pair
raises $g_q$ from $-1088$ to $-64$ at $q=\pm(1,0,0)$.
**No other surviving rate changes.** The shear evolves
independently. Every remaining row starts at zero, so its
squared amplitude has zero derivative in both coasts.

Even the full squared slope $\|u\|_1^2$ is growing at launch.
Each shear row contributes $-256$ to the half-rate. Weight
the three pairs by squared key length, counting both signs
and doubling to get the derivative,
$$
 4\big(-256-1088+2\cdot896\big)=1792 .
$$
The only growing pair draws from a single donor pair.

Yet look at $j=2$. Its velocity derivative is $-128$ in
the first coast and zero in the second. With superscripts
indicating the initial states,
$$
 \lim_{t\downarrow0}
 \frac{|z_2^u(t)|^2-|z_2^v(t)|^2}{t^2}=16384 .
$$
Divide each coefficient by $t$ before squaring and use the
right derivatives. The effect on the next velocity is already
present when the rate of its squared amplitude says nothing.

#### 1.13.3. Receiving and passing on

Can a row also be supplying the next one while it grows?
Start a coast from
$$
 2e_x\cos y+e_z\cos x .
$$
It lasts forever by §1.7.2 applied to the planar coast of
§1.11.2. As in §1.8.1 write
$z_j=\widehat u_z(1,j,0)$, put $\lambda_j=1+j^2$ and $c=e^{-t}$.
For all integer $j$,
$$
 z'_j=-\lambda_j z_j-ic(z_{j-1}+z_{j+1}),\qquad
 z_j(0)=\tfrac12\mathbf1_{j=0}.
$$
The contribution from $j$ to the rate of $|z_{j+1}|^2/2$ is
$$
 F_j=\operatorname{Re}\big(\overline{z_{j+1}}(-ic)z_j\big).
$$
In the equation for $|z_j|^2/2$ the reverse contribution is $-F_j$. A positive $F_j$ specifies
a direction of transfer between two particular rows.

For every finite $m$, throughout some interval $0<t<\delta_m$,
the central row is nonzero and losing squared amplitude, while
for $0\le j<m$
$$
 F_j>0,\qquad (|z_{j+1}|^2/2)'>0 .
$$
Indeed the central rate starts at $-1/4$. Put $a_0=1/2$ and
$a_{n+1}=-ia_n/(n+1)$. For $j\ge n$ the limit of $z_j/t^n$
at zero from the right is $a_n$ if $j=n$ and zero otherwise.
Start with continuity. For $j\ge n+1$ divide the row equation
by $t^n$. Only the lower neighbor can give a nonzero limit,
and only at $j=n+1$. Integrating gives the next assertion.

Thus both $(-ic)z_j/t^j$ and $z'_{j+1}/t^j$ tend to
$(j+1)a_{j+1}$. Each claimed positive rate divided by $t^{2j+1}$
tends to $(j+1)|a_{j+1}|^2>0$. Intersect the finitely many
intervals.

#### 1.13.4. Keep the phases fixed

Could the interval for positive transfers shrink to nothing as
we demand more links? We will get **one interval for all the
links**. Its construction begins with the phases of the rows.

Put $Z_j=i^jz_j$ for every integer $j$. On $[0,1]$ we have
$$
 Z'_j+\lambda_j Z_j=c(Z_{j-1}-Z_{j+1}).
$$
By the first law of §1.11.2 the initial $\|u\|_0$ bounds
every $|Z_j|$ throughout. The coefficients in the equation
are real, so the imaginary parts obey the same equation.
They start at zero since only $Z_0(0)=1/2$ is nonzero.
The two neighbours give $\sigma'=2c=2e^{-t}$ in §1.7.6.
Taking $B=0$ keeps every row real without imposing a last row.

Write $b_j=Z_j$ for $j\ge0$. Now $F_j=c b_j b_{j+1}$.
It suffices to keep the real numbers $b_j$ strictly positive
for all $j$ on one interval immediately after zero. The term
$-c b_{j+1}$ in the equation for $b_j$ is the difficulty.

#### 1.13.5. Keep the rows in order

Introduce the differences $d_j=b_j-b_{j+1}$. By continuity
$d_0>0$ on some $[0,\delta]$ with $0<\delta\le1$.
For $j\ge1$ the two families start at zero and satisfy
$$
 \begin{aligned}
 b'_j+\lambda_j b_j&=c(d_{j-1}+d_j),\\
 d'_j+\lambda_j d_j&=c d_{j-1}+(2j+1-c)b_{j+1}+c b_{j+2}.
 \end{aligned}
$$
Every coefficient on the right is nonnegative, but $2j+1-c$
grows with $j$. We need the heat rate of each row this time.
Suppose $b_j,d_j$ for $j\ge1$ are bounded below by $-R e^{8t}$.
Some $R>0$ works by the uniform bound in §1.13.4. Both right
sides are bounded below by
$-(2j+2)R e^{8t}$. Since
$$
 2j+2<(\lambda_j+8)/2 ,
$$
for $f=b_j$ or $d_j$ we have
$(\partial_t+\lambda_j)(f+(R/2)e^{8t})\ge0$.
Multiply by $e^{\lambda_j t}$ and integrate from zero.
This halves $R$. Iteration gives $b_j\ge b_{j+1}\ge0$ for $j\ge0$.

Now $b_0>0$. Induct on $j$ at an interior time.
If $b_{j-1}>0$ and $b_j=0$, then $b_{j+1}=0$, so
$b'_j=c b_{j-1}>0$ at an interior minimum. This is impossible.
Hence, shortening the interval only to keep the central row
nonzero and decreasing in squared amplitude,
$$
 \text{for every }0<t<\delta\text{ and every }j\ge0,\quad F_j(t)>0.
$$
Every $F_j(0)$ is zero for $j\ge0$. No link has a positive waiting
interval. At each fixed $0<t<\delta$, $F_j(t)\to0$ as $j\to\infty$, since the
coefficients are square summable. The common interval concerns
the transfers. The claim about growth after all losses in
§1.13.3 still has a finite list.

#### 1.13.6. How much can a list of rows see?

Our example lasts forever. What would have to happen before
a finite stop? Fix a switch-off state $a$ and **suppose**
$T_a=H<\infty$. In the rest of this group $H$ denotes this
unforced endpoint. We make no observation at $H$.

At an attained state $u$, repeat the following experiment for
each key $k$. Remove just the pair $\{k,-k\}$ as in §1.13.1.
Write $R_{qk}$ for the change in the rate of $|u_q|^2/2$
on a surviving row $q$. Enter zero in the two deleted positions.
For each choice of the removed pair,
$$
 \sum_q R_{qk}=2w_k(u).
$$
Suppose we can observe only a list $S=-S$ of rows. We let
the observer inspect the whole velocity before choosing $S$.

**Claim.** Fix $L\ge1$. For every sufficiently large integer $N$
there is a single instant
$$
 H-\frac1{2N}\le s<H-\frac1{N^2}
$$
at which the following holds. Choose any such list with at most $N$
keys and $\sum_{q\in S}|q|\le N$. At $u=S_s a$ some $k\notin S$
satisfies
$$
 0<g_k(u),\qquad L\sum_{q\in S}|R_{qk}|<g_k(u).
$$
Thus a row is growing even after diffusion. Its removal with
its conjugate changes the rates outside the list by more than
$2w_k-g_k/L$ in total. The absolute values prevent cancellation
on the list. The observer can change the list with the state,
and we can change $k$ with the list.

To prove this, we first find the instant without choosing
any list. We will also ask what happens if we erase the whole
list at that instant.

#### 1.13.7. A slope bound for reaching the horizon

At a state $u$ put $Y=\|u\|_1^2$. For integers $N\ge1$ we claim
$$
 Y\le N/16384\quad\Longrightarrow\quad N^{-2}<T_u .
$$
Keep the rows in the cube $|k|_\infty\le N$ and call the
result $v$. Use $v$ held still for time $h=N^{-2}$ as the
reference in §1.2.4. Its residual costs at most
$W_1(v)+W_0(v)^2/2$ in $W_{-1}$ by §1.1.4, and its discount
is at least $1-hW_0(v)^2$. Thus it suffices that
$$
 3W_{-1}(u-v)+h\big(3W_1(v)+\tfrac52 W_0(v)^2\big)<1.
$$

The [cube shell, A010014](https://oeis.org/A010014)
$|k|_\infty=m\ge1$ has $24m^2+2\le26m^2$ keys,
each of length at least $m$. Hence
$$
 \sum_{0<|k|_\infty\le N}|k|^{-2}\le26N,\qquad
 \sum_{|k|_\infty>N}|k|^{-4}\le26/N
$$
by summing $m^{-2}\le1/(m-1)-1/m$ on the tail.
Pairing against $(|k||u_k|)_k$ by Cauchy–Schwarz gives
$$
 \begin{aligned}
 W_{-1}(u-v)^2&\le26Y/N\le1/36,\\
 W_1(v)^2&\le(3N)^3Y\le N^4/64,\\
 W_0(v)^2&\le26NY\le N^2/100 .
 \end{aligned}
$$
The left side of the sufficient test is at most $1/2+2/5$.

Consequently the squared slope at $t=H-N^{-2}$ must exceed
$N/16384$ whenever $t\ge0$. Otherwise restarting there would
attain $H$.

#### 1.13.8. Find a rapid rise strictly before the last test

Along the unforced coast put
$$
 E=\|u\|_0^2,\quad Y=\|u\|_1^2,\quad D=\|u\|_2^2,\quad
 P=\sum_k |k|^2 w_k(u).
$$
We have $E'=-2Y$ and $Y'=2(P-D)$. The first law is the
one used in §1.13.1. For the second, pair the row equation
with $|k|^2u_k$ and take real parts. Equivalently differentiate
the squared norm of $(|k|u_k)_k$ in $\ell^2$. The $H^3$
right derivative on each attained prefix suffices.

For **any** fixed $C>0$, on every sufficiently late interval
$[b,t]=[H-1/(2N),H-1/N^2]$ we claim that
$$
 P-D>CN(1+Y)\qquad\text{somewhere in }[b,t).
$$
Indeed $E$ decreases to its infimum on $[0,H)$, so
$2(t-b)+E(b)-E(t)\to0$. For $N\ge4$, $t-b\ge1/(4N)$.
There must be $r\in[b,t]$ with $Y(r)<N/32768$ for all large
$N$. Otherwise $E(b)-E(t)=2\int_b^tY\ge1/65536$.

By §1.13.7 the rise $Y(t)-Y(r)$ exceeds $N/32768$.
For large $N$ it therefore exceeds
$$
 CN\big(2(t-r)+E(r)-E(t)\big).
$$
Put $F(s)=Y(s)-CN(2s-E(s))$. Since $F(t)>F(r)$, subtract
its secant line on $[r,t]$. The continuous difference vanishes
at both ends, so it attains a minimum at some $s<t$.
There $F'_+(s)$ is at least the positive secant slope, as required.

#### 1.13.9. Bound the contribution of one growing row

All row estimates through §1.13.12 are at a single state $u$.
Write $x_p=|u_p|$, $y_p=|p|x_p$ and
$$
 J(r)=2(Yx_r^2+Ey_r^2),\qquad \sum_r J(r)=4EY .
$$
For any finite set $A$ of input keys,
$$
 \left(|k|\sum_{p\in A}x_p x_{k-p}\right)^2
 \le\sum_{p\in A}J(k-p).
$$
Indeed $|k|\le|p|+|k-p|$ gives the two sums
$\sum y_p x_{k-p}$ and $\sum x_p y_{k-p}$ over $A$.
By Cauchy–Schwarz their squares are at most
$Y\sum_{p\in A}x_{k-p}^2$ and $E\sum_{p\in A}y_{k-p}^2$.
This proves the bound by squaring their sum.

Taking all keys and using the row estimate of §1.1.4 gives
$|B_k(u)|^2\le4EY$. Complete the square with $X=|k|^2x_k$
to obtain
$$
 |k|^2g_k(u)\le X|B_k(u)|-X^2\le EY.
$$
Thus even a growing row at very high frequency has a limited
share in $P-D=\sum_k|k|^2g_k(u)$.

We will use the finite version too. If $v$ is obtained by
erasing a list $S=-S$, put $l=u-v$. The difference of
nonlinearities is $B(l,v)+B(v,l)+B(l,l)$. Pairing the first
two terms by §1.1.4 and bounding the last separately gives
$$
 |B_k(u)-B_k(v)|\le 2|k|\sum_{p\in S}x_p x_{k-p}.
$$

#### 1.13.10. Erase the whole list

Can a few rows account for the rise by participating in many
other rows' equations? With $v$ as in §1.13.9 we claim
$$
 P(u)\le P(v)+D(u)/2+20\,\#S\,EY .
$$
Here $P(v)$ recomputes both inputs to the nonlinearity and
pairs its output with the surviving velocity.

Set $r_k=B_k(u)$ on $S$, and $r_k=B_k(u)-B_k(v)$ elsewhere.
Then $P(u)-P(v)=\sum_k|k|^2\operatorname{Re}\langle u_k,r_k\rangle$.
By §1.13.9,
$$
 \sum_k |r_k|^2
 \le4\,\#S\,EY+4\sum_{p\in S}\sum_k J(k-p)
 =20\,\#S\,EY .
$$
Use $|k|^2x_k|r_k|\le |k|^4x_k^2/2+|r_k|^2$ and sum.

Take $C\ge L+20E(a)$ in §1.13.8. At the resulting instant,
**every** list $S=-S$ of at most $N$ keys, even without a restriction
on their lengths, leaves
$$
 P(v)>D(u)/2+LN(1+Y).
$$
In particular there are surviving keys $p,q$ with
$|p|<|q|$ and $w_p(v)<0<w_q(v)$. Indeed the work sums to zero
and its weighted sum is positive, so both signs occur.
Let $d$ be the infimum of $|p|^2$ over negative rows.
If every positive row had $|q|^2\le d$, every term of
$\sum_q(|q|^2-d)w_q(v)=P(v)$ would be nonpositive.

This orders two rows by length. It gives no direct link
between them. The bound pays only half of $D(u)$ and need
not establish growth of $Y$ from $v$.

#### 1.13.11. Fix the observer and vary the recipient

Return to the **original** state $u$. Fix one observed row
$q$. How much can it record across all the experiments that
remove a single pair? We claim
$$
 \sum_k |k|^2 |R_{qk}|\le |q|(2+8E)Y .
$$
Here $k$ and $-k$ index the same experiment twice. The weight
on the left belongs to the removed row. The length on the
right belongs to the observer.

For $q\notin\{k,-k\}$ the coefficient $u_q$ is unchanged.
Using the last bound of §1.13.9 with $S=\{k,-k\}$ gives
$$
 |R_{qk}|\le 2|q|x_q
   \left(x_k x_{q-k}+x_{-k}x_{q+k}\right).
$$
This also holds at the deleted positions by our convention.
For the first term use
$$
 \begin{aligned}
 2|k|^2x_q x_k x_{q-k}
 &\le y_k^2+(|k|x_q x_{k-q})^2\\
 &\le y_k^2+J(k-q).
 \end{aligned}
$$
The first line uses conjugacy. The second is the input
estimate of §1.13.9 with just $p=q$.
Summing gives $Y+4EY$. Replacing $k$ by $-k$ handles the
second term with the same bound. This proves the claim.

Our bound on the total for a list of observers is therefore
proportional to $\sum_{q\in S}|q|$. This is where the second
restriction on the list in §1.13.6 enters.

#### 1.13.12. Choose the instant before the list

Use §1.13.8 once, with
$$
 C=L+20E(a)+L(2+8E(a)).
$$
This already gives the conclusion of §1.13.10. At the same
instant let the observer choose any list $S$ permitted in
§1.13.6. If it saw at least $g_k/L$ of absolute change for
every growing $k$ outside $S$, then
$$
 \begin{aligned}
 P-D
 &\le \#S\,EY + L\sum_{q\in S}\sum_k |k|^2 |R_{qk}|\\
 &\le NEY + LN(2+8E)Y \le CN(1+Y).
 \end{aligned}
$$
The first line uses §1.13.9 on the list itself. Outside it
the proposed bound also holds when $g_k\le0$. The second line
uses §1.13.11 and $E\le E(a)$. This contradicts the choice of
instant and proves §1.13.6.

For the resulting growing row $k$, the **signed** response
off the list satisfies
$$
 \sum_{q\notin S}R_{qk}>2w_k-g_k/L>0.
$$
Indeed $0<g_k\le w_k$, and even the absolute changes on the list
sum to less than $g_k/L$. Some surviving row outside it has a
strictly larger rate after the pair is removed.

Removing a pair tests its whole presence. We have yet to isolate
the part just received. And a positive $R_{qk}$ means keeping
the pair makes the rate at $q$ **lower**, as in §1.13.2.

Can we choose the instant in §1.13.6 so that two growing rows
$k,q$ have $R_{qk}<0$? Then keeping the recipient would be
helping another row grow at that same instant.

### 1.14. What passes through a growing row?

#### 1.14.1. Move the pair by what it receives

Removing a pair tests what its presence does. To test its
motion, leave it in place and give just that pair a step in
the direction in which the equation is moving it.

Use the rates $w_k,g_k$ and the removal test $R_{qk}$ of
§1.13. Fix $k\ne0$. Let $f$ be a real, mean-zero, divergence-free field
in Fourier coordinates and $a$ its restriction to $\{k,-k\}$.
For $q\ne\pm k$ define
$$
 D_{qk}(f)=\operatorname{Re}\langle u_q,
        B(a,u)_q+B(u,a)_q\rangle .
$$
Enter zero at $\pm k$. Since $a$ has only parallel wavevectors,
$B(a,a)=0$. For every real step $s$ the surviving rates satisfy
$$
 g_q(u+sa)-g_q(u)=sD_{qk}(f).
$$
In particular $D_{qk}(u)=-R_{qk}$. If $g_k>0$, the part of
$\dot u_k$ along $u_k$ is $g_k u_k/|u_k|^2$ in the real inner
product. Its effect is $-g_k R_{qk}/|u_k|^2$. Wherever keeping
$k$ helps, this part helps too. The perpendicular part can still
change the sign.

The two mixed terms also vanish at $k$. The only possible
partners of $\pm k$ there are $0$ and $2k$, and the latter
has velocity perpendicular to $k$. Thus $B_k(u+sa)=B_k(u)$.
Apply the zero sum of work in §1.13.1 before and after the
step with $s=1$. The change at the two moved rows determines
the sum over the others,
$$
 \sum_q D_{qk}(f)=-2\operatorname{Re}\langle f_k,B_k(u)\rangle .
$$
Here conjugacy accounts for the two equal terms. The row sums
of work converge absolutely, so the same holds for their difference.

Write $B=B(u,u)$ when it occurs as a field, and put
$\lambda_k=|k|^2$, $d_k=B_k-\lambda_k u_k$. The equation
gives $\dot u_k=d_k$. Write $J_{qk}=D_{qk}(d)$ for the
contribution of this pair's motion to the change of $g_q$.
The full derivative of $g_q$ includes the motion of other
rows as well. Substituting $f=d$ gives
$$
 \sum_q J_{qk}=-2h_k,\qquad
 h_k=|B_k|^2-\lambda_k w_k=|d_k|^2+\lambda_k g_k .
$$
Thus $|u_k|^2,g_k,|B_k|^2$ settle the total. A growing pair
lowers the other rates in sum. Which rates does it raise?

#### 1.14.2. One more reading in a shear

Consider a finite launch with a horizontal shear and a vertical
velocity independent of $z$. Put
$$
 u_{(0,m,0)}=a_m e_x,\qquad u_{(1,n,0)}=c_n e_z ,
 \qquad a_0=0,\quad a_{-m}=\overline{a_m}.
$$
Include the conjugates of the vertical rows. All unspecified
coefficients vanish. The shear decays by heat and the coast
is global by §1.7.2. Finiteness is required only at launch.

Write $n$ for the vertical row at $(1,n,0)$. Its pair consists
of $(1,n,0)$ and $(-1,-n,0)$. The vertical field advects
neither field. The shear transports
the vertical field into vertical rows, where projection
leaves the result unchanged. Thus
$$
 T_{nj}=-i a_{n-j}c_j,\qquad
 B_n=\sum_j T_{nj},\qquad d_n=B_n-(1+n^2)c_n .
$$
Fix $n\ne j$. Row $j$ contributes $T_{nj}$ to the input
at $n$. Now use the same shear in the other direction.
The effect at $j$ of moving $n$ by the vertical increment
$f_n$ is
$$
 \operatorname{Re}\big(\overline{c_j}(-i a_{j-n})f_n\big)
 =-\operatorname{Re}(\overline{T_{nj}}f_n).
$$
Putting $f_n=-c_n$ gives $R_{jn}$. Putting $f_n=d_n$ gives
$J_{jn}$.

**Remove the observer.** Delete the pair of $j$ and read
the squared input at $n$ again. The new input is
$B_n^{(-j)}=B_n-T_{nj}$. Expanding its square gives
$$
 2J_{jn}=|B_n^{(-j)}|^2-|B_n|^2
       -|a_{n-j}|^2|c_j|^2+2(1+n^2)R_{jn}.
$$
So once the amplitudes, the original input magnitudes and
the ordinary removal responses are known, a single further
squared magnitude settles the signed effect. This calculation
uses the shear in both directions. The sum in §1.14.1
requires no such geometry.

Could the original measurements at *all* rows already
supply the extra reading?

#### 1.14.3. Agree at every row

Use the following two launches of §1.14.2. Write the four
positive shear frequencies in order and the four vertical
indices from $-2$ to $1$,
$$
 \begin{aligned}
 (a_1,a_2,a_3,a_4)&=10(1+i,1+i,1\pm2i,1\pm2i),\\
 (c_{-2},c_{-1},c_0,c_1)&=100(1,1,-1,i).
 \end{aligned}
$$
Use the same sign twice. Compare the minus launch with the plus
launch. Give the observer the following data.

* The squared amplitudes at every row agree.
* The rates $g$ agree even after **any common deletion** of
  conjugate pairs. Indeed the shear gains are $-m^2|a_m|^2$.
  Among occupied vertical rows the only separation at which
  the shear changed is $3$, between $-2$ and $1$. The change
  in $-i a_{\pm3}$ is real and these two velocities are
  perpendicular in the real inner product. Each individual
  work term therefore agrees, and deletion simply drops terms.
  Every empty row has zero gain.
* The squared nonlinear inputs **before deletion** agree even
  at every empty row. To check this, use
  $$
   B_n=-100i\big(a_{n+2}+a_{n+1}-a_n+i a_{n-1}\big).
  $$
  For $n=-6,\ldots,5$, either sign gives the same list
  $$
    10^{-6}|B_n|^2=(5,20,2,10,5,10,18,5,16,2,10,5).
  $$
  All remaining inputs follow by conjugacy or vanish.

In particular, at each row the total effect of its motion on
the others agrees by §1.14.1. We can ask the same question
of both launches without even naming a destination.

**Does any growing pair, by its present motion, help raise
the rate of another growing pair?**

#### 1.14.4. The two possible directions

The four vertical gains in the order of §1.14.3 are
$$
 50\,000,\qquad 280\,000,\qquad -310\,000,\qquad -120\,000.
$$
Only the pairs at $k=-2$ and $q=-1$ grow. The full squared
slope rises in both launches. By §1.13.8 its opening derivative
is
$$
 4\left(5g_{-2}+2g_{-1}+g_0+2g_1-
             \sum_{m=1}^4 m^4 |a_m|^2\right)=352\,400.
$$
The factor four counts both signs and converts half-rates
to rates.

Keeping $k$ helps $q$ in both launches. Removing it drops
$g_q$ from $280\,000$ to $180\,000$. Now **move** $k$.
The two values of $d_k$ are $500+2000i$ and $500-2000i$.
At $q$ both are tested by the same expression,
$\operatorname{Re}(100(-i)(10+10i)d_k)$. The $500$ contributes
$500\,000$ each time. The perpendicular part contributes $2\,000\,000$
or $-2\,000\,000$. Using §1.14.2 in both directions gives
$$
 \begin{array}{c|rr}
    &\text{minus}&\text{plus}\\ \hline
 J_{qk}&2\,500\,000&-1\,500\,000\\
 J_{kq}&-3\,800\,000&-3\,800\,000
 \end{array}
$$
Conjugacy gives the same answers for the opposite keys.
The answer to §1.14.3 is yes in the minus launch and no
in the plus launch.

The extra reading distinguishes them. Removing $q$ changes
$|B_k|^2$ from $5\,000\,000$ to $13\,000\,000$ in the first launch
and leaves it at $5\,000\,000$ in the second.

Both motions last forever. To ask what is necessary before
a finite stop we return to the full three-dimensional
equation. We will be able to say something about how many
rows are affected, even when we cannot name them.

#### 1.14.5. Let the observer know the recipient

Suppose again that the unforced coast from $a$ has a finite
endpoint $H$. Fix $L\ge1$. For every sufficiently large integer
$N$ there is an attained instant
$$
 H-\frac1{2N}\le s<H-\frac1{N^2}
$$
with **more than $N$ growing keys** having the following
properties. Count both signs. Pick any one of these keys $k$.

First separate the ordered terms in the input,
$$
 B_k=\sum_p T_{kp},\qquad
 T_{kp}=-i(p\cdot u_{k-p})\Pi_k u_p .
$$
Here row $k-p$ transports row $p$ and $\Pi_k$ is the projection
at $k$. We keep that order. In §1.16.2 it will give the
work done on the recipient by each sender.
Even the $N$ largest contributions have small total length
compared with the length of the full sum.
For every list $A$ of at most $N$ keys,
$$
 2L\sum_{p\in A}|T_{kp}|<|B_k|.
$$

Next take either the nonlinear input $f=B$ or the actual
motion $f=d$. With $F_q=D_{qk}(f)$ put
$$
 W=\operatorname{Re}\langle f_k,B_k\rangle
    =\begin{cases}|B_k|^2& f=B,\\ h_k& f=d.\end{cases}
$$
Moving just the pair by $f_k$ changes the surviving rates
by $-2W$ in sum. For every list $S$ of at
most $N$ observers,
$$
 L\sum_{q\in S}|F_q|<W.
$$
Both lists can be chosen **after** seeing $k$, at any
frequencies. In §1.13.6 the list preceded the choice of
recipient. The experiment there was removal and its comparison
was with $g_k$. Here we move the pair and compare with $W$.

Finally there is a $q$ outside $S$ with $F_q<0$. Suppress
the pair of $q$ just while computing what reaches $k$.
Restore $q$ to observe the effect. The sign survives and
the change is less than $|F_q|/L$. The observer found for
$B$ may differ from the one for $d$.

#### 1.14.6. Choose many growing rows at one instant

At a single state put $x_p=|u_p|$, $y_p=|p|x_p$ and
$$
 C_k=\sum_p y_p^2 x_{k-p}^2 .
$$
This uses only squared amplitudes. Conjugacy gives
$C_{-k}=C_k$. Summing in $k$ first gives
$\sum_k C_k=EY$, in the notation of §1.13.8.

Choose the instant there with multiplier
$(1+4L^2)(1+E(a))$. Since $E\le E(a)$,
$$
 \sum_k \lambda_k g_k=P-D>(1+4L^2)NEY.
$$
For each $k$ test the strict inequality
$$
                 4L^2 N C_k < \lambda_k g_k .
$$
If all the keys passing the test fit in a list of size $N$,
that list contributes at most $NEY$ by §1.13.9. The other
keys contribute at most $4L^2NEY$ by the sum of the $C_k$.
This contradicts the choice of instant.

Take any key passing the test. It is growing, so $w_k>0$.
By §1.14.1,
$$
 4L^2NC_k<\lambda_k g_k\le h_k\le |B_k|^2 .
$$
Thus $4L^2NC_k<W$ and $|f_k|^2\le W$ for either choice in §1.14.5.

#### 1.14.7. Use the same sum on both sides

Keep $k$ from §1.14.6. Orthogonal projection does not
increase the length of a term, so
$$
 |T_{kp}|\le y_p x_{k-p},\qquad
 \sum_p |T_{kp}|^2\le C_k<\frac{|B_k|^2}{4L^2N}.
$$
The squared length of the sum thus exceeds $4L^2N$ times
the sum of squared lengths. This is the sense in which the
inputs must interfere constructively. Cauchy–Schwarz on $A$
gives $(\sum_{p\in A}|T_{kp}|)^2\le NC_k$, proving the
first bound of §1.14.5.

For the second bound, change the two input slots at an
observer $q$. Pairing their contributions as in §1.1.4
gives
$$
 |F_q|\le y_q |f_k|(x_{k-q}+x_{-k-q}).
$$
Indeed the only changed inputs are at $k,-k$, of equal
length $|f_k|$. Their partners are $q-k,q+k$.
The same estimate holds at the two positions where we
entered zero.

Square, apply $(x+y)^2\le2(x^2+y^2)$ and sum over $S$.
Cauchy–Schwarz gives
$$
 \begin{aligned}
 \left(\sum_{q\in S}|F_q|\right)^2
 &\le N\sum_{q\in S}|F_q|^2\\
 &\le 2N |f_k|^2 (C_k+C_{-k})
 \le 4N W C_k < W^2/L^2 .
 \end{aligned}
$$
Since $\sum_q F_q=-2W$, some rate outside $S$ is lowered.

How much of that effect did the observer itself supply?

#### 1.14.8. Leave the observer out of the first calculation

For each $q$ let $v$ be $u$ with $\pm q$ erased. Compute the
increment at $k$ from $v$ and apply it to the **original**
state $u$. Compare with computing it from $u$ throughout.
The difference, original minus modified, is
$$
 A_q=D_{qk}\big(B(u,u)-B(v,v)\big).
$$
It is the same for both choices of $f$. Indeed when
$q\ne\pm k$ the diffusion at $k$ is unchanged, and at
$q=\pm k$ we entered zero. The modified effect is $F_q-A_q$.
Only the first calculation uses $v$.

We claim that even with a different erasure for each observer,
$$
                       \sum_q|A_q|\le16C_k .
$$
To see this, put $r=x_{k-q}$ and $s=x_{-k-q}$.
By §1.13.9,
$$
 |B_k(u)-B_k(v)|\le2|k|x_q(r+s).
$$
Apply the bound on the effect in §1.14.7 to this difference.
Then
$$
 |A_q|\le2|k||q|x_q^2(r+s)^2
       \le4|k||q|x_q^2(r^2+s^2).
$$
For the $r^2$ term use
$4|k||q|\le 6|q|^2+2|k-q|^2$, by the triangle inequality
and $2ab\le a^2+b^2$. This gives at most
$$
 6y_q^2 x_{k-q}^2+2y_{k-q}^2 x_q^2 .
$$
These terms sum to $8C_k$ by exchanging $q$ and $k-q$.
The $s^2$ term costs $8C_{-k}$.

#### 1.14.9. What survives the omission?

Take $N\ge4$. By §1.14.6 and §1.14.8,
$$
 L^2\sum_q|A_q|\le16L^2 C_k\le4L^2NC_k<W.
$$
Suppose $-F_q\le L|A_q|$ at every $q$ outside $S$. Then
$$
 2W=-\sum_qF_q
 \le\sum_{q\in S}|F_q|+L\sum_q|A_q|
 <2W/L .
$$
This contradicts $L\ge1$. Thus some $q$ outside the list has
$$
               -F_q>L|A_q|,\qquad F_q-A_q<0 .
$$
This proves §1.14.5. In particular no list of $N$ keys
contains all the observers with this property.

Take $f=B$. Even after excluding **every** input involving
this observer's pair from the calculation at $k$, the relative
change in the effect is less than $1/L$.

Earlier contributions of $q$ to the other rows are still
in the state. We know that the effect lowers the rate at
$q$. We do not know whether $q$ is growing.

Can motion through a growing pair be forced to **raise**
the rate at another growing pair? By §1.14.4, even deciding
this sign at one instant can require another calculation.

### 1.15. What must shrink for the slope to rise?

#### 1.15.1. Two ways to supply a row

Can the squared slope rise while **every pair helping a growing
row is itself shrinking**? At an instant the answer is yes.
If we ask how long this can go on, we will need to know what
the shrinking rows were doing earlier.

Use §1.14.1 and write $x_k=|u_k|$. Remember that
$$
 w_k=\operatorname{Re}\langle u_k,B_k\rangle,\qquad
 g_k=w_k-\lambda_k x_k^2=\tfrac12(x_k^2)' .
$$
A row can shrink even while receiving positive work. Call it
a **donor** if $w_k<0$. Then $g_k<0$ too. Write $z_+=\max(z,0)$.
Measure the total rate given up through interaction by
$$
 F=\sum_k(-w_k)_+=\sum_k(w_k)_+ .
$$
The equality follows from $\sum_k w_k=0$. Diffusion contributes
nothing to $F$. We will bound the rise of $Y=\sum_k\lambda_k x_k^2$
in terms of $F$.

To name a destination we use a different test. Call the pair
of $k$ a **helper at $q$** if keeping it raises $g_q$, that is,
$D_{qk}(u)>0$. A donor helps somewhere. Indeed for $w_k<0$,
$$
 \sum_q D_{qk}(u)=-2w_k>0,\qquad
 \sum_q J_{qk}=-2(|B_k|^2-\lambda_k w_k)<0.
$$
Keeping the pair helps in sum. The way it is moving lowers the
rates in sum. Must the loss fall on someone it helps?

#### 1.15.2. A donor whose motion helps the growing row

In the shear of §1.14.2 take $a_1=a_{-1}=32$ and
$$
            (c_0,c_1,c_2)=(24i,-8i,-8-8i).
$$
All other coefficients vanish apart from conjugates. Use
$b_j=i^jc_j$, so the input in these coordinates is
$32(b_{j-1}-b_{j+1})$. At launch the readings are
$$
\begin{array}{c|rrr}
 j &0&1&2\\ \hline
 b_j&24i&8&8+8i\\
 w_j&0&-2048&2048\\
 g_j&-576&-2176&1408
\end{array}
$$
Only the pair of $2$ is growing. Each shear key has gain
$-1024$. Counting both signs as in §1.14.4 gives
$$
 Y'=4(-1024-576-2\cdot2176+5\cdot1408)=4352.
$$
Every helper of a growing row is shrinking. Indeed an empty
pair has no effect by presence, and we exclude the pair under
observation.

Look at the donor $1$. Its motion in the new coordinates is
$32(24i-8-8i)-2\cdot8=-272+512i$. In the equations at $0,2$
the contribution of a step $z$ there is respectively $-32z,32z$.
Pair with $b_0,b_2$ and take real parts, first with $z=8$,
then with $z=-272+512i$. This gives
$$
\begin{array}{c|rr}
 q &0&2\\ \hline
 D_{q1}(u)&0&2048\\
 J_{q1}&-393216&61440
\end{array}
$$
Conjugates give the same answers. No shear rate depends on
the vertical velocity. Thus **every** row helped by this
donor's presence is helped by its motion too. The negative
total falls elsewhere. This launch lasts forever.

#### 1.15.3. What a unit of work at high frequency can do

In $P=\sum_k\lambda_k w_k$ a small amount of work can count
a great deal. To compare $P-D$ with $F$ we first estimate
the input with one derivative. Put $W=W_0(u)=\sum_k x_k$
and recall $D=\sum_k\lambda_k^2 x_k^2$.

**Choose a cube.** For an integer $n\ge1$ split $W$ into the
sum on $|k|_\infty\le n$ and the sum outside. By the shell
bounds of §1.13.7 and Cauchy–Schwarz,
$$
 W\le\sqrt{26nY}+\sqrt{26D/n}.
$$
On the inside pair $|k|^{-1}$ with $|k|x_k$. On the outside
pair $|k|^{-2}$ with $\lambda_k x_k$. Omit the zero mode.
If $Y=0$ the state is zero. Otherwise take
$n=\lceil\sqrt{D/Y}\rceil$. Since $D\ge Y$, this lies between
$\sqrt{D/Y}$ and twice that number. Hence
$$
 W^2\le52(nY+D/n)\le156\sqrt Y\sqrt D .
$$

**Put the derivative on the input.** By §1.1.4,
$$
 |k||B_k|\le |k|^2\sum_p x_p x_{k-p}
        \le4\sum_p\lambda_p x_p x_{k-p}.
$$
Here $|k|^2\le2(\lambda_p+\lambda_{k-p})$ and exchanging
$p$ with $k-p$ gives equal sums. Square by Cauchy–Schwarz
with weights $x_{k-p}$, then sum first in $k$,
$$
 \sum_k\lambda_k |B_k|^2
 \le16W\sum_{k,p}\lambda_p^2 x_p^2 x_{k-p}
 =16DW^2 .
$$

#### 1.15.4. A bound by negative work alone

At one key abbreviate $\lambda=\lambda_k$, $w=w_k$,
$x=x_k$, $z=|B_k|$. For every $\eta>0$ we claim
$$
 \lambda w\le
 \tfrac12\lambda^2 x^2+\eta w_++\frac{\lambda z^2}{2\eta}.
$$
If $w\le\lambda x^2/2$ the first term suffices. Otherwise
$0<w\le xz$ gives $\lambda x\le2z$, so $\lambda w\le2z^2$.
Use $(\lambda-2\eta)^2\ge0$ to obtain
$$
 \lambda w\le\eta w+\frac{\lambda^2 w}{4\eta}
             \le\eta w+\frac{\lambda z^2}{2\eta}.
$$
Sum over all keys. The two estimates in §1.15.3 enter in
reverse order. First,
$$
 P\le D/2+\eta F+8DW^2/\eta .
$$
Let $\eta$ decrease to $32W^2$ from above. The last term
is at most $D/4$ throughout. Thus
$$
 \begin{aligned}
 P-D &\le 32W^2 F-D/4\\
     &\le 4992\sqrt Y F\sqrt D-D/4\\
     &\le 4992^2 Y F^2 .
 \end{aligned}
$$
The last line drops the square $(\sqrt D/2-4992\sqrt Y F)^2$.

On each attained closed interval $F$ is continuous. Indeed
$u$ and $B$ are continuous there in $H^3$ and $H^2$ respectively.
Their norm bounds give a common multiple of $|k|^{-5}$ for
$|w_k|$ at every nonzero key. Since $Y'=2(P-D)$, for attained
$b\le t$,
$$
 \log\frac{1+Y(t)}{1+Y(b)}
 \le 2\cdot4992^2\int_b^t F(s)^2\,ds .
$$
If the maximal unforced time $H$ is finite, §1.13.7 makes
the left side unbounded as we vary $t$ in $[b,H)$.

#### 1.15.5. Could the donors have been shrinking all along?

Suppose the unforced coast from $a$ has a finite endpoint $H$.
Choose **any** earlier date $0\le b<H$, however late, and
write $v=u(b)$. Fix $M\ge1$ and a list size $K$. At each
$s\in[b,H)$ set aside
$$
 \{k:x_k(s)\le M|v_k|\}\ \cup\ A,\qquad \#A\le K .
$$
The list $A$ can change with the state. The first set includes
every row that has been shrinking throughout $[b,s]$.

Put $E_0=E(a)$. Since $|B_k|\le2\sqrt{E_0Y}$ by §1.13.9,
the **absolute work** on the union is at most
$$
 B_*\sqrt Y,\qquad
 B_*=2\sqrt{E_0}\left(MW_0(v)+\sqrt{KE_0}\right).
$$
Indeed $|w_k|\le x_k|B_k|$. On the first set sum the bounds
$M|v_k|$, and on the list use Cauchy–Schwarz.

The remaining donors therefore give up at least
$R=(F-B_*\sqrt Y)_+$ in total. This one continuous lower bound
works for every choice of lists. Now
$$
 \int_b^t F^2\le2\int_b^t R^2+2B_*^2\int_b^t Y
 \le 2\int_b^t R^2+B_*^2 E(b).
$$
The last step uses $E'=-2Y$. By §1.15.4 even $\int_b^t R^2$
is unbounded for $t<H$.

Every remaining donor has $x_k(s)>M|v_k|$. Somewhere in
$[b,s)$ it had $g_k>0$, since $(x_k^2)'=2g_k$. At $s$ it has
$g_k<0$. The earlier dates of growth can differ. No fixed
number of exceptions can account for all these reversals.

#### 1.15.6. Choose one date for both tests

Keep $b,M,K$ from §1.15.5 and fix $L\ge1$. For every sufficiently
large integer $N$ we will find a single attained $s\ge b$ in
$$
             [H-1/(2N),\,H-1/N^2)
$$
with the following properties. Count signed keys throughout.

* $F(s)>M\sqrt N$. The absolute work on the entire set put
  aside in §1.15.5 is less than $F(s)/L$, for every list of
  size at most $K$.
* More than $N$ growing keys $q$ each have more than $N$
  helpers $k$ with $x_k(s)>M\sqrt N\,|v_k|$. These helpers
  have grown since $b$. We do not yet know the sign of
  $g_k(s)$.

To choose $s$, sharpen §1.13.8. After the low visit $r$ there,
stop at the **first** time $Y$ reaches $N/16384$. It exists by
continuity. The rise from $r$ still exceeds $N/32768$ and the
elapsed time and drop in $E$ can only be smaller. The same
argument gives, for any fixed $C>0$ and all sufficiently large $N$,
$$
           Y(s)<N/16384,\qquad P-D>CN(1+Y(s)).
$$
In particular $Y(s)>0$ by §1.15.4. Choose $C$ large enough that
$\sqrt C/4992>M+LB_*$. Then §1.15.4 gives
$$
 F(s)>\sqrt{CN}/4992>(M+LB_*)\sqrt N .
$$
As $Y(s)<N$, this proves the first assertion. We will impose
one further lower bound on $C$ before choosing the date.

#### 1.15.7. Sum over the helpers of one recipient

Fix a row $q$. Up to now we have kept the changed pair fixed
and summed its effects over observers. This time keep the
**observer** fixed and vary the pair. We claim
$$
                 \sum_k D_{qk}(u)=4w_q .
$$
Use the ordered terms $T_{qp}$ of §1.14.5. When the pair of
$k$ enters the transporting slot the transported indices
are $q-k,q+k$. When it enters the transported slot they
are $k,-k$. Thus
$$
 D_{qk}(u)=\operatorname{Re}\langle u_q,
    T_{q,q-k}+T_{q,q+k}+T_{qk}+T_{q,-k}\rangle .
$$
For $k=0$ the terms vanish by the zero mean. At $k=\pm q$
they vanish by the observation in §1.14.1. Each of the four
index maps permutes the lattice and $\sum_p T_{qp}=B_q$
absolutely. This proves the claim. Both signs of a helper
pair are counted.

Recall $C_q=\sum_p y_p^2 x_{q-p}^2$ with $y_p=|p|x_p$.
For any list $A$ of at most $N$ keys, each of the four
permutations gives a list of the same size. By §1.14.7,
$$
              \sum_{k\in A}|D_{qk}(u)|
                    \le 4 x_q\sqrt{NC_q}.
$$
This list may already depend on $q$. To use the older velocity
$v$ we need a bound on a set that could be infinite.

#### 1.15.8. The cost of the earlier velocity

Write $z_k=|k||v_k|$, $Z=\sum_k z_k=W_1(v)$. For the current
velocity $u$ put
$$
 U_q=Z\sum_k z_k y_{q-k}^2,\qquad
                    \sum_q U_q=Z^2Y .
$$
The equality follows by summing first in $q$. Whenever both
input keys are nonzero we have
$|q|\le |k|+|q-k|\le2|k||q-k|$.
The zero modes vanish, so weighted Cauchy–Schwarz gives
$$
 |q|\sum_k |v_k|x_{q-k}\le 2\sum_k z_k y_{q-k}
                                  \le 2\sqrt{U_q}.
$$
On $x_k\le R|v_k|$ with $R\ge0$, §1.14.7 bounds the absolute
effect of keeping the pair by
$$
       |q|x_q R |v_k|(x_{q-k}+x_{q+k}).
$$
Sum and use $|v_{-k}|=|v_k|$ for the second term. Together
with §1.15.7 this proves, for every $\#A\le N$,
$$
 \sum_{k\in A\ \mathrm{or}\ x_k\le R|v_k|}|D_{qk}(u)|
 \le 4 x_q\big(\sqrt{NC_q}+R\sqrt{U_q}\big).
$$
We can now afford a larger comparison than for the donors.
Take $R=M\sqrt N$.

#### 1.15.9. Who has already grown?

Choose $C$ in §1.15.6 also greater than
$E_0+4L^2(E_0+M^2 Z^2)$. At the resulting date test each $q$ for
$$
         4L^2 N(C_q+M^2 U_q)<\lambda_q g_q .
$$
More than $N$ keys pass. Otherwise their total contribution
to $P-D$ is at most $NE_0Y$ by §1.13.9. On the rest sum
the left side, using $\sum_q C_q=EY$ and §1.15.8. This gives
$P-D\le CNY$, a contradiction.

Every passing $q$ also passes §1.14.6. In particular it is growing.
Fix it and put $V=\sqrt{NC_q}+M\sqrt{NU_q}$. Then
$$
 (LV)^2\le 2L^2N(C_q+M^2U_q)<\lambda_q g_q .
$$
If $w_q\le x_q LV$, completing the square would give
$\lambda_q g_q\le (LV)^2/4$. Thus $x_q LV<w_q$.

By §1.15.8 the listed pairs and all pairs with
$x_k\le M\sqrt N\,|v_k|$ together contribute less than
$4w_q/L$ in absolute value. Since the signed total is $4w_q$,
some helper lies outside both sets. This holds for **every**
list of size $N$, proving the second assertion of §1.15.6.

If every helper of a growing row is shrinking now, these
helpers too have changed from growth to decline since $b$.
The argument allows that possibility. It also leaves a
distinction between the two tests. In §1.14.4 the pair of
$-2$ helps the pair of $-1$ while itself receiving positive work.

Must any of these growing rows be helped directly by a pair
that is giving up work in total?

### 1.16. When does a donor help a growing row?

#### 1.16.1. Change the row before the helper

In §1.15.2 we could see the donor at work. Now keep the
recipient, its gain and the help it gets from its neighbour
fixed. Can the neighbour cease to be a donor?

Use the shear of §1.14.2 with $a_1=a_{-1}=16$. In the
coordinates $b_j=i^jc_j$ take
$$
                  (b_0,b_1,b_2)=(h,4,2),\qquad h=1,2 .
$$
Include conjugates and set the other coefficients to zero.
Both coasts are global. The input at $j$ in these coordinates
is $16(b_{j-1}-b_{j+1})$. Thus row $0$ sends $64h$ to row
$1$, which sends $128$ to row $2$. These are the only nonzero
transfers apart from their conjugates.
$$
\begin{array}{c|rrr|rrr}
 &w_0&w_1&w_2&g_0&g_1&g_2\\ \hline
 h=1&-64&-64&128&-65&-96&108\\
 h=2&-128&0&128&-132&-32&108
\end{array}
$$
Each shear key has zero work and gain $-256$. Hence
$Y'=4(-256+g_0+2g_1+5g_2)$ is $108$ and $352$ respectively.
The squared slope rises in both launches. It rises faster
at $h=2$ even though the recipient's gain $g_2=108$ is unchanged.[^two_edges]

[^two_edges]: Call the transfers $a,b$. The three works are $-a,a-b,b$. Weight by $1,2,5$ and count conjugates to get $2a+6b$. The one-sign cuts in §1.41.1 give $-2b,-2a$. Can you price a deletion in §1.20.2 from just these two cuts? [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#two_edges)

In both launches $D_{2,1}(u)=128$. At $h=1$ the helper
gives up $64$ in total. At $h=2$ it receives exactly as much
as it sends. It still shrinks, by diffusion alone.

At $h=2$ the only donor pair is that of $0$ and the only growing
pair is that of $2$. There is no shear at distance two, so
$D_{2,0}(u)=0$. In the launch with the larger rise of $Y$,
**no donor helps a growing row.** How much
work has to be received and sent at the same time for this
to happen?

#### 1.16.2. Compare three totals

Return to any state. For the ordered inputs of §1.14.5 put
$$
 A_{qp}=\operatorname{Re}\langle u_q,T_{qp}\rangle,\qquad
 w_q=\sum_p A_{qp}.
$$
Here $q-p$ transports $p$ into $q$. This is the effective
mode-to-mode transfer of Dar, Verma and Eswaran (§4.2).
Reversing the transfer gives $A_{pq}=-A_{qp}$. Indeed
projection drops out against
the test row, $p\cdot u_{q-p}=q\cdot u_{q-p}$ by incompressibility,
and $u_{p-q}=\overline{u_{q-p}}$. The sums below converge
absolutely since $|A_{qp}|\le x_q |p|x_p x_{q-p}$ and
$W_0,W_1$ are finite.

At $p$ let $I_p=\sum_q(A_{pq})_+$ and $O_p=\sum_q(-A_{pq})_+$.
The difference is $w_p$. Compare the **gross** work sent
$\mathcal T=\sum_p O_p$ with the **net** losses $F$ of §1.15.1.
$$
 \Theta=\mathcal T-F
        =\sum_p\big(O_p-(-w_p)_+\big)
        =\sum_p\min(I_p,O_p).
$$
This counts the part both received and sent at the same row.
It says nothing about which came first. Compare this difference
with a third total, the net work received by growing rows.
We will prove
$$
 \boxed{\quad \Theta<F_\uparrow=\sum_{g_q>0} w_q
  \quad\Longrightarrow\quad
  \text{some donor helps a growing row.}\quad}
$$
Even $\mathcal T+Y<2F$ suffices, since
$F-F_\uparrow\le\sum_{g_q\le0}\lambda_q x_q^2\le Y$.

In §1.16.1 count both signs. The two launches have the same
$F=F_\uparrow=256$. Gross work is $384$ and $512$, so
$\Theta$ is $128$ and $256$. The strict test succeeds at
$h=1$. At equality the conclusion fails.

**Try to recover the gross work from the balances.**
At $h=2$ a vertical row $p$ sends $128$ to $q=p+s$,
where $s=(0,1,0)$ is the shear key. Try adding $128$
on each of the arrows
$$
             p\longrightarrow q,\qquad
             q\longrightarrow s,\qquad
             -s\longrightarrow p .
$$
Include the negatives of the keys and subtract on the
reversed arrows. At $q$ the extra $128$ from $p$ is
offset by $128$ sent to $s$. At $p$ the extra cost
is met by $-s$. At $s$ the receipt from $q$ goes to $-p$.
Thus even the two orders together at each output keep
their old sum. Do this for both vertical steps of §1.16.1.
Each step at each sign now counts $256+128+128$ instead
of $128$. Gross work becomes $2048$.

We have changed an assignment on paper. The velocity gives
us the particular ordered product above. For a single
formula giving both assignments see §4.2.

#### 1.16.3. Count both inputs to the same transfer

Mark each donor by $d_k=1$ and put $d_k=0$ otherwise.
For a fixed recipient $q$ form
$$
 r_q=\sum_p(1-d_p-d_{q-p})A_{qp}.
$$
This keeps the work from two unmarked inputs and subtracts
the work from two donors. A mixed pair drops out. Indeed
§1.15.7 and $d_{-k}=d_k$ give
$$
 \sum_{k:w_k<0}D_{qk}(u)
   =2\sum_p(d_p+d_{q-p})A_{qp}=2(w_q-r_q).
$$
Each marked input is counted at both signs of its key.
Thus $r_q<w_q$ suffices for a donor to help $q$.
A signed sum can conceal opposing effects.

Suppose no donor helps any growing row. Then $w_q\le r_q$
wherever $g_q>0$. We claim, with the last two bounds valid
at every state,
$$
 F_\uparrow\le \rho=\sum_{g_q>0}(r_q)_+
       \le \mathcal C=\sum_{w_p\ge0}O_p
       \le \Theta .
$$
For the middle inequality fix a growing $q$, so $w_q>0$.
There are just two ways to contribute positively to $r_q$.

* Both inputs are unmarked and $A_{qp}>0$. Count the work
  sent by $p$ at its destination $q$.
* Both inputs are donors and $A_{qp}<0$. Count the work
  sent by $q$ at its source $q$.

Each sender is unmarked. A transfer is counted at its
destination only for an unmarked transporting key, at its
source only for a marked one. Reversing direction preserves
that mark, so no transfer is counted twice. This proves
$\rho\le\mathcal C$. Finally $O_p\le I_p$ at every unmarked
row, giving $\mathcal C\le\Theta$.

Thus in the absence of direct help $F_\uparrow\le\Theta$,
as required. In §1.16.1 at $h=2$ the two ends of this chain
are both $256$. Every inequality in it is an equality.

**How much did we need to keep?** Suppose we know only
$A_{qp}+A_{q,q-p}$ for each input pair at every output.
We can recover $w_q$ by summing over $p$ and halving.
The weights in $r_q$ are unchanged by interchanging the inputs,
so the same calculation recovers $r_q$. With the squares of
the rows given, the donors, growing rows and $\rho$ are fixed.
Taking positive parts before adding the orders would cost us
this freedom.

#### 1.16.4. Look outside the occupied rows

How long does the absence of direct help in §1.16.1 last?
Look at the vertical row $-1$, with key $(1,-1,0)$. It is
empty. Its gain is zero. At $h=2$ its nonlinear input is
$-32i\,e_z$. Erasing the donor pair of $0$ takes that input
to zero.

**An empty recipient.** At any state suppose $u_q=0$ and
$w_k<0$, with $q\ne\pm k$. Write $B$ for the input at $q$
and $B^-$ for its value with the pair of $k$ erased. If
$$
                              |B^-|<|B|,
$$
then at every sufficiently small positive time on the unforced
coast, $q$ is growing and the pair of $k$ is a donor helping it.

Indeed $u_q'=B$ at launch. Along the coast, erase the pair
afresh at each time when computing $B^-(t)$. Both inputs have
right derivatives by the calculation with retained rows in
§1.11.5.
The effect of keeping the pair is
$$
 D_{qk}(u(t))=\operatorname{Re}\langle u_q(t),B(t)-B^-(t)\rangle .
$$
This and $g_q(t)$ vanish at zero. In each derivative the term
differentiating the input vanishes there too. Thus at launch
$$
 \begin{aligned}
 g_q'&=|B|^2,\\
 D_{qk}'&=|B|^2-\operatorname{Re}\langle B,B^-\rangle
                  \ge |B|(|B|-|B^-|).
 \end{aligned}
$$
Both derivatives are positive and $w_k$ stays negative by
continuity. This proves the claim.

At the empty row $-1$ in our example, $B=-32i\,e_z$ and
erasing the pair of $0$ gives $B^-=0$. Thus
$g'_{-1}=D'_{-1,0}=32^2=1024$. The donor at $0$ immediately
helps a growing row. This conclusion does not require us to
decide whether row $1$ continues to receive as much as it sends.

#### 1.16.5. Many recipients with many donors

Suppose the unforced coast from $a$ has a finite endpoint $H$.
Fix $0\le b<H$, $v=u(b)$ and $M\ge1$. Use the signed
test of §1.16.3. Suppose
$$
               Y\rho\ \text{is integrable on }[b,H).
$$
A sufficient condition using just the totals of §1.16.2
is integrability of $Y\Theta$, since $0\le\rho\le\Theta$.
For every sufficiently large integer $N$ there is then one
attained $s\ge b$ in $[H-1/(2N),H-1/N^2)$ with **more than
$N$ growing keys** $q$ of length at most $N$, each with
**more than $N$ helpers** $k$ satisfying
$$
       w_k(s)<0,\qquad x_k(s)>M\sqrt N\,|v_k|.
$$
Count signed keys. Each such helper grew at some time in
$[b,s)$ and is shrinking at $s$. The helpers may differ from
one recipient to the next. We choose the date afresh, without
requiring it to be the date of §1.15.6.

**First fix a recipient.** At the current state take the test
of §1.15.9 with $L=4$ and add one condition,
$$
         64N(C_q+M^2 U_q)<\lambda_q g_q,\qquad 2r_q<w_q .
$$
The first inequality gives growth. For any list of at most
$N$ possible helpers, the sum of $|D_{qk}(u)|$ on the list
and all keys with $x_k\le M\sqrt N\,|v_k|$ is less than $w_q$.
But the second inequality makes the signed sum over donors
greater than $w_q$ by §1.16.3. A donor outside both exclusions
therefore helps $q$. This proves the count for each passing
recipient. Earlier growth follows
from the increase in $x_k^2$ as in §1.15.5.

#### 1.16.6. A test on a finite band

We want many recipients to pass at once. Work with the part
of the squared slope up to length $N$ and its rate,
$$
 Y_N=\sum_{|q|\le N}\lambda_q x_q^2,\qquad
 \beta_N=\sum_{|q|\le N}\lambda_q g_q=\tfrac12Y_N'.
$$
Set $E_0=E(a)$, $Z=W_1(v)$ and
$\Gamma=E_0+64(E_0+M^2 Z^2)$. We claim it suffices to have
$$
                  \beta_N>\Gamma N Y+2N^2\rho .
$$
Indeed suppose at most $N$ keys in the band pass both
inequalities of §1.16.5. They contribute at most $NE_0Y$
by §1.13.9. On keys failing the first inequality sum its
left side to get at most $64N(E_0+M^2Z^2)Y$. Each remaining
key is growing but fails the second inequality. Hence
$$
         \lambda_q g_q\le\lambda_q w_q\le2N^2(r_q)_+ .
$$
Sum to obtain the contradiction. The restriction to a band
is what lets us charge at most $2N^2$ per unit in $\rho$.

**How much lies in the band?** At an instant when $P>D$,
Cauchy–Schwarz and §1.15.3 give
$$
 D<P\le\sqrt Y\Big(\sum_q\lambda_q|B_q|^2\Big)^{1/2}
      \le4W_0\sqrt{YD},\qquad
 D\le16 W_0^2Y\le2496 Y^{3/2}\sqrt D .
$$
Thus
$D\le(2496Y)^2Y$. Since $N^2(Y-Y_N)\le D$, whenever
$0<N$ and $Y\le N/16384$ at such an instant,
$$
                            Y_N\ge Y/2 .
$$

#### 1.16.7. A rise inside the band

Keep the same window as §1.16.5. For every sufficiently
large $N$ we can find $r\le t$ in it, both after $b$, with
$$
 \begin{aligned}
        Y_N(r)&\le N/131072,\qquad Y_N(t)\ge N/65536,\\
        N/131072&\le Y(s)<N/16384\qquad(r\le s\le t).
 \end{aligned}
$$

At the right endpoint of the window $Y>N/16384$ by §1.13.7.
Earlier in the window $Y<N/131072$ somewhere. Otherwise
the integral of $Y$ there would be at least $1/(4\cdot131072)$,
since the width is at least $1/(4N)$. But $2\int Y$ is
the drop of $E$ and tends to zero on these late intervals.

After this low visit stop at the first time $z$ with
$Y=N/16384$. Take $r$ to be the last visit to $N/131072$
before $z$. Then $Y_N(r)\le Y(r)$. Between $r$ and $z$
take the last visit $d$ to $N/32768$. All three dates
exist by continuity.

Since $Y(z)>Y(d)$ there is a $t\in[d,z)$ with $P>D$ by
the right derivative test of §1.13.8. At that instant
$$
                 N/32768\le Y(t)<N/16384 .
$$
Now §1.16.6 gives the required lower bound for $Y_N(t)$.

We used a rise of the full slope to locate the endpoint $t$.
The rise of $Y_N$ from $r$ to $t$ will supply the instant
for the donor test. The two rates need never be compared at
that instant.

#### 1.16.8. The price of avoiding direct help

Fix $A>0$ and any integrable real function $f$ on $[b,H)$.
For every sufficiently large $N$, somewhere on the interval
$[r,t]$ of §1.16.7,
$$
                      \beta_N>A N Y+N f .
$$
Otherwise integrate, using $2\beta_N=Y_N'$ and $E'=-2Y$,
$$
 \frac{N}{131072}\le Y_N(t)-Y_N(r)
       \le AN\big(E(r)-E(t)\big)+2N\int_r^t f(s)\,ds .
$$
Divide by $N$. The right side tends to zero. Nothing has
been evaluated at $H$.

Take $A=1+\Gamma+262144K$ with $K\ge0$ and replace $f$
by $262144f$. At the resulting instant $s$, either the
conclusion about many recipients and donors in §1.16.5
holds or
$$
                     Y(s)\rho(s)>K Y(s)+f(s).
$$
Indeed if this strict inequality fails, the lower bound
$Y\ge N/131072$ gives
$2N^2\rho\le262144N(KY+f)$, and §1.16.6 applies.
Take $K=0$ and $f=Y\rho$ to prove §1.16.5. We can
also take $f=Y\Theta$ since $\rho\le\Theta$.

If no donor helps any growing row on $[b,H)$, the second
alternative must hold for every proposed $K,f$ at some
instant in each sufficiently late window. Thus $\rho$ must
exceed every fixed bound and $Y\rho$ admits no integrable
upper bound. Both conclusions also hold with $\mathcal C$
in place of $\rho$, by §1.16.3.

In §1.16.1 the middle row received as much as it sent, yet
§1.16.4 found a new recipient outside the three rows.
Can the flow sustain the required simultaneous transfers
while keeping every growing row out of direct reach of
every donor?

### 1.17. Must the recipient be empty?

#### 1.17.1. Two rates with the same loss

A row can have zero gain while its velocity is changing.
Can we still use the erasure in §1.16.4 to tell whether a
donor will help it? We first give a test that works with
some motion left in the row. Then we give the observer
that row's entire future.

On an unforced coast fix $q\ne0$ and $k\ne0$ with $q\ne\pm k$.
Put $v=u_q$, $\lambda=|q|^2$ and $d=v'=B-\lambda v$.
Here $B=B(u,u)_q$. Write $P$ for erasure of the pair of $k$,
$B^-=B(Pu,Pu)_q$ and $C=B-B^-$. Use the real pairing
$[v,y]=\operatorname{Re}\langle v,y\rangle$. The two readings are
$$
       g=g_q=[v,d],\qquad D=D_{qk}(u)=[v,C].
$$
Erase afresh at each date. In particular
$$
 (B^-)'=B(Pu',Pu)_q+B(Pu,Pu')_q .
$$
We retain the derivative of the original motion. Starting
a coast at $Pu$ would generally give a different derivative.
The retained row calculation of §1.11.5 applies at each
attained date, also with $P$ the identity.

Differentiate both readings from the right. Substituting
$d'=B'-\lambda d$ in the first and $v'=B-\lambda v$ in
the second gives
$$
 \begin{aligned}
 g'+\lambda g &= |d|^2+[v,B'] =: U,\\
 D'+\lambda D &= [B,C]+[v,C'] =: V .
 \end{aligned}
$$
At an empty row both terms involving a changing input vanish.
At an occupied row they need not vanish even if $g=D=0$.

#### 1.17.2. How much motion can remain?

Let $\Delta=|B|^2-|B^-|^2$. Expanding the squares in §1.17.1
gives
$$
 \begin{aligned}
 U &=\Delta+|B^--\lambda v|^2-2\lambda D+[v,B'],\\
 2V&=\Delta+|C|^2+2[v,C'] .
 \end{aligned}
$$

**At balance.** Suppose $w_k<0$ and $g=D=0$ at launch.
If $U,V>0$ there, then at every sufficiently small positive
time $q$ grows and $k$ is a donor helping it. Indeed the
two right derivatives are positive and $w_k$ is continuous.
By Cauchy–Schwarz it suffices that
$$
                |v|\,|B'|<\Delta,\qquad
               2|v|\,|C'|<\Delta .
$$
At $v=0$ both conditions reduce to the one in §1.16.4.
The comparison for $v\ne0$ depends on how fast each input
changes.

**Starting below balance.** Let $T>0$ be attained and suppose
$U\ge m$ and $V\ge n$ on $[0,T)$. Put
$L=(e^{\lambda T}-1)/\lambda$. Then
$$
 \begin{aligned}
 e^{\lambda T}g(T)&\ge g(0)+mL,\\
 e^{\lambda T}D(T)&\ge D(0)+nL .
 \end{aligned}
$$
For instance $e^{\lambda t}g(t)-m(e^{\lambda t}-1)/\lambda$
is continuous with nonnegative right derivative before $T$,
hence nondecreasing. The second comparison is the same.
Even if both readings start negative, positive right sides
and $w_k(T)<0$ certify direct help at $T$.

#### 1.17.3. A row moving at zero gain

How much can the sign of $\Delta$ alone tell us? In §1.14.2
choose only $a_{-1}=a_1=1$ in the shear. It is $2e_x\cos y$
at launch. Its two coefficients decay as $e^{-t}$ and
the vertical rows obey
$$
 c_j'=-(1+j^2)c_j-i e^{-t}(c_{j-1}+c_{j+1}).
$$
Take **row 0** as the recipient. Its key is $(1,0,0)$.
Test the pair of row $-1$. For any $\alpha>0$ start with
$$
 \begin{array}{c|rrrrr}
 j & -2 & -1 & 0 & 1 & 2 \\ \hline
 c_j/\alpha & 7+2i & -2 & 1 & -2+i & -7-8i .
 \end{array}
$$
Allow any finite set of further vertical rows outside these
five. Include conjugates throughout. All these coasts are
global. At row 0 the two vertical inputs are
$$
 B=\alpha(1+4i),\quad B^-=\alpha(1+2i),\quad
 \Delta=12\alpha^2 .
$$
The velocity starts at $\alpha$ and moves in the direction
$4i\alpha$. The part lost by erasure is $2i\alpha$. Thus
$g(0)=D(0)=0$. The neighbours have
$$
 w_{-1}(0)=-4\alpha^2,\qquad w_1(0)=22\alpha^2 .
$$
To go one step further, the derivatives at $-1$ and $1$ are
$\alpha(6-8i)$ and $\alpha(-4+4i)$. Hence
$c_0''(0)=\alpha(-5-10i)$ and
$$
 g'(0)=|c_0'(0)|^2+[c_0(0),c_0''(0)]=11\alpha^2 .
$$
The recipient starts growing. Is any donor helping it?

#### 1.17.4. Turn just the outer two rows

At every date the vertical field still has only a vertical
component and is independent of $z$. The shear has zero
nonlinear work. Only the vertical neighbours $-1,1$ can
supply a donor helping row 0. Indeed its input uses just
those two rows and the shear. This argument continues to
apply when infinitely many vertical rows are occupied.

By §1.17.3 and continuity, for all sufficiently small positive
times the left neighbour gives up work and the right one
receives it. Some donor helps row 0 **if and only if**
$$
 D(t)=\operatorname{Re}\big(\overline{c_0(t)}
                   (-i e^{-t}c_{-1}(t))\big)>0 .
$$
At launch the two factors give $D'(0)=8\alpha^2-8\alpha^2=0$.
The left neighbour is giving something up all the while.

Set $c_{-3}=\alpha z$, $c_3=-\alpha z$ at launch and leave
the other outer rows empty. Differentiating the row equation
once gives $c_{-1}''(0)=\alpha(-18+59i-z)$. Thus
$$
 \begin{aligned}
 D''(0)/\alpha^2
 &=\operatorname{Re}\big((-5+10i)2i
          +2(-4i)(-8-8i)+75+32i+iz\big)\\
 &=-9-\operatorname{Im}z .
 \end{aligned}
$$
Move $z$ on the circle $|z|=15$. At $12-9i$ this derivative
vanishes. On the side with imaginary part below $-9$ the
donor helps immediately. On the other side no donor helps
this growing row at any sufficiently small positive time.
The initial magnitude at every key is fixed. How much can
the recipient itself tell us about the turn?

#### 1.17.5. What the recipient cannot see

**The entire velocity at row 0 is unchanged.** More generally,
two launches in the same shear of §1.17.3 have this property
whenever their sums $c_j+c_{-j}$ agree at launch for every $j$.
The indices $j,-j$ here both have first coordinate 1. They
are reflections, each with its own conjugate.

Subtract the two families of vertical coefficients in §1.17.3.
Their difference $z_j$ obeys the same equation. Reflection
exchanges the two neighbours, so $y_j=z_j+z_{-j}$ satisfies
$$
 y_j'=-(1+j^2)y_j-i e^{-t}(y_{j-1}+y_{j+1}).
$$
The common shear is essential here. It gives both launches
the same coefficient $-i e^{-t}$ at either neighbour.

All $y_j$ start at zero. On each $[0,T]$ the two coasts have
bounded norms and hence uniformly bounded coefficients.
Use §1.7.6 with $\sigma'=2e^{-t}$ and $B=0$. Every $y_j$
vanishes. The argument works for any two families bounded
on compact intervals and obeying this row equation.
At the centre reflection counts the same row twice, so
$2z_0=y_0=0$.
This proves equality at every date, without inferring a
future from agreement of derivatives at launch.

#### 1.17.6. Change just the next derivative

Write $D^{(m)}(0)$ for the successive right derivatives of
the effect in §1.17.4, with order zero the effect itself.
For $m\ge2$ add $w$ to $c_{-(m+1)}$ at launch and subtract
$w$ from $c_{m+1}$. The recipient keeps its entire velocity
by §1.17.5. The effects need not agree.

**The first possible change.** All orders below $m$ are
unchanged. At order $m$ the change is exactly
$$
          \operatorname{Re}\big(\overline{c_0(0)}
                                    (-i)^{m+1}w\big).
$$
Indeed each differentiation of the row equation can move at
most one index. More explicitly, write $L_j^\mu=e^{\mu t}c_j$.
Then
$$
 (L_j^\mu)'=(\mu-1-j^2)L_j^\mu
             -i(L_{j-1}^{\mu-1}+L_{j+1}^{\mu-1}) .
$$
Iteration gives continuous derivatives of every finite
order, taken from the right at launch. In the product
$\overline{L_0^{-1}}(-i L_{-1}^0)$ the first factor needs
at least $m+1$ steps to see either edit. The second needs
$m$ steps to see the left edit. At this order every
derivative must land on the second factor and every step
must go left. This gives $(-i)^m w$ in that row and the
stated change after multiplication.

For $c_0(0)\ne0$ write $Q=\overline{c_0(0)}(-i)^{m+1}$.
A real change $\delta$ costs at least $|\delta|/|c_0(0)|$
in $|w|$, attained at $w=\delta/Q$. The coefficient still
present in the recipient is what makes this choice possible.

#### 1.17.7. Hold every initial magnitude fixed

Fix $\alpha>0$ in §1.17.3. Choose any finite $n\ge2$.
We will keep the recipient's velocity for all time and
every initial coefficient length fixed while the first
$n$ readings $D(0),\ldots,D^{(n-1)}(0)$ vanish and
$D^{(n)}(0)$ runs continuously through $[-1,1]$.

Start with the five rows. In order $m=2,\ldots,n-1$, use
§1.17.6 to cancel the current value of $D^{(m)}(0)$.
Each choice survives all later choices. The same procedure
can prescribe any finite list starting at order two.
The resulting profile occupies only $|j|\le n$.

Let $b$ be its value of $D^{(n)}(0)$, put $R=|b|+1$ and
use $Q$ from §1.17.6 with $m=n$. For $-1\le r\le1$ make
the last edit at $-(n+1),n+1$ with
$$
           w(r)=\frac{r-b+i\sqrt{R^2-(r-b)^2}}{Q}.
$$
These two rows were empty. Their new lengths are both
$R/\alpha$ for every $r$. The change in the derivative is
$r-b$, giving $D^{(n)}(0)=r$ as required.

For $r\ne0$ that derivative keeps its sign for a short time.
Each lower derivative starts at zero, so successively each
has the same strict sign for sufficiently small positive
times. Thus while row 0 grows, **some donor helps it for
$r>0$ and no donor helps it for $r<0$**. The interval can
depend on $r$. At zero we have one more vanishing derivative.
We have made no choice of the subsequent sign there.

#### 1.17.8. The cost of choosing a sign

A fixed change in §1.17.6 becomes expensive as the recipient
empties. Does changing the answer in §1.17.7 require large
coefficients elsewhere?

Fix $n\ge2$, any nonnegative weights $h_j$ and $\varepsilon>0$.
We can arrange the two answers with
$$
       0<|c_0(0)|<\varepsilon,\qquad
       \sum_j h_j |c_j(0)|<\varepsilon
$$
throughout the family. Here we count one representative
of each vertical pair. The horizontal shear stays fixed.

Take the family in §1.17.7 with $\alpha=1$. Call the
weighted sum $M$. It is finite and independent of $r$.
Multiply the entire vertical launch by
$s=\varepsilon/(M+2)$. This gives both inequalities.
The row equation is linear in the vertical coefficients,
so every derivative of either factor in §1.17.6 at launch
scales by $s$. Hence the first $n$ readings still vanish
and the next is $s^2r$. The five inner rows now have
$\alpha=s$. Their signs in §1.17.3 persist and the reflected
edits still leave the recipient's history unchanged across
the family.

Thus smallness of the whole vertical field can coexist with
either answer. In this experiment the gap $\Delta=12s^2$
shrinks too. This is why taking $s$ small does not recover
the conclusion for an empty recipient in §1.16.4.

#### 1.17.9. Can one donor keep changing sides?

So far we have compared the openings of different coasts.
Ask a question repeatedly **during one coast**. Is any
donor helping row 0 now?

**Common dates.** Choose the number $N\ge1$ of observations.
We can choose a reference launch supported on $|j|\le N+2$ and a
time $T>0$. Now specify how little each initial coefficient
may move, $\eta>0$, and how early to look, $\delta>0$.
There are dates
$$
             0<t_1<\cdots<t_N<\min(\delta,T)
$$
at which **every list of $N$ yes or no answers** occurs.
For each list we choose one launch. There are no further
interventions. All these launches satisfy the following.

- Each vertical coefficient starts within $\eta$ of its
  reference value, with exactly the same length.
- At every date $t\ge0$, row 0 has precisely the velocity it
  has in the five-row launch of §1.17.3 with $\alpha=1$.
  It grows on $(0,T]$.
- Throughout $[0,T]$ we have
  $w_{-1}<-2$, $w_1>11$ and $\Delta>6$.
- At a yes the left neighbour helps. At a no it hinders.
  By §1.17.4 no other donor can help this row.

**Prepare the reference.** Start with those five rows.
In order $m=2,\ldots,N+1$ use §1.17.7 with $n=m$ and
$r=0$ at each new pair of reflected indices $-(m+1),m+1$.
The effect vanishes through order $N+1$. Each such pair
has opposite coefficients, and
$$
                 z_m=(-i)^{m+1}c_{-(m+1)}(0)
$$
has positive imaginary part since $R>|b|$ at that step.
By §1.17.3 and continuity choose $0<T<1$ giving the stated
growth and the three strict inequalities for this reference.

#### 1.17.10. Choose the last date first

Use the prepared pairs in reverse order, starting at
$m=N+1$. At each step the effect still vanishes through
order $m$. Write $z_m=x+iy$. Move it along its circle to
$$
           x+s+i\sqrt{y^2-2xs-s^2}.
$$
Keep the reflected coefficient opposite. Since $y>0$,
either sign of $s$ is available arbitrarily close to the
current launch. By §1.17.6 the effect now has derivative
$s$ at order $m$, with all lower orders zero. It has the
sign of $s$ at all sufficiently small positive times.

**What survives a small turn?** The central velocity and
hence its gain stay fixed. For a change $w,-w$ at a single
pair the new vertical coefficients have the form
$c_j(t)+w e_j(t)$. Here $e$ starts with $1,-1$ there and
zero elsewhere in the vertical field, with the same shear.
The difference from this formula solves the row equation
with zero initial data. All three families are bounded on
$[0,T]$. Apply §1.7.6 to their difference with $\sigma'=2e^{-t}$
and $B=0$.

Thus the neighbouring work rates and $\Delta$ are jointly
continuous in time and the turn. For the gap use
$B=-ie^{-t}(c_{-1}+c_1)$ and $B^-=-ie^{-t}c_1$ at every
date. By compactness the three strict inequalities persist
on $[0,T]$ for sufficiently small turns. We can also keep
the coefficient tolerance and all strict signs at dates
already chosen.

**Add one earlier date.** For each list already obtained
make both choices of sign, preserving its later readings.
There are only finitely many resulting launches. Choose
one positive date early enough for all their new signs,
earlier than $\min(\delta,T)$ and every previous date.
This doubles the lists on the same dates. Finishing with
$m=2$ proves §1.17.9.

#### 1.17.11. What must change when help is lost?

Take alternating answers in §1.17.9. Between each two
successive readings there is a date with $D=0$, by
continuity. The recipient is occupied since $g>0$.
Its left neighbour is giving up work. Erasing its pair
still shortens the nonlinear input to row 0. Yet at that
date no donor helps this growing row.

**A necessary condition on any coast.** Return to the
notation of §1.17.1. If $D(t_1)>0$ and $D(t_2)<0$ at
attained dates $t_1<t_2$, then somewhere strictly between
them
$$
        D=0,\qquad
        2[v,C']\le -\Delta-|C|^2 .
$$
Indeed take the last zero on $[t_1,t_2]$. It exists by
continuity. All sufficiently short right differences
there are negative, so $D'\le0$. At this zero
§1.17.1 and §1.17.2 give
$$
       2D'=2V=\Delta+|C|^2+2[v,C'] .
$$
This proves the inequality. In §1.17.9 each passage from
yes to no therefore contains a zero with $[v,C']<-3$.
The turn can be arbitrarily small. The change of the
input along the resulting coast must still have this
much projection against the velocity already there.

The number of observations was finite and chosen first.
The reference magnitudes and $T$ may depend on that
number. Keep the central history in §1.17.9 and impose
a common upper bound on
$$
                      \sum_j (1+j^2)^{5/2}|c_j(0)|.
$$
Can the number of passages from help to hindrance in one
coast still be arbitrarily large?

### 1.18. A decision without its direction

#### 1.18.1. What would a third coast have to do?

Suppose two coasts give the same readings at launch.
In one the donor begins to help, in the other to hinder.
Could the donor in a third coast stay at balance? We give
observations that exclude the third coast
while admitting both of the first two. There will even be a
common interval on which help once lost cannot return.

Use the shear of §1.17.3. Write $c_j$ for launch values and
$v(t)=c_0(t)$. Follow the effect of the left pair,
$$
        D(t)=[v(t),-i e^{-t}c_{-1}(t)] .
$$
Take any coast in this shear with a positive attained time.
Observe
$$
 \begin{aligned}
    v(0)&=1, &v'(0)&=4i, &v''(0)&=-5-10i,\\
    D(0)&=0, &w_{-1}(0)&\le-4, &\Delta(0)&\ge0 .
 \end{aligned}
$$
Allow all the vertical rows together the stock
$$
   \sum_j W_j |c_j|\le 20W_2,\qquad W_j=(1+j^2)^{5/2}.
$$
Count each $(1,j,0)$ once. No upper index is prescribed.

**What is already fixed?** The row equation of §1.17.3
gives $c_{-1}+c_1=-4+i$. Differentiate it once at the
centre, using the equations of its two neighbours. This
gives $c_{-2}+c_2=-6i$. The recipient has $g(0)=0$ and
$g'(0)=11$. Its entire velocity history in the five-row
example with $\alpha=1$ would give the same three readings
of $v$. Those three suffice here.

#### 1.18.2. A slope that must fall

Since $D(0)=0$, write $c_{-1}=-a$ with $a$ real. Put
$c_{-2}=x+iy$ and $z=\operatorname{Im}c_{-3}$. Then
$$
       \Delta(0)=8a-a^2,\qquad w_{-1}(0)=-ay .
$$
Thus $a\ge0$ and $ay\ge4$. Since the real part at row 2
is $-x$ and $W_3\ge5W_2$, the stock gives
$$
                        2|x|+5|z|\le20 .
$$
This inequality remains valid however the rest of the
stock is distributed.

**Differentiate the effect.** In §1.17.3 the equation at
row $-1$ gives $c_{-1}'(0)=2a+y-i(x+1)$. Differentiate
once more, substituting the equations at $-2$ and $0$.
The product rule in §1.18.1 gives
$$
 \begin{aligned}
   D'(0)&=4a-1-x,\\
   D''(0)&=-34a+5+10x-8y-z .
 \end{aligned}
$$
The unknown $x$ enters with opposite signs. The following
combination puts its coefficient within the stock bound.
$$
 \begin{aligned}
  2D''(0)+15D'(0)&=5x-2z-5-8a-16y\\
                 &\le45-8a-16y\le-1/4 .
 \end{aligned}
$$
Indeed $5x-2z\le50$, while $(8a+16y)^2\ge512ay\ge2048$
and $8a+16y>0$.

If $D'(0)=0$ then $D''(0)\le-1/8$. Otherwise the first
derivative decides. Either way $D$ has a strict sign at all
sufficiently small positive times in this coast. The left
neighbour is still giving up work by continuity.

**Could another donor help?** If $D'(0)\le0$, then
$x\ge4a-1$. Since $x\le10$, we have $a\le11/4$. Also
$y>0$. Thus the right neighbour has
$$
 w_1(0)=(4-a)(6+y)+x-1
      \ge22-2a+(4-a)y>0 .
$$
By continuity and §1.17.4 no other donor can help at
those early dates. Hence some donor helps just after
launch exactly when $D'(0)>0$. The observations in
§1.18.1 do not include this derivative.

#### 1.18.3. Neither direction is excluded

In §1.17.3 set $\alpha=1$ and keep just five rows.
For $|x|\le15/2$ take
$$
 \begin{array}{c|rrrrr}
 j & -2 & -1 & 0 & 1 & 2 \\ \hline
 c_j & x+2i & -2 & 1 & -2+i & -x-8i .
 \end{array}
$$
The reflected sums are unchanged. By §1.17.5 the velocity
of the recipient is identical for all time in these global
coasts. The outer two magnitudes are at most 8 and 11.
The three inner rows cost at most $W_0+5W_1\le W_2$.
Thus they fit together under the allowance of §1.18.1.

At zero the gap is 12, the effect is zero and the work
rates are $-4$ on the left and $15+x$ on the right.
By §1.18.2,
$$
                     D'(0)=7-x .
$$
At $x=7$ the second derivative is $-9$. Hence for all
sufficiently early positive dates in each coast, some
donor helps the growing recipient exactly when $x<7$.
Indeed the right neighbour is still gaining work, so
§1.17.4 leaves only the left pair.

**Two ways to compare.** Take $x=-15/2$ and $x=15/2$.
At every Fourier key the initial magnitudes agree.
The signs of help differ. Or take $x=7-h$ and $x=7+h$
for any $0<h\le1/2$. Each starting coefficient is now
within $h$ of its value at $x=7$. The first derivatives
of help are $h$ and $-h$.

#### 1.18.4. One interval for all the coasts

Return to the effect $D$ of the marked left pair. There
is a single $\delta>0$ for all coasts in §1.18.1.
For any positive attained time $T$,
$$
   0<s<t<\min(T,\delta),\quad D(s)\le0
      \quad\Longrightarrow\quad D(t)<D(s).
$$

**Bound the rate of change.** Put $M=20W_2$. On an
attained interval $[0,t]$ with $t\le1/4$ let $B$ be the
supremum of all vertical row magnitudes there. It is finite
since the sum of velocity magnitudes is continuous. After
heat decay each row starts with at most $M$ and receives
at most $2Bt$ from its neighbours. Thus $B\le M+B/2$.

Every fixed derivative of $D$ is now bounded uniformly.
Indeed each differentiation uses only finitely many rows,
one step farther out at most, with fixed coefficients and
powers of $e^{-t}$. Each row is bounded by $2M$.
Choose $K>0$ bounding $|2D'''+15D''|$ throughout.
For $\delta=\min(1/4,1/(4K))$, §1.18.2 gives
$$
  2D''(t)+15D'(t)\le-1/4+Kt<0
$$
at the dates in the claim. All derivatives here may be
taken from the right.

**Follow the weighted slope.** The last inequality says
$e^{15t/2}D'(t)$ is strictly decreasing. If it were
nonnegative at $s$, then $D'$ would be positive before
$s$, so $D(s)>D(0)=0$. It must therefore be negative at
$s$ and remain negative afterwards within the interval.
Integrating proves the claim.

#### 1.18.5. Choose the crossing date

Can we shorten this common interval until every coast
keeps its opening sign? In §1.18.3 there is a $T>0$ such
that **every** $t\in(0,T)$ occurs as the sole crossing
in $(0,T)$ for some $6<x<7$. For that coast
$$
 \begin{array}{c|ccc}
       s & 0<s<t & s=t & t<s<T \\ \hline
       D(s) & >0 & 0 & <0 .
 \end{array}
$$
The recipient grows on $(0,T]$. On $[0,T]$ the left work
stays below $-2$, the right work above 11 and the gap
above 6. In particular the donor is still giving up work
as it ceases to help.

**First fix the interval.** Start at $x=7$. Choose
$0<U<\delta$ small enough for the growth and the three
strict margins. By §1.17.10 the change $x-7$ at row $-2$
with its opposite at row 2 leaves the growth unchanged
and preserves the margins throughout $[0,U]$ for all
$x$ sufficiently close to 7. Choose $6<l<7$ so this holds
on $[l,7]$. By §1.18.3 choose $0<T\le U$ so that on
$(0,T)$ the effect is positive for $l$ and negative for 7.

**Now specify the date.** At that $t$ the effect depends
continuously on $x$ by §1.17.10. Choose an intermediate
$x$ making it zero. By §1.18.4 an earlier nonpositive
value would make it strictly negative at $t$. The same
step gives strict negativity after $t$. This proves all
three entries.

#### 1.18.6. Two ways to escape the test

Keep the entire velocity history of the recipient in
§1.18.3. Here are two global coasts with
$$
                 D(0)=D'(0)=D''(0)=0 .
$$
In each case the first nonzero derivative has order three.

**Spend more.** Take $x=7$ in §1.18.3. Add $-9i$ at row
$-3$ and $9i$ at row 3. The two work rates and the gap are
unchanged. In §1.18.2 the term $-z$ now cancels the $-9$
in the second derivative. Row $-3$ alone costs $9W_3>20W_2$.

**Allow erasure to lengthen the input.** Stay within the
original stock allowance. Take just five rows.
$$
 \begin{array}{c|rrrrr}
 j & -2 & -1 & 0 & 1 & 2 \\ \hline
 c_j & -9-\frac{17}8 i & 2 & 1 & -6+i & 9-\frac{31}8 i .
 \end{array}
$$
The outer lengths are at most $37/4$ and $49/5$, and
$|c_1|\le61/10$. With $9W_1\le W_2$ and $50W_0\le W_2$
the sum fits under $20W_2$. Now $a=-2$, so $w_{-1}=-17/4$
but $\Delta=-20$. The formulas for $D'$ and $D''$ in
§1.18.2 again give zero.

Both changes preserve every reflected sum. To check the
third derivatives, differentiate the row equation once
more in the product for $D$ as in §1.17.6. The two values,
in order, are $-67$ and $-507/4$. Thus a test that looks
only for a nonzero derivative through order two misses
both departures.

#### 1.18.7. Can another row always postpone the decision?

Keep any finite allowance $M$ for $\sum_j W_j|c_j|$.
Impose any further conditions on the launch coefficients
that are closed under coordinatewise limits. For each
sequence compute $d_n$ by differentiating the expression
for $D$ at zero $n$ times with the row equations. On every
actual coast these are the right derivatives.

One of the following holds.

- There are $N$ and $\varepsilon>0$ such that for every
  allowed sequence some $n\le N$ has $|d_n|\ge\varepsilon$.
- One allowed sequence has $d_n=0$ for **all** $n$.

**Keep the whole allowance in the limit.** Each coefficient
lies in the closed disk of radius $M/W_j$. In the compact
product of these disks the stock condition is closed,
since it bounds every finite partial sum. Intersect with
the other closed conditions. Each $d_n$ is continuous there
since it uses finitely many coefficients.

If the first possibility fails, for each $N$ the closed
set given by $|d_n|\le1/(N+1)$ for all $n\le N$ is
nonempty. These sets decrease. A point in their intersection
gives the second possibility.

For the coasts of §1.18.1 we have $N=2$ and may take
$\varepsilon=1/68$. If both $|d_1|$ and $|d_2|$ were smaller,
then $2d_2+15d_1>-17/68$, contradicting §1.18.2.

The compactness argument gives a sequence of coefficients
in the second case. It allows infinite support. It gives
no inference from vanishing derivatives to vanishing
effect at positive times. With the same recipient history
and a larger finite allowance, can one launch make every
derivative vanish?

### 1.19. How often can one row change sides?

#### 1.19.1. Count dates in a whole coast

In §1.17.9 the recipient had the same history however
many times the sign changed. What had to grow?

Keep the cosine shear of §1.17.3. Follow the effect
of the left pair on the centre as in §1.18.1,
$$
       D(t)=[c_0(t),-i e^{-t}c_{-1}(t)],\qquad
       [v,w]=\Re(\bar v w).
$$
It is positive for help, negative for hindrance and
zero at balance.

**Claim.** Give each initial vertical row the same finite allowance
$|c_j|\le B$. In particular a bound $B$ on the stock of
§1.18.1 will do. Suppose the real part of $c_0(t)$ agrees
with the five-row example of §1.17.3 at $\alpha=1$ on
some open interval of positive attained dates. Then there
is a number $L(B)$ such that at most $L(B)$ distinct
attained dates have $D(t)=0$. Count launch and include
even a touch that leaves the sign unchanged.

So the largest initial row in §1.17.9 must eventually
exceed any fixed bound as the prescribed number of
alternations grows. Between consecutive opposite signs
there must be a zero. This counts the effect of the
marked pair even if the pair ceases to be a donor.

**What we will use.** One late reading of $|e^t c_0(t)|$
will also work if it clears the margin in §1.19.9.
The bound then depends on $B$ and that margin.
The rest of the history may vary. Both arguments have two ends to look after.

- Near launch, could infinitely many zero dates run down
  to zero? We have right derivatives of all orders there.
  Their Taylor series need not be used.
- Far from launch, what stops the sign from turning
  again and again as the rows die away?

#### 1.19.2. Continue the row computation

We will take coordinatewise limits of launches. Such a
limit need only have $|c_j|\le B$ for every integer $j$.
Construct its rows directly. Write $\lambda_j=1+j^2$,
$h(s)=-i e^{-s}$ and allow a complex clock $s$. Start with
$u_{0,j}(s)=e^{-\lambda_j s}c_j$. Add one interaction at
a time by setting
$$
 u_{m+1,j}(s)=\int_0^s e^{-\lambda_j(s-w)}h(w)
       (u_{m,j-1}(w)+u_{m,j+1}(w))\,dw .
$$
Each term is entire. On the segment to $s$ with
$\Re s\ge0$ both factors outside the sum have modulus
at most one. Induction along this segment gives
$$
 |u_{m,j}(s)|\le B\frac{(2|s|)^m}{m!},\qquad
 |c_j(s)|\le B e^{2|s|},\quad c_j(s)=\sum_{m\ge0}u_{m,j}(s).
$$
The convergence is uniform on bounded parts of the closed
half-plane. For fixed $j$ the derivative of term $m+1$
is $-\lambda_j$ times that term plus $h$ times the two
neighbours at order $m$. Thus the derivative series
converges there too. We have the row equations, including
right derivatives at zero, and holomorphic rows in the
open half-plane.

At any attained date these are the actual rows. On the
compact interval to that date both families are bounded
uniformly in the row index, the series by the estimate
above and the actual flow by its continuous sum of
absolute coefficients. Their difference obeys the same
row equations with zero initial values. The two neighbours
give $\sigma'=2e^{-t}$ in §1.7.6, so the difference vanishes.
Continuing the rows alone makes no claim of attainment.

#### 1.19.3. Put a complex clock on a real reading

For a holomorphic function on the open right half-plane
write $f^\#(s)=\overline{f(\bar s)}$. It is holomorphic
there, as is seen by conjugating the local power series.
Put
$$
 P=c_0^\# h c_{-1},\qquad
 \mathcal D=\tfrac12(P+P^\#).
$$
For $t\ge0$ this gives $D(t)$. In particular the
conjugation in $[c_0,hc_{-1}]$ is taken at the reflected
clock when we leave the axis. By §1.19.2
$$
          |\mathcal D(s)|\le B^2 e^{4|s|}
          \qquad(\Re s\ge0).
$$

**Keep track of the launch too.** Give the box of initial
rows its product topology. On a real interval $[0,T]$,
each term of §1.19.2 is jointly continuous in the launch
and time. Only finitely many initial rows occur in the
term and the integral has continuous integrand and
moving upper limit. The same uniform bound proves joint
continuity of each summed row.

For any fixed $n$, repeated use of the row equations
expresses $D^{(n)}(t)$ by finitely many current rows and
the clock. This gives joint continuity even at $t=0$.
The number of rows grows with $n$. We need to control
that growth to pass from vanishing derivatives at zero
to vanishing effect at positive times.

#### 1.19.4. How far can a derivative reach?

Fix an interval of nonnegative dates on which
$|c_j(t)|\le C$ for every $j$. For **each** $q>0$ and
all sufficiently large $n$, we claim that throughout it
$$
             |D^{(n)}(t)|\le C^2(q n^2)^n .
$$
Write $L_{m,\mu,j}$ for derivative $m$ of $e^{\mu t}c_j(t)$.
The row equations give
$$
 L_{m+1,\mu,j}=(\mu-\lambda_j)L_{m,\mu,j}
          -i(L_{m,\mu-1,j-1}+L_{m,\mu-1,j+1}).
$$
Choose $\beta=\sqrt{q/24}$ first. Take $n$ so large that
$R=\beta n$ satisfies $R^2\ge\max(n+2,e^{2/\beta})$.
For $m\le n$, $\mu\le0$, $m-\mu\le n+1$ we have
$$
         |L_{m,\mu,j}|\le C\big(3(R+|j|)^2\big)^m.
$$
At order zero this follows from the row bound. In the
step to $m+1$, the diagonal multiplier costs at most
$(R+|j|)^2$. Moving one place from $j$ in the order $m$
bound costs at most
$$
       (1+1/R)^{2m}\le e^{2/\beta}\le R^2 .
$$
Thus all three terms fit. The restriction on $m-\mu$
is preserved going down one order to either neighbour.

Put $e^{-t}$ on row zero in the product for $D$. Its
$n$th derivative has $2^n$ terms counting repetitions.
Each uses indices $0,-1$ with derivative orders adding to
$n$. The resulting bound is $C^2(6(R+1)^2)^n$, as required.

#### 1.19.5. Turn launch into a question at infinity

Suppose $D^{(n)}(a)=0$ for all $n\ge0$ at one date $a\ge0$.
By §1.19.2 we can take $C=B e^{2(a+1)}$ in §1.19.4 on
the whole interval $[a,a+1]$.

If $|D^{(n)}|\le A L^n$ there with $A\ge0$, $L>0$, then
for $0\le x\le1$ and $0\le j\le n$,
$$
           |D^{(j)}(a+x)|\le A L^j e^{Lx}.
$$
Start at $j=n$ and descend. The derivative of each
right side is the next right side. Each lower derivative
on the left starts at zero, so integration gives the bound.

**Choose the order after the clock.** Fix any integer
$k\ge0$ and take $q=e^{-(k+2)}$. For large real $r$ put
$$
       n=\lceil r\rceil,\quad x=\frac1{r+1},\quad
       L=n^2,\quad A=C^2 q^n.
$$
Now $n^2x\le n$. Applying §1.19.4 and descending to
$j=0$ gives
$$
   e^{kr}|D(a+1/(r+1))|
     \le C^2 e^{kr-(k+2)n+n}\le C^2 e^{-r}.
$$
The freedom to choose $q$ matters here. At the new
clock $r$ we have decay faster than **every** exponential.
A single fixed constant multiplying $n^2$ in the
derivative estimate would miss this conclusion.

#### 1.19.6. No first motion after infinite-order silence

We adapt a half-plane argument used by Foiaș, Hoang and
Nicolaenko for helicity at late times (§4.2). Our change of
clock sends the date $a$ to infinity. Use it now in the
complex plane.
For $\Re z\ge0$ put
$$
             F(z)=\mathcal D\left(a+\frac1{1+z}\right).
$$
The argument has positive real part and modulus at most
$a+1$. Thus $F$ is continuous and bounded by $C^2$ on
the closed right half-plane and holomorphic inside it.

**Why the half-plane suffices.** Fix a positive integer
$k$. The function $e^{kz}F(z)$ is bounded on the imaginary
axis by $C^2$ and on the positive real ray by §1.19.5
and continuity. It grows at most as $C^2e^{k|z|}$.
The Phragmén–Lindelöf principle in each right quadrant
therefore bounds it throughout the half-plane.

To see the quadrant step, rotate the quadrant so its
bisector is the positive ray. In that coordinate $w$,
multiply by $e^{-\eta w^{3/2}}$ with $\eta>0$.
Here $\Re w^{3/2}\ge |w|^{3/2}\cos(3\pi/8)$.
Apply the maximum principle on larger and larger quarter
disks and let $\eta$ decrease to zero.

The bound so far may depend on $k$. Divide $e^{kz}F(z)$
by $1+\eta z$ and use half-disks instead. The quotient
vanishes at infinity and has modulus at most $C^2$ on
the imaginary axis. Letting $\eta$ decrease to zero gives
$|F(r)|\le C^2e^{-kr}$ for every $r>0$ and every $k$.

Hence $D$ vanishes on $(a,a+1)$. Real analyticity extends
this to all positive dates and continuity includes zero.
On an actual coast this conclusion holds at every
attained date, on either side of the observation.

#### 1.19.7. From one coast to a family

Take a compact set $K$ of launches in the box of
§1.19.1. Suppose each has $D(t)\ne0$ at **some** positive
time. The witness may vary with the launch and may be
outside the interval we are about to inspect.

Fix $T>0$. By §1.19.6, at each point of $K\times[0,T]$
some derivative of $D$ is nonzero, allowing order zero.
By §1.19.3 there is a neighbourhood of the launch and
a relative interval about the date on whose product
that same derivative stays above some positive number
in absolute value.

**Keep a finite cover by such products.** Let $N$ be the
largest order used and $\varepsilon$ the smallest positive
lower bound. Every launch at every date in the interval
has some $n\le N$ with $|D^{(n)}|\ge\varepsilon$.
This gives a finite test for departure from balance.
The bound alone leaves the sign undetermined.

There is more. In a product using order $n$, any one
launch has at most $n$ distinct zero dates in the indicated
interval. Otherwise repeated application of Rolle's theorem
would give a zero of that derivative inside. For $n=0$
the interval already has no zeros. Adding the orders
over the finite cover gives a common bound.

This argument includes zeros at launch and allows
several zeros to approach one another. It gives neither
a minimum distance between them nor a numerical value
for the bound. We still need a reason for every launch
to have a witness and for the late zeros to stop.

#### 1.19.8. Bound all rows after removing the common decay

Write $Z_j(t)=e^t c_j(t)$. Then
$$
 Z_j'=-j^2 Z_j-i e^{-t}(Z_{j-1}+Z_{j+1}).
$$
How much can the wind add after we have taken out
the common heat decay? Each neighbour still comes
with a factor of size $e^{-t}$. Together they give
the clock of §1.7.6,
$$
                  \sigma(t)=2\int_0^t e^{-s}\,ds=2(1-e^{-t}).
$$
It never reaches two. The heat rates left over are
$j^2\ge0$, even at the centre where the rate is zero.

Suppose $|c_j(0)|\le B$ and the rows are uniformly
bounded on each compact time interval. The same
holds for $Z_j$ since $e^t\le e^T$ on $[0,T]$.
For instance the series in §1.19.2 gives the rough
bound $B e^{3T}$ there. Apply §1.7.6 to get
$$
 |Z_j(t)|\le B e^{2(1-e^{-t})}\le M=e^2 B .
$$
This bound is independent of $T$. At the centre
the equation now gives $|Z_0'|\le 2Me^{-t}$. This
will let us use a reading at one date to constrain
other dates.

#### 1.19.9. One reading of the recipient

Fix $\delta>0$. A sufficient observation is
$$
   |Z_0(s)|^2-4M^2e^{-s}\ \ge\ \delta
$$
at any one attained date $s$. With a common $B$ and
$\delta$ we shall bound the number of zero dates for
all such coasts together. We do not have to fix $s$.

**Which other dates does this constrain?** Write
$Y(t)=|Z_0(t)|^2$. By §1.19.8 we have
$|Y'(t)|\le4M^2e^{-t}$. Integrating between $s$ and $t$
in either order gives
$$
  Y(s)-4M^2e^{-s}\le Y(t)+4M^2e^{-t}.
$$
In particular the launch belongs to the family
$$
 K=\{c:\ |c_j|\le B\ \text{for all }j,\quad
       Y(t)+4M^2e^{-t}\ge\delta\ \text{for all }t\ge0\}.
$$
Here $Y$ uses the rows of §1.19.2. For each fixed $t$
the inequality defines a closed subset of the compact
box by §1.19.3. Their intersection $K$ is compact.
This is why we keep an inequality at every date after
using just one observation. A sequence of observation
dates could itself escape to infinity.

**What does the test detect?** The integrated bound on
$Z_0'$ makes $Z_0(t)$ Cauchy at infinity. Write $\ell$
for its limit. Letting either clock tend to infinity in
the comparison gives
$$
       Y(s)-4M^2e^{-s}\le |\ell|^2\le Y(t)+4M^2e^{-t}.
$$
Inside the box, membership in $K$ is equivalent to
$|\ell|^2\ge\delta$. Every smaller positive margin passes
at all sufficiently late dates. Thus on the continued
rows some positive margin passes exactly when $\ell\ne0$.

#### 1.19.10. Why the marked effect must turn negative

The central row occurs in the equation for the left
row. To see what this does to its effect on the
centre, put
$$
 W=-i e^{2t}c_{-1},\quad W'=-(Z_0+Z_{-2}),\quad
 F=e^{4t}D=[Z_0,W].
$$
Differentiation exposes a term of fixed sign,
$$
 F'=[Z_0',W]-[Z_0,Z_{-2}]-|Z_0|^2 .
$$
By §1.19.8, $|W(t)|\le M(1+2t)$. In the equation for
$Z_{-2}$ the diagonal coefficient is $-4$ and the input
has modulus at most $2Me^{-t}$. Thus
$$
 |Z_{-2}(t)|\le Me^{-4t}
       +2M\int_0^t e^{-4(t-s)}e^{-s}\,ds\le Me^{-t}.
$$
Using $|Z_0'|\le2Me^{-t}$ gives
$$
          F'\le (3+4t)e^{-t}M^2-Y(t).
$$

**Add up the errors.** We have $F(0)\le M^2$. The first
term in the last bound integrates to $7M^2$ on the
positive ray. In $K$ the possible shortfall of $Y$
below $\delta$ costs at most another $4M^2$ in total.
Consequently
$$
       e^{4t}D(t)\le12M^2-\delta t .
$$
Every member has $D<0$ after $T=12M^2/\delta$.
This supplies both the witness and the end of the search
in §1.19.7. Take $B>0$, since with $B=0$ the family
is empty. We now have the bound from a single reading.

#### 1.19.11. What the five rows retain

Take precisely the five rows of §1.17.3 at $\alpha=1$.
To put this reference in the preceding argument we need
only one real component. Set
$$
 x_j=\Re\big(i^j(Z_j+Z_{-j})/2\big),\qquad j\ge0 .
$$
Initially $x_0=1$, $x_1=-1/2$, and the rest vanish.
The equations are
$$
 \begin{aligned}
 x_0'&=-2e^{-t}x_1,\\
 x_j'&=-j^2 x_j+e^{-t}(x_{j-1}-x_{j+1})\quad(j\ge1).
 \end{aligned}
$$
In the derivative of $x_0^2+2\sum_{j=1}^n x_j^2$
the interior products cancel. What remains is
$$
      -4\sum_{j=1}^n j^2 x_j^2-4e^{-t}x_n x_{n+1}.
$$
If $|x_j|\le C$ on $[0,t]$, this is at most $C^2/n^2$
by completing the square in $x_n$. Such a bound follows
from §1.19.8. Integrate, keep just rows zero and two
and let $n$ grow. Then
$$
     x_0^2+2x_2^2\le3/2,\qquad x_0-x_2\le3/2 .
$$
The last inequality uses Cauchy–Schwarz with weights
$1,2$. Since $(e^t x_1)'=x_0-x_2$, we get
$e^t x_1\le-1/2+3t/2$. Integrating
$x_0'\ge(1-3t)e^{-2t}$ now gives
$$
       \Re Z_0(t)=x_0(t)\ge
       \tfrac34+\tfrac{1+6t}4e^{-2t}\ge\tfrac34 .
$$

#### 1.19.12. How much history did we use?

Suppose we have the agreement in §1.19.1. On the given
interval the actual rows agree with their continuations
by §1.19.2. The real parts of both central rows are
real analytic on $(0,\infty)$. Equality on the interval
therefore gives equality on that whole ray and by
continuity also at launch. This uses exact agreement,
however short the interval.

It follows from §1.19.11 that $Y(t)\ge9/16$. Thus all
these launches lie in $K$ of §1.19.9 with $\delta=9/16$.
By §1.19.7 and §1.19.10 we have three conclusions with
the constants fixed before choosing the coast.

- Through $T=12M^2/\delta$, some derivative of $D$ of order
  at most $N$, including order zero, has absolute value
  at least $\varepsilon>0$ at each date.
- At every later date the effect of the left pair
  is strictly negative.
- Over the whole coast there are at most $L$ distinct
  zero dates of this effect.

Each assertion about the flow applies at attained dates.
We have proved §1.19.1. In particular no larger finite
stock allowance buys infinite-order balance with this
recipient. The finite list tells us when we have looked
far enough to find a nonzero derivative. Its lower
bound alone gives no direction to the change.

**Keep one test even at late dates.** Choose $N$ and
$\varepsilon$ for $D$ on $[0,T+1]$ by §1.19.7. Switch to
$F=e^{4t}D$. If the first
$N+1$ derivatives of $F$, starting with order zero,
all have size below $\varepsilon/5^N$, then
$$
  D^{(j)}=e^{-4t}(\partial_t-4)^j F
$$
has size below $\varepsilon$ for every $j\le N$ by
the binomial formula. After $T+1$, the estimate of §1.19.10
gives $F\le-\delta$. The smaller of the two positive margins works
at all dates. This is a test of the rescaled quantity.
Multiplying a small measurement by $e^{4t}$ also
multiplies any error in it.

#### 1.19.13. Keep the stock and let the recipient shrink

Could we have used just the stock? Give all the initial
vertical rows together **any** positive allowance $B$
in the weighted sum of §1.18.1. Choose a length $n$ and
a time $\rho>0$.

There are $n$ increasing dates in $(0,\rho)$ at which
every list of $n$ strict signs of $D$ occurs under this
allowance. For that length the recipient can have one
and the same history across all the lists. The work of the left row
is negative throughout the observation interval.

**Change the size of the vertical motion alone.** In
§1.17.9 take the common dates before $\rho$ and one
launch for each list. Let $A$ bound the stocks of these
finitely many finite profiles. Choose
$$
            0<s<\min(\rho,B/(1+A)).
$$
Multiply all vertical launch coefficients by $s$, keeping
the cosine wind fixed. The row equations are linear in
the vertical coefficients. By uniqueness the vertical
rows at every later date are multiplied by $s$ as well.

The stock is multiplied by $s$. The work of the left
row and its effect on row zero are both multiplied by
$s^2$. This preserves the strict signs. The recipient
has $s$ times the five-row history. Its rescaled centre
still has a nonzero limit by §1.19.11.

Taking alternating lists gives arbitrarily many
crossings. What we let change with the length was
the size of the recipient. Having a nonzero limit for
each coast is weaker than having a common lower bound
on its magnitude.

#### 1.19.14. Can a moving recipient have zero limit?

Use only launch rows $-1,0,1$. First leave the left row
empty. Let $A$ and $B$ be the limiting rescaled centres
for the two launches with $(c_0,c_1)=(1,0),(0,1)$
respectively. The limits exist by §1.19.9. The vertical
equations admit complex superposition, with conjugates
included at the opposite keys. Thus the limit starting
from $(a,b)$ is $aA+bB$.

Make this limit zero. Now add $w$ at row $-1$ and
subtract $w$ at row $1$. The two changes are opposite
under reflection, so the whole central history stays
fixed by §1.17.5. Try both signs of the edit.

- If $B\ne0$, use $(a,b)=(1,-A/B)$. Taking $w=i$ or
  $w=-i$ gives $D(0)=1$ or $-1$.
- If $B=0$, use $(a,b)=(0,1)$. Then $c_0'(0)=-i$.
  Taking $w=1$ or $w=-1$ gives $D(0)=0$ and
  $D'(0)=\Re(\overline{-i}(-iw))=1$ or $-1$.

In either case these two global coasts have the same
recipient, nonzero at all sufficiently small positive
dates, and opposite strict effects there. Both have
$\ell=0$. The sign we have changed is the effect of the
marked pair. We have imposed no work condition on it.

At zero limit no reading can pass the test of §1.19.9.
Can the marked effect stay **identically** zero while
the recipient moves? By §1.19.6 it would suffice to
achieve balance to every order at just one date.

#### 1.19.15. Five observations on three launch rows

We can settle this for every launch supported on
$-1,0,1$. Allow arbitrary complex entries there and set
$$
 a=c_0,\qquad b=-i(c_{-1}+c_1),\qquad w=-i c_{-1}.
$$
Here $a$ is the recipient's initial velocity, $b$ its
total vertical input from the two neighbours and $w$
the part from the left. Only $a,b$ enter the central
history by §1.17.5. What can we recover by observing
$D$ alone?

**Keep every row created after launch.** To compute
$d_n=D^{(n)}(0)$, use the recurrence of §1.19.4 with
$L_{0,\mu,j}=c_j$ at zero. In the product rule this gives
$$
 d_n=\sum_{k=0}^n \binom{n}{k}
      [L_{k,-1,0},-iL_{n-k,0,-1}] .
$$
Only the order-zero entries outside the three launch
rows are set to zero. Substitution gives
$$
\begin{pmatrix}d_0\\d_1\\d_2\\d_3\\d_4\end{pmatrix}
=
\begin{pmatrix}
0&0&1&0&0\\
-1&0&-4&0&1\\
8&-3&13&0&-10\\
-39&44&-14&-3&70\\
64&-396&-288&68&-360
\end{pmatrix}
\begin{pmatrix}|a|^2\\{[a,b]}\\{[a,w]}\\|b|^2\\{[b,w]}\end{pmatrix}.
$$
For example the first two entries are $[a,w]$ and
$[b,w]-4[a,w]-|a|^2$. The final term in the second
entry comes from the centre acting back on the left.

Elimination gives a unique value for each of the five
real products. A common phase of $a,b,w$ is
invisible to these observations.

#### 1.19.16. When the first four readings vanish

Combine the equations in §1.19.15 to remove every
term containing $w$. This gives
$$
 \begin{aligned}
  6648d_0+4780d_1+1276d_2&+150d_3+7d_4\\
       &=26(|a|^2+|b|^2).
 \end{aligned}
$$
Every weight on the left is positive. At least one
reading is therefore at least
$26(|a|^2+|b|^2)/12861$.

If $a=b=0$, the two outer launch entries are opposite
and the central history is zero by §1.17.5. Thus if
the recipient moves at **any** date, at least one of
the five readings is strictly positive. In particular
the effect cannot stay identically zero. This holds
also for the zero limits of §1.19.14. A positive
derivative somewhere in the list does not say which
sign of the effect occurs first.

**Can we stop one order earlier?** Take
$$
       a=1,\qquad b=-2/3+i/3,\qquad w=3i .
$$
Then $[a,b]=-2/3$, $[a,w]=0$, $|b|^2=5/9$ and
$[b,w]=1$. The five readings are
$$
                 0,\quad 0,\quad 0,\quad 0,\quad 52/9 .
$$
The first four agree with complete silence.

What if the initial centre and its total input are
known to lie on a single real line in the complex plane?

#### 1.19.17. How large could the centre have been?

Keep the first four readings $d_0,\ldots,d_3$ of
§1.19.15 fixed. Compare two proposed launches and
write $h$ for the change in $|a|^2$. Subtracting the
four equations shows that the changes in the products
must be exactly
$$
\begin{array}{c|rrrrr}
 & |a|^2 & [a,b] & [a,w] & |b|^2 & [b,w]\\ \hline
 \text{change} & h & -2h/3 & 0 & 5h/9 & h
\end{array}
$$
The launch that gave four zeros and then $52/9$
in §1.19.16 accounts for **every** possible discrepancy.
The change above is $h$ times its product list.
By linearity in the products it keeps the first four
readings fixed and changes the fifth by $52h/9$.

**Can the new products be realized together?** Think
of $a,b$ as two vectors in the plane. Write
$$
 J=|a|^2|b|^2-[a,b]^2
   =(\Re a\Im b-\Im a\Re b)^2 .
$$
It is zero exactly when the vectors lie on one line
through zero. After the change its value is
$$
 J+h\big(|b+2a/3|^2+|a|^2/9\big)+h^2/9 .
$$
For $h>0$ this is strictly positive. Thus a launch
with $J=0$ has the smallest possible centre square.
Two such launches giving the same readings must have
$h=0$. **Four readings recover all five products**
under this promise. There is no restriction on $w$.
Three readings can fail. The triples $(1,-2/3,0)$
and $(0,1,-1)$ both give $0,-1,10$.

Without the promise, **every** increase $h>0$ is
possible. Write $A,B,C$ for the new $|a|^2,[a,b],|b|^2$.
Choose the new vectors as
$$
       (\sqrt A,0),\qquad (B/\sqrt A,\sqrt{C-B^2/A}).
$$
The second square root is positive. The two equations
for the products with the new $w$ therefore have a
solution for any two right sides. The four readings
place no upper bound on the initial centre square.

#### 1.19.18. The table supplied by one launch

Allow launch rows $|j|\le m$ in the same cosine wind.
How do we test whether the products left undetermined
by a list of readings can actually vary together?

Put $\theta_j=(-i)^{|j|}$ and $r_j(t)=\theta_j c_j(t)$.
Write $r_j$ without a date for its initial value. Form
two lists of complex numbers
$$
 \begin{aligned}
 S_0&=r_0,\quad S_k=r_{-k}+r_k &&(1\le k\le m),\\
 W_k&=r_{-k} &&(1\le k\le m).
 \end{aligned}
$$
They may be chosen freely. The right entry is then
$r_k=S_k-W_k$. Using two real components per column,
form the table of products
$$
                    P=S^{\mathsf T}[S\mid W].
$$
For example its first row gives the products of the
initial centre with all the sums and all the left
entries. Its first square block is symmetric.

**The first $N$ readings are a linear function $H_N P$.**
To see this, rotate the recurrence of §1.19.4 by
$\theta_j$. The coefficient from a neighbour $k$ becomes
$\theta_j(-i)/\theta_k$. It is $+1$ if $|k|>|j|$ and
$-1$ otherwise. All coefficients are real. Reflection
$j\mapsto-j$ interchanges the two neighbour terms,
so a derivative at the centre uses opposite initial
rows with equal weights.

Apply the product rule as in §1.19.15. The first
factor uses only $S$, the second uses $S,W$.
Expanding their real product gives a linear
combination of entries of $P$. This defines $H_N$
on all tables with symmetric first block, including
ones that no launch can supply.

#### 1.19.19. Test the difference of two explanations

Take two launches at width $m$. Write $P,P'$ for
their tables and $d,d'$ for their lists of $N$ readings.
By §1.19.18,
$$
                 d-d'=H_N(P-P').
$$
There is ambiguity about the table exactly when the
kernel contains a **nonzero difference** of the form
$$
 S^{\mathsf T}[S\mid W]-{S'}^{\mathsf T}[S'\mid W'] .
$$
Both lists on each side are free, so any such
difference gives a pair of launches in the same wind.

**A sufficient test.** The displayed difference factors
through four real coordinates. Its rows are combinations
of the two rows of $[S\mid W]$ and the two rows of
$[S'\mid W']$. Every five by five minor vanishes.

Suppose that among tables with symmetric first block
the only element of $\ker H_N$ with all these minors
zero is zero. Then equal readings force equal tables.
In particular they determine $|S_k|^2$ for each $k$.
The test can allow a nonzero kernel. A nonzero table
with vanishing minors would still need to be realized
as a difference to refute recovery.

**What if the readings are close?** Use the largest
absolute entry for each norm. Intersect the unit
sphere of tables with the symmetry and minor
conditions. This is a compact set. Under the test,
$\|H_N U\|$ has a positive lower bound $\eta$ there.
Apply this to $(P-P')/\|P-P'\|$ when the tables
differ. In all cases
$$
                 \eta\|P-P'\|\le\|d-d'\|.
$$
The estimate concerns errors in the derivatives
supplied to us. Estimating them from measurements
at nearby times is a separate question.

#### 1.19.20. Can the same opening have two continuations?

Suppose two launches supply the same table.
Use primes for the second coast. For every pair
of dates $s,t\ge0$ and every row $j$, we claim
$$
          [c_0(s),r_j(t)]=[c'_0(s),r'_j(t)] .
$$
At $s=t$, $j=-1$, multiplication by $e^{-t}$ gives
the entire signed effect $D(t)$. At $j=0$ we can
compare the recipient with itself across dates.

**Carry one real product.** Fix a complex number $e$.
Take its real product with each rotated row and undo
the turn,
$$
                 u_j(t)=\theta_j^{-1}[e,r_j(t)] .
$$
The rotated equations have real coefficients by
§1.19.18, so $u$ satisfies the original row equations.
It is bounded on every compact interval by the
row bound times $|e|$. Do the same on the other
coast using any fixed $e'$.

If the projected rows agree initially, §1.7.6
with $\sigma'=2e^{-t}$ keeps them equal. If only
their reflected sums agree initially, §1.17.5
still gives agreement at the centre. Both arguments
apply to the difference of the projected families.

**Use this twice.** First fix any initial index $k$.
Take $e=r_k$ and $e'=r'_k$. Equality of the tables
gives equality of the projected reflected sums,
including the doubled centre. For $k>0$ use the
sum minus the left entry. Indices beyond the
launch width start at zero. At time $s$ this gives
$$
               [r_k,c_0(s)]=[r'_k,c'_0(s)] .
$$
Now fix $s$ and use $e=c_0(s)$ and $e'=c'_0(s)$.
The last equality holds for every $k$, so this time
all projected rows agree initially. Carrying them to
$t$ proves the claim.

Thus the five observations of §1.19.15 fix all these
comparisons. They need not fix the recipient itself.
For example, reverse every initial vertical row.
The wind stays the same. Every vertical row reverses
at every date by the scaling argument of §1.19.13.
All the products stay fixed.

#### 1.19.21. Compare an empty centre with a unit centre

Can the readings tell whether the initial centre is
zero? Ask this over **all** launches of width at most
$m$ in the fixed wind. If they can, they also determine
the exact size of that centre.

Write $u=(S,W)$ for the list in §1.19.18 and $d(u)=H_N P(u)$.
Choose a complex linear function $L$ of the list.
For the centre take $L(u)=S_0$. Given two launches
$u,v$, put $a=L(u)$, $b=L(v)$, $\delta=|a|^2-|b|^2$ and
$$
       U=\overline a u-\overline b v,\qquad V=a v-b u .
$$
These too are launches. We have $L(U)=\delta$ and
$L(V)=0$. Expand the real products in the two tables.
For example the coefficient of $\overline{u_i}v_j$
inside the real part is $-a\overline b$ in both.
The mixed terms cancel, leaving
$$
            P(U)-P(V)=\delta\bigl(P(u)-P(v)\bigr).
$$
The same identity holds for the readings by linearity.
When $\delta\ne0$, divide both new lists by $\delta$.
Now $L$ gives one and zero, and both differences are
the old differences divided by $\delta$. Thus a failure
to recover $|L|^2$ gives equal readings with one side
empty. The common list of readings may have changed.

**A bound for the whole table.** Fix $L(u)=S_0$.
Suppose some $\eta>0$ satisfies, for all pairs with
$L(u)=1$ and $L(v)=0$,
$$
        \eta\|P(u)-P(v)\|\le\|d(u)-d(v)\|.
$$
Then this holds for **every pair with the same constant**.
For unequal centre sizes the preceding division
rescales both norms by the same positive factor.
For equal nonzero sizes multiply $u$ by $1+t$.
If both centres are zero give the first centre the
value $t$ instead. In either case use the estimate
for $t>0$ and let $t$ decrease to zero. Both sides
are continuous in the lists.

The other entries must be free in the unit comparison.
Division by a small $\delta$ can make them large.

#### 1.19.22. What can a zero tell us without a bound?

The limit in §1.19.21 used an estimate on unequal
readings. If we can only test pairs with **equal**
readings, which zeros suffice to recover the table?

Let $X_j$ run over the entries of $(S,W)$. For every
$i,j$ take in turn
$$
                   L=X_j,\qquad L=X_j+S_i.
$$
Apply the following test to all pairs with $d(u)=d(v)$.
$$
          L(v)=0 \quad\Longrightarrow\quad [S_i(u),L(u)]=0 .
$$
We only ask for the real product to vanish. For example,
when all the $S_i$ vanish, the table contains no information
about the sizes of the $W_j$.

**These tests are equivalent to recovery of the table.**
One direction follows because the product in the test
is an entry or a sum of entries. For the other, suppose
a test passes. On any pair with equal readings,
either the two values of $|L|^2$ agree or the two
values of $[S_i,L]$ agree. Indeed, if the squares
differ, use $U,V$ of §1.19.21. The product vanishes on
$V$ by construction and on $U$ by the test. Its
original difference must vanish since $\delta\ne0$.

First take $X_j=S_i$ and $L=X_j$. The alternatives
coincide, so $|S_i|^2$ agrees. Now suppose some entry
$[S_i,X_j]$ differs. Adding $|S_i|^2$ preserves the
difference. The alternatives for the two tests therefore
give agreement of both $|X_j|^2$ and $|X_j+S_i|^2$.
This is impossible since
$$
   |X_j+S_i|^2-|X_j|^2-|S_i|^2=2[S_i,X_j].
$$
Hence all the products agree, including the comparisons
at two dates in §1.19.20.

#### 1.19.23. Read one component from the difference

Try to hide a unit centre opposite an empty one.
Write $K=P(u)-P(v)$, with $u_0=1$ and $v_0=0$.
Suppose someone proposes $K$ as an explanation of
a failure to distinguish these centres. How do we
tell whether two launches can supply it?

**The first row forces a choice.** We must have
$K_{00}=1$ and $K_{0j}=[1,u_j]=\operatorname{Re}u_j$
for every $j$. Remove that component from the products.
The exact remaining test is to find three real lists
$x,y,z$, all zero at index zero, with
$$
         K_{ij}-K_{0i}K_{0j}=x_i x_j-y_i y_j-z_i z_j .
$$
Indeed $x$ is the imaginary part of $u$, and $y,z$
are the two parts of $v$. Conversely, given $K_{00}=1$
and such lists, set
$$
               u_j=K_{0j}+\mathrm i x_j,\qquad
               v_j=y_j+\mathrm i z_j .
$$
These launches give $K$ entry by entry. Every four
by four minor of the remainder must vanish since it
factors through three real coordinates. The signs in
the displayed test still matter.

Let $\mathcal K$ consist of the tables that pass the
exact test, including $K_{00}=1$. The readings can
miss a difference in centre size exactly when some
$K\in\mathcal K$ satisfies $H_N K=0$, by §1.19.21.

**For stability keep the limits.** Take the closure
$\mathcal D$ of the set of $K/\|K\|$ for
$K\in\mathcal K$. It is compact on the unit sphere.
The uniform estimate for the whole table holds for
some $\eta>0$ exactly when
$$
                       \mathcal D\cap\ker H_N=\varnothing .
$$
Indeed, a positive bound on $\|H_N K\|/\|K\|$ passes
to these limits by continuity. In the other direction
compactness gives a positive lower bound, and
§1.19.21 carries it to every pair. The unit centre
is prescribed before dividing by $\|K\|$.

#### 1.19.24. Why count in eights?

Two more launch rows, one on either side of the centre,
add one sum and one left entry. How many more numbers
does it take to describe a **difference** of two tables?

Let $K$ be such a difference at width $m\ge4$.
Choose four distinct indices $I$ in the first block.
Suppose the square $A=K_{I,I}$ is invertible.
Keep just the four rows in $I$. Write $b_j$ for
the column of four numbers retained at index $j$.

**The four rows give every entry.** Take any row $i$
and any column $j$. Adjoin them to $A$. By symmetry
in the first block the row we adjoin begins with
$b_i^{\mathsf T}$. By §1.19.19,
$$
  0=\det\begin{pmatrix}
       A & b_j\\ b_i^{\mathsf T}&K_{ij}
     \end{pmatrix}
    =\det A\,\bigl(K_{ij}-b_i^{\mathsf T}A^{-1}b_j\bigr).
$$
For the last equality subtract the combination
$b_i^{\mathsf T}A^{-1}$ of the first four rows from
the last row. Thus the missing entry is
$b_i^{\mathsf T}A^{-1}b_j$.

The upper triangle of $A$ gives ten numbers.
Each of the other $2m+1-4$ columns contributes four.
For these chosen indices the list has length
$$
                  10+4(2m+1-4)=8m-2.
$$
Widening the launch adds two columns to this list.
The full table before the rank constraint has a symmetric
block and $m$ further columns. This gives
$(m+1)(m+2)/2+m(m+1)=(m+1)(3m+2)/2$ entries,
the [pentagonal number, A000326](https://oeis.org/A000326) at $m+1$.
At width five we keep 38 of the 51 entries.

What would it take to recover these entries? We have assumed
an invertible square. Even when one exists, the
observations are prescribed derivatives of a single
effect. We cannot ask for the four rows. Compare the
count for generic measurements in §4.3.

#### 1.19.25. Fill in the missing square

Can we recognize **every** difference, including the ones
without an invertible square? Place one more block of rows
under the table of §1.19.18. We now have all the real
products of the list $(S,W)$ with itself. This is the Gram
matrix used in conjugate phase retrieval (§4.3). The
missing square contains the products $[W_i,W_j]$ of
two left entries.

Write a proposed difference as $K=[A\mid B]$, with $A$
now the **whole** symmetric first block. Let $p,q$ count
its positive and negative eigenvalues with multiplicity.
Put $s=\operatorname{rank}K-\operatorname{rank}A$.
Then two launches give $K$ exactly when
$$
                         p+s\le2,\qquad q+s\le2 .
$$

Indeed we may fill the missing square in the difference
by any symmetric $D$ that makes
$$
                   \begin{pmatrix}A&B\\B^{\mathsf T}&D\end{pmatrix}
$$
have at most two eigenvalues of each sign. Each launch
supplies two real squares. Conversely diagonalize the filled
matrix, put the positive squares in the first launch, the
negative ones in the second, and pad with zeros. The lists
are free by §1.19.18.

**Why does each extra direction cost both signs?** In an
orthonormal basis write $A$ as its invertible part $A_0$
and a zero block. Write $B$ in the same rows as $B_0,E$.
Completing the square in the first variables leaves $A_0$
and
$$
 \begin{pmatrix}
    0&E\\ E^{\mathsf T}&D-B_0^{\mathsf T} A_0^{-1}B_0
 \end{pmatrix},\qquad \operatorname{rank}E=s .
$$
Omit the correction if $A=0$. Restrict to $s$ rows
and $s$ columns of $E$ giving an invertible square.
Change coordinates to make that square the identity.
The restricted form is $2x\cdot y+y^{\mathsf T}Cy$.
Replacing $x$ by $x-Cy/2$ leaves $2x\cdot y$, with
$s$ directions of each sign. Invertible substitutions
preserve the maximal dimension on which a form is positive,
and likewise for negative. This proves necessity.

Choose $D$ to cancel the entire lower square after the
subtraction. Reducing $E$ by row and column operations
leaves precisely those $s$ pairs and zeros. We have
attained both minima at once. See §4.3 for Tian's formulas.

#### 1.19.26. How can a difference disappear in the limit?

Put $m=2$ and take, in order, the three sums and the two
left entries. For $s>0$ launch
$$
 u=(1,0,0,0,0),\qquad v=(0,s,is,-1/s,-i/s).
$$
One centre stays at one, the other at zero. Subtract.
$$
 K(s)=P(u)-P(v)=
 \begin{pmatrix}
 1&0&0&0&0\\
 0&-s^2&0&1&0\\
 0&0&-s^2&0&1
 \end{pmatrix}.
$$
Let $K(0)$ be the table obtained by putting zero in this
matrix. Can any two launches give it?

Its first square has one positive direction. The last two
columns add two more independent directions. Section 1.19.25
would require $1+2\le2$. Thus **the limit is impossible**.
We can see where the launch escaped. The two left entries
grew without bound in exactly the places whose products
with each other we had left out.

**Which limits do we need?** Return to any width. Use
$p,q,s$ as in §1.19.25. The closure of the differences
of unrestricted launches is given by
$$
               p\le2,\qquad q\le2,\qquad
               \operatorname{rank}K\le4 .
$$
These closed conditions are necessary. A definite form
on a fixed subspace stays definite under small perturbations,
and a nonzero minor stays nonzero.

Conversely, in the null space of $A$ choose an orthonormal
basis of the column space of $E$ from §1.19.25. Give $A$
tiny nonzero eigenvalues along those $s$ vectors. We may
assign the signs since $(2-p)+(2-q)\ge s$. Leave $B$ alone.
Its columns now lie in the range of the new square.
The extra rank is zero, so the perturbed table is an actual
difference. Let the new eigenvalues tend to zero.

For exact recovery exclude the nonzero differences of
§1.19.25 from $\ker H_N$. For the uniform bound exclude
the nonzero tables in this closure. Indeed all positive
multiples of differences are differences by scaling the
launches. Intersect the closure with the unit sphere and
use compactness as in §1.19.19.

Rank alone would admit even $A=I_3$, $B=0$. Three
positive directions rule this out even as a limit.

#### 1.19.27. Recover the whole table and lose a square root

Could a linear reading really know every table exactly
and still miss a difference as large as one within an
arbitrarily small tolerance?

For this experiment at width two we **choose** the reading.
With $K(0)$ from §1.19.26 put
$$
                         L(P)=P-P_{00}K(0).
$$
Equal readings force equal tables. Indeed a nonzero
difference killed by $L$ would be a nonzero multiple
of $K(0)$. Exchange the launches if necessary and rescale
to obtain $K(0)$ itself, which is impossible.
Yet for $0<s\le1$ we have $\|K(s)\|=1$ and
$\|L(K(s))\|=s^2$ in the largest-entry norm.

**Bound every entry of $(S,W)$ by one.** Multiply both lists
of §1.19.26 by $s$. We have just met the bound. The
difference of tables now has size $s^2$ while the difference
of readings has size $s^4$. Even here no fixed multiple of
the latter bounds the former.

We can recover to within a fixed multiple of its square
root. Write $G=P-P'$, $\delta=G_{00}$, $h=\|L(G)\|$.
Complete $G$ using the two launches. The full five by five
difference has rank at most four, so it kills a real column
$x$ with $\max_j|x_j|=1$. In the first three rows use
$G=\delta K(0)+L(G)$ to obtain
$$
 |\delta|\,m_0\le5h,\qquad
 m_0=\max(|x_0|,|x_3|,|x_4|).
$$
The last two rows begin with the transposes of the last
two visible columns. Each entry of the missing square
has magnitude at most two. Thus
$$
 |\delta|\max(|x_1|,|x_2|)\le3h+4m_0 .
$$
Multiply by $|\delta|\le1$ and use the first estimate.
Whichever coordinate has magnitude one, $\delta^2\le23h$.
Since $h\le3$, we get $\|G\|\le|\delta|+h\le7\sqrt h$.
The scaled example rules out any larger exponent.

For lists bounded by $R>0$, divide by $R$ and restore
the two powers of $R$ in the products. The bound becomes
$7R\sqrt h$. Our prescribed readings $H_N$ still have
to be tested on their own kernel.

#### 1.19.28. Count without an invertible square

Return to width $m\ge4$. What if we cannot find the
square of §1.19.24? Do we have to keep more numbers?

Take **any** $K=[A\mid B]$ of rank at most four with
$A$ symmetric. Choose a basis from the rows of $K$.
If fewer than four rows suffice, add other row indices
until there are four. Write $I$ for the list. Express
every row in terms of these four and put the coefficients
in a matrix $U$ with four columns. On the chosen rows
use the identity matrix, even if those rows are dependent.

Write $C=A_{I,I}$ and $F=B_{I,:}$. We have
$A=U A_{I,:}$ and $A_{:,I}=UC$. Transposing the
second identity and using symmetry gives
$$
                     K=[UCU^{\mathsf T}\mid UF].
$$
Conversely **any** such choice with $C$ symmetric gives
a table with symmetric front and rank at most four.
For each of the finitely many lists $I$ we have only
$$
           4(m-3)+10+4m=8m-2
$$
real parameters. They give the rows of $U$ outside $I$,
the upper triangle of $C$ and the entries of $F$.
We have recovered the count. With $C$ singular the four
rows of the table need not tell us which $U$ to use.

**Could a difference of rank four need this precaution?**
In §1.19.25 its rank is $p+q+s$, while
$p+q+2s\le4$. Thus $s=0$ and $A$ has rank four.
Consequently $C$ is invertible. For two actual launches,
failure to find such a square forces rank at most three.

But for a **limit** take $A=0$ and give $B$ four
independent columns. It passes §1.19.26. We may approach
it with invertible squares which all become singular.
For a uniform estimate we must keep this possibility.

Knowing how to write the difference still leaves us to
ask which differences the derivatives can miss.

#### 1.19.29. How many readings must we spend?

At every width $m\ge1$, recovery of the table requires
**at least $5m$ readings**. At $m=1$ the five readings
of §1.19.15 suffice. As the width grows we can delay
the observation while leaving many ways to change
the products.

Use the lists of §1.19.18. Put $a=m-1$, $b=m$.
Fix $u$ with $u_a=1$, $u_b=\mathrm i$ in the first block,
all other entries zero. The rotated launch thus has
support at the two indices $a,b$ on the nonnegative
side. Compare $v+u$ with $v-u$ as $v$ varies freely.
Their table difference is $2C(v)$, where
$$
          C(v)_{ij}=[u_i,v_j]+[v_i,u_j] .
$$
In particular it is linear over the reals in $v$.

**The delay.** An order $n$ derivative at a row uses
initial rows at most $n$ places away, by induction
in the recurrence of §1.19.18. Each step stays in
place or visits a neighbour. For $n<m-1$ neither
the centre nor the marked row $-1$ can yet use
either entry of $u$. The product rule gives equal
readings through these orders for every $v$.

**The choices remaining.** Impose $\operatorname{Im}v_a=0$.
Now $C(v)=0$ forces $v=0$. Indeed its $aa$ entry
gives $2\operatorname{Re}v_a=0$, hence $v_a=0$.
Row $a$ then gives $\operatorname{Re}v_j=0$ for all $j$.
The $bb$ entry gives $2\operatorname{Im}v_b=0$, hence
$v_b=0$. Row $b$ now gives $\operatorname{Im}v_j=0$ for
all $j$.

There are $4m+2$ real coordinates in $v$. If $N<5m$,
agreement on $N$ readings imposes at most
$\max(0,N-(m-1))\le4m$ linear equations. Even with
the extra condition on $v_a$ there is a nonzero
solution. The two launches agree on the readings
and have different tables.

**Can an actual difference hide without an invertible
four by four square?** Require also that $v$ on the front
be real except at $b$. Its $3m+2$ remaining real coordinates
still give distinct $C(v)$. Every column now lies in the
span of $e_a,e_b$ and the real part of the front of $v$.
For the first $4m$ readings at most $3m+1$ equations remain after
the delay. Thus some nonzero difference of rank at most
three can hide that far.

For $m\ge4$, do the first $8m-2$ readings suffice
for a positive uniform bound in §1.19.21, including
when the square of §1.19.24 cannot be found?

#### 1.19.30. Which way do the readings part?

Keep the unit centre on the first launch and the empty
centre on the second. Require the first $N$ readings
to agree. Even the common readings may vary as we
move the launches. Can the next difference pass from
negative to positive?

Write $K$ for the difference of tables, in this order.
As in §1.19.23, $K\in\mathcal K$. Write $\ell_N K$
for the difference in the derivative of order $N$,
the next reading since we began at order zero. Then
$$
                 H_{N+1}K=(H_NK,\ell_N K).
$$
**If $N+1$ readings decide whether the centre is
empty, the sign cannot change continuously.**
Indeed, the exact test for this decision is
$$
    K\in\mathcal K,\quad H_N K=0
               \quad\Longrightarrow\quad \ell_N K\ne0 .
$$
A failure gives a unit centre and an empty one with
$N+1$ equal readings. Conversely any failure of the
decision supplies such a pair by §1.19.21.

Along a continuous path of these tables with the first
$N$ readings equal, the linear function $\ell_N$ varies
continuously. Opposite signs at the ends would force
a zero in between. Thus if we find both signs we have
a choice. Either the two examples cannot be joined
under the stated conditions or the extra reading can
also fail.

**For a uniform bound** the same test must hold on
$\mathcal D$, the closed set of directions in §1.19.23.
It suffices there too, since it excludes exactly the
directions in the kernel of $H_{N+1}$. When the bound
holds with constant $\eta>0$, on our matching pairs
it reads
$$
                  |\ell_N K|\ge\eta\|K\| .
$$
Only the last component of the record can contribute.
The estimate allows either sign.

For $m\ge4$ and $N=8m-3$, can we rule out a zero
of $\ell_N$ on the directions still invisible to $H_N$?

#### 1.19.31. How many tables fit one record?

Fix the first $N$ readings. The same list might have
come from an empty centre or an occupied one. Leave
the size of the occupied centre free. Do the readings
already determine which of the two will be larger at
the next observation?

Call $G$ **invisible** if $H_NG=0$, its first block
is symmetric and all its five by five minors vanish.
Every difference of tables on our list is invisible.
Consider the test
$$
              G\text{ invisible},\quad G_{00}=0
                       \quad\Longrightarrow\quad G=0 .
$$
If it holds, the list and $P_{00}=|S_0|^2$ together
determine $P$. Indeed subtract two proposed tables.
As in §1.19.19 the same test on the unit sphere
gives a uniform $\eta>0$ with
$$
    \eta\|G\|\le \max(\|H_NG\|, |G_{00}|)
$$
for every difference $G$ of launch tables, even
when their readings differ.

This determines the empty alternative. To determine
the other as well, two more tests suffice. Require

* each nonzero invisible $G$ to have a nonzero
  four by four minor,
* no three distinct points of
  $X=\{G:G\text{ invisible},\ G_{00}=1\}$ to lie
  on one line.

**Under the three tests at most two tables fit the
list.** We prove this next. Thus when both alternatives
exist, even the occupied size is fixed. Subtracting
the empty table from the occupied one gives a single
difference $K$. The next difference $\ell_N K$ is
fixed down to its sign and magnitude. It is nonzero
if $N+1$ readings decide emptiness. We still have
to observe which of the two readings occurs.

#### 1.19.32. What a third table would require

Suppose $A,B,E$ are three distinct launch tables
with one record. Write $G=A-E$, $J=B-E$. The third
comparison is $A-B=G-J$.
All three differences are invisible. Their centre
entries $a,b,a-b$ are nonzero by the first test.

Normalize by these entries. The three points of $X$
satisfy
$$
 \frac{G-J}{a-b}
      =\frac{a}{a-b}\,\frac{G}{a}
       -\frac{b}{a-b}\,\frac{J}{b}.
$$
The coefficients add to one and neither vanishes.
If $G/a$ and $J/b$ differ, we have three distinct
points on a line, contrary to the last test.

It remains possible that $G/a=J/b$. Now the
**launch tables themselves** are on a line.
Set $t=a/b$. Then $t\ne0,1$ and
$$
                 A=t B+(1-t) E .
$$
Choose a four by four square on which $B-E$ has
nonzero determinant, using the second test. On this
square write $B-E=UV$ as in §1.19.19. The first
two columns of $U$ supply the two real components
from $B$, the last two those from $E$ with their
signs reversed. The rows of $V$ use the corresponding
components without a sign change.

Both factors are invertible. On exactly this square,
$$
          A=U\,\operatorname{diag}(t,t,t-1,t-1)\,V .
$$
The middle factor is also invertible. But $A$ is the
table of one launch and factors through just two
real coordinates. Its determinant on this square
must vanish. This proves the claim.

#### 1.19.33. A cycle that rules out a line

We need a way to check the last test. Allow $X$ to
sit inside a larger finite set $Y$, keeping collinear
triples collinear. Suppose any two points of $Y$
determine a unique line and each line contains at most
five points of $Y$. For example take all complex
solutions of the same equations if there are finitely
many. On a line through two solutions the linear
constraints hold throughout. Some minor must survive
somewhere on that line. Its determinant is a polynomial
of degree at most five in the line parameter.

Suppose a group of permutations preserving lines
acts transitively on $Y$, so it can take any one point
to any other. Suppose it contains a permutation
cycling a set $B$ of prime size $p\ge5$ and fixing
every point outside it. Require $p$ coprime to $|Y|$.

**No line carries three points of $Y$.** Indeed,
suppose a line carries a moved point, a fixed point
and a third. If the third is fixed, the cycle preserves
the line through the two fixed points. Otherwise take
a power sending the moved point to the third. It sends
the line to itself since the image still contains the
fixed point and the third. Either way a nontrivial
power preserves the line. Starting at
the moved point, its iterates visit all of $B$ since
$p$ is prime. With the fixed
point this makes at least six.

Now mark each point by its membership in $B$ after
each permutation in the group. Equal marks define
classes. Every permutation carries classes to classes
by composition. Transitivity gives them all the same
size. The identity mark makes $B$ a union of classes.
Their size divides both $|Y|$ and $p$, so it is one.

Any three points on a line would remain on a line
under every permutation. By the first argument they
would have identical marks. This is impossible.

#### 1.19.34. How to count a whole orbit

Can we check transitivity without listing the points?
At width $m=5$ we have eleven launch rows. Take
$N=8m-3=37$ readings as in §1.19.30, one fewer than
the 38 entries retained in §1.19.24. Here we count
tables that fit, leaving the next reading aside.
A separate calculation with these 37 readings
supplies the number $16\,745$ and the four lists
below. They concern the possible **directions of
difference** between tables. We prove what follows
if the stated bounds and permutations hold.

Suppose $Y$ is nonempty with at most $16\,745$
points. To see how such a bound can arise, evaluate
a list of $16\,745$ functions at $y\in Y$ to get a
column $v(y)$ starting with one. Require the columns
to distinguish the points and satisfy
$$
                       T v(y)=c(y)v(y)
$$
for one matrix $T$ with simple eigenvalues. For
instance, take monomials in the entries of a table
$y$. If multiplying each monomial by a coordinate
$c$ gives a combination of the list on $Y$, the
coefficients give the rows of $T$.

Equal eigenvalues would give proportional columns,
hence equal columns by their first entry. Thus the
columns have distinct eigenvalues and are independent.

The orbit of a point is the set of all its images
under our group. Suppose the size of each orbit is
a sum of entries from each of these lists.
Each occurrence is available once. This condition
would hold if each list described a permutation from
the group, since an orbit contains whole cycles.

$$
\begin{gathered}
 2,43,51,54,55,297,793,1034,1828,2375,3320,6893\\
 1,11,38,49,482,1252,3152,3598,3728,4434\\
 1,1,5,6,13,98,170,412,1665,3791,10583\\
 1,1,5,7,18,39,154,735,1080,5131,9574
\end{gathered}
$$

For each list start with a mark at zero. For an
entry $k$, keep all the marks and add a copy of
each old mark $k$ places to the right. Induction
shows that every sum from the list is marked.
After all entries, the only places marked on all
four lists are $0$ and $16\,745$.

Choose one point. Its orbit has positive size and
so fills $Y$. If we used evaluation columns, they now
form a basis. Every nonzero linear function of the
column survives at some point.

If the first row comes from a permutation of $Y$,
raise it to the least common multiple of the lengths
other than 43. None of those lengths is divisible by
43. Only a single 43-cycle remains, and 43 is prime
to $16\,745$. Under the incidence and permutation
hypotheses of §1.19.33 this excludes three points
of $X$ on a line. With the centre and rank tests
of §1.19.31, at most two tables fit the record.

#### 1.19.35. Which extra readings fail?

Suppose we may add one linear measurement $L(P)$
to the first $N$ readings. We want it to work on
every record. Keep the first test of §1.19.31.
Among the points of $X$ let $R$ consist of the
differences supplied by a unit centre against an
empty centre.

**Recovery fails exactly when $L(K)=0$ for some
$K\in R$.** Such a pair witnesses failure. Conversely
suppose two distinct tables agree on all our readings.
Their centre squares differ by the first test. The
mixing in §1.19.21 divides their difference by the
difference of the centre squares. It preserves both
agreements, though it may change the common record.
The new pair supplies the required $K$.

Thus each $K\in R$ excludes one hyperplane of
measurements. The centre square lies outside them all.
Distinct $K$ exclude distinct hyperplanes. If $K$
and $J$ differ at entry $ij$, the measurement
$$
                   P_{ij}-K_{ij}P_{00}
$$
vanishes on $K$ and survives on $J$.

**For a stability test**, require $L$ nonzero on all
of $X$. Every nonzero invisible $G$ divides by its
centre entry to give a point of $X$. Thus $H_N$
together with $L$ passes the test of §1.19.19.
For some $d_L>0$ every difference of launch tables satisfies
$$
       d_L\|G\|\le\max(\|H_N G\|,|L(G)|).
$$

The bound depends on $L$. Take $K\in R$. Replace
$K_{ij}$ in the first display by rationals just below
and just above it. On this very pair the two
readings of the difference have opposite signs.
Their magnitudes can be made smaller than
$d\|K\|$ for any prescribed $d>0$.

#### 1.19.36. Can two comparisons identify a direction?

Take the finite set $Y$ of §§1.19.33–34 with a
transitive group and a permutation with the first
list of cycle lengths. Let $L,M$ be extra readings
whose values on $X$ extend to $Y$. Suppose the group
preserves zeros of $M$. If $M$ is nonzero somewhere,
it is nonzero everywhere. A zero could be moved to
any other point.

Write $q=L/M$. Suppose the group preserves equality
of $q$ and we can find two different values.
**Then $q$ distinguishes every point of $Y$.**
For example the preservation conditions hold for
rational linear measurements when the group acts
on entries by field automorphisms. Such a change
fixes the coefficients and carries each value to its
image, preserving zeros and equalities.

Indeed, the classes of equal value have the same size
by transitivity. Suppose a class contains a point moved
by the single 43-cycle and one fixed by it. Applying
the cycle repeatedly puts all 43 moved points $B$
in this class. Now use the **original permutation**
from §1.19.34. It takes $B$ to itself, hence preserves
the class containing $B$.

The class size is therefore 43 plus a sum from the
remaining entries of the first list. It also divides
$16\,745$. The only possibility is $16\,745$. To
check, start the marks of §1.19.34 at 43 and use
the remaining entries. For each divisor below 130
test it and its partner against the marks. This
exhausts the factor pairs since $130^2>16\,745$.

A class of that size would make $q$ constant. Thus
each class stays inside or outside $B$. Their common
size divides 43 as well, so is one.

For two distinct tables on one record let $G$ be
their difference. Under the centre test of §1.19.31,
$$
               \frac{L(G)}{M(G)}=q(G/G_{00}).
$$
The ratio identifies $G/G_{00}$ even across different
records. It requires the two differences. Observing
one launch alone need not supply either.

#### 1.19.37. Does a direction locate the pair?

Suppose we know the common record and the direction
of the difference $G=A-B$ of two distinct tables.
Thus we know all nonzero multiples of $G$ as a set.
**Can a second pair on that record have the same
direction?** Allow other pairs on the record.

We give a test that rules out a second pair in
that direction. Extend $H_N$ to
complex tables by acting separately on real and
imaginary parts. Require that
$$
 H_N K=0,\quad K\text{ has symmetric first block},
 \quad \operatorname{rank}K\le3
       \quad\Longrightarrow\quad K=0 .
$$
The symmetry here uses transpose without conjugation.

Factor $G=XY$ through four coordinates as in
§1.19.32. The test forces rank four. Thus the columns
of $X$ span exactly the column space of $G$, and the
rows of $Y$ its row space. Both $A$ and $B$ use only
these spaces, since we obtain either by keeping two
of the four coordinates and choosing the sign.

Take another pair on the same record with
$A'-B'=tG$, $t\ne0$. Its factorization
has the same two spaces. Changing bases puts $A'$
in the form $XFY$ with a four by four matrix $F$.
Indeed the new left factor is $X$ times a change
of basis, and the new right factor is a change
of basis times $Y$. Insert the two-coordinate
selection between these two changes to get $F$.
Consequently $A'-A=XCY$ for some real $C$.

Choose a complex eigenvalue $z$ of $C$. Then
$$
                  zG-(A'-A)=X(zI-C)Y
$$
has rank at most three. It has symmetric first block.
The common record makes both terms vanish under
$H_N$. The test forces $A'-A=zG$. Taking real parts
puts $A'$ on the line through $A,B$.

By §1.19.32 a third launch table on this line would
contradict rank four. The same applies to $B'$, so
the two pairs agree up to exchange. Whenever the
ratio of §1.19.36 recovers the direction, the ratio
and record together now identify the pair.

#### 1.19.38. Could this table come from a launch?

For the next questions we will have to recognize a
proposed table $P$ without knowing its launch. Write
$p$ for the first square. The following tests characterize launch
tables.

* $p$ is symmetric and every three by three minor
  of the **whole** table vanishes.
* For each $i,k$ and real $t$,
  $$
          p_{ii}-2t p_{ik}+t^2 p_{kk}\ge0 .
  $$
  Equality requires $P_{ij}=tP_{kj}$ for every $j$.

Indeed a launch gives rank at most two. The expression
is $|S_i-tS_k|^2$, so a zero gives the stated equality
even on the columns from $W$. This last requirement
matters. A zero front and a single nonzero entry
beyond it would pass the minor and sign tests alone.

Conversely the diagonal is nonnegative. If all of it
vanishes, take $t=0$ to obtain the zero table. Otherwise
choose $a=p_{kk}>0$ and set
$$
             R_{ij}=P_{ij}-\frac{p_{ik}}a P_{kj}.
$$
At $t=p_{ik}/a$ the test gives $R_{ii}\ge0$, with
equality forcing the whole row of $R$ to vanish.

If $R$ survives, choose $b=R_{ll}>0$. In the minor
of $P$ on rows $k,l,i$ and columns $k,l,j$, subtract
multiples of the first row to clear the first column
below $a$. Its vanishing gives
$$
                  bR_{ij}=R_{il}R_{lj}.
$$
The first square of $R$ is symmetric. Use the complex
launch entries
$$
             P_{kj}/\sqrt a + \mathrm i R_{lj}/\sqrt b
$$
with the imaginary part omitted if $R=0$. Their real
products give precisely $P$.

#### 1.19.39. Three in a line give a whole interval

Set aside the tests of §1.19.31 and §1.19.37.
Suppose the case excluded in §1.19.32 occurs.
Three distinct launch tables on one record lie
on a line. Name the outer two $A,B$. Choose any
three front entries of the middle launch. These
three vectors in the real plane admit a nonzero
linear relation with coefficients $z_i$. Hence
$$
             \left|\sum_i z_i S_i\right|^2=0 .
$$
This square is linear in the table. At the middle
it is a convex combination of two nonnegative
squares with both weights positive. Both vanish. Thus **the same relation holds
between rows of both outer tables**, including every
column from $W$.

It follows that every linear combination of $A,B$
has rank at most two. For a convex combination the
other tests in §1.19.38 hold as well. A zero requires
a zero at each end carrying positive weight.
Linearity of $H_N$ keeps the record fixed. Every
point of the segment is therefore a launch table
on the original record.

**Which directions can occur on some record?** We
have proved that $G=A-B$ has rank at most two.
Conversely take any nonzero such $G$ with symmetric
first block and $H_N G=0$. Write $G=UV$ using two
generating rows of $G$ as $V$, repeating one if
necessary. Let $D$ be their symmetric two by two
square. Write $u_i$ for row $i$ of $U$. Column $i$ of the
front of $V$ lists two entries in row $i$ of $G$,
by symmetry. Those entries form $u_iD$ transposed.
Hence the front of $V$ is $DU^{\mathsf T}$.

For $0\le s\le1$ form
$$
          P_s=U\bigl(L[U^{\mathsf T}\mid 0]+sV\bigr).
$$
Choose $L$ greater than the sum of the absolute
entries of $D$. Then $LI+sD$ is positive definite.
The first square of $P_s$ is $U(LI+sD)U^{\mathsf T}$.
A zero in the test of §1.19.38 forces the corresponding
combination of rows of $U$ to vanish. All the tests
hold, and $P_s=P_0+sG$ has constant readings.

#### 1.19.40. Do two comparisons share a launch?

At width five take two proposed differences $G,J$
killed by $H_N$. Write $g,j$ for their first squares
and suppose $g+j$ is invertible. We ask for three
launch tables $A,B,C$ with
$$
                 G=A-C,\qquad J=B-C .
$$
If they exist, **both differences together determine
the common table**, including the columns from $W$.
Its only possible value is
$$
                     C=-2g(g+j)^{-1}J .
$$

Indeed stack the two real rows of each launch in
the order $A,B,C$ to form a matrix $T$. At width
five the front has six columns, one for each index
from 0 to 5. The six real rows therefore give a
square front $S$. With each diagonal entry below
repeated twice, put
$$
          X=\operatorname{diag}(1,0,-1),\qquad
          Y=\operatorname{diag}(0,1,-1).
$$
Then $G=S^{\mathsf T}XT$ and $J=S^{\mathsf T}YT$.
In particular $g+j=S^{\mathsf T}(X+Y)S$, so $S$ is
invertible. Cancel $S$ and its transpose in the
formula for $C$. The middle matrix is
$$
          -2X(X+Y)^{-1}Y=\operatorname{diag}(0,0,1),
$$
which retains just the rows of the common launch.

Apply §1.19.38 to $C,G+C,J+C$. If all pass, we have
the three launches. Their readings agree by linearity.
For a prescribed record $r$ also require $H_N C=r$.

**Suppose the three launches exist.** Reverse all
three comparisons $G,J,G-J$. Each reversed difference
still occurs between two launches on this record. But
replacing $G,J$ by $-G,-J$ forces the three tables
to become $-A,-B,-C$. A table and its negative can
both pass §1.19.38 only if all diagonal entries and
hence all rows vanish. This contradicts invertibility.
The reversed comparisons cannot occur together.

#### 1.19.41. Moving all three tables together

What if the six rows in §1.19.40 are dependent?
Choose real lists $p,q$ independent on the front.
Allow three arbitrary imaginary lists. For the real
parts use $p,q,ap+bq$ with $ab\ne0$.

Keeping the imaginary parts fixed, can we move all
three real parts in this plane so that their tables
change by the same nonzero amount?

In the basis $p,q$ the real contributions are the
outer products of $(1,0),(0,1),(a,b)$. Restrict
to two independent front columns to read off the
coefficients of any change. Thus one symmetric
matrix with rows $(x,z),(z,y)$ must be added to all
three outer products. Conversely one such change
gives the same addition on every column, including
those beyond the front.

The first two new determinants vanish only if
$$
                (1+x)y=z^2=x(1+y).
$$
Thus $x=y$, and $x>0$ by nonnegativity and the
exclusion of the zero change. The third gives
$2abz=(a^2+b^2-1)x$. Put
$$
           \Delta=(a^2+b^2-1)^2-4a^2b^2 .
$$
Substitution forces
$$
       \Delta>0,\qquad x=\frac{4a^2b^2}{\Delta},
       \qquad z=\frac{2ab(a^2+b^2-1)}{\Delta}.
$$
These conditions suffice. Each new matrix has zero
determinant and positive first entry, hence is an
outer product. Write $u=|a|$, $v=|b|$. Then
$$
           \Delta=((u+v)^2-1)((u-v)^2-1).
$$
The move is possible exactly when **one of $1,|a|,|b|$
exceeds the sum of the other two**. Equality gives
no move.

This test concerns a specified plane. It keeps all
differences, leaving open whether the readings of
any one launch will change.

#### 1.19.42. What if we compare them forever?

Take real lists $p,q$ with $p_0=1,q_0=0$. Form
launches with real part $xp+yq$ and zero imaginary
part at the centre. Take any number of points with
$y^2-x^2=1$, including $(0,1)$. Exchange $x,y$ in
each launch, keeping its imaginary list fixed.
Here $p,q$ specify how to read the two coordinates.
For instance take the points
$$
           (0,1),\qquad (3/4,5/4),\qquad (4/3,5/3).
$$
The first real part is $q$, the second $3p/4+5q/4$.
The third is $-5/9$
times the first plus $16/9$ times the second.
If the fronts of $p,q$ are independent, the first
two real parts give the basis of §1.19.41 and the
move passes its test since $16/9>1+5/9$.

The product in row $i$, column $j$ changes by
$$
              (y^2-x^2)(p_i p_j-q_i q_j)
                       =p_i p_j-q_i q_j .
$$
Every centre square increases by one. For these three launches the
centre squares change from $0,9/16,16/9$ to
$1,25/16,25/9$. Every table difference
between two members of the family stays fixed.

**All differences of the signed effects stay fixed
at every date.** More generally, for a launch $P$
write $F_P(s,t,j)=[c_0(s),r_j(t)]$ as in §1.19.20.
For four launches in the same wind,
$$
 \begin{aligned}
      P-Q&=P'-Q'\\
   \Longrightarrow\quad F_P-F_Q&=F_{P'}-F_{Q'}
 \end{aligned}
$$
for every $s,t\ge0$ and every row $j$.

Indeed, repeat the projections of §1.19.20, taking
the first projected family minus the second on
each side. These differences satisfy the same row
equations and are bounded on compact intervals.
First project each family against its own initial
row $r_k$. The table identity gives equal reflected
sums for the differences, hence equal centres at
$s$. Project next against each family's own centre
at $s$. We now have equal initial differences at
every $k$, hence equality at $t$. Set $s=t,j=-1$
and multiply by $e^{-t}$ for the signed effects.

Thus even continuous comparison can miss whether
the centre was empty at launch. An individual
reading can register the common change. For
example take $m\ge1$ and set the entry of $p$
at $W_1$ to one. The initial reading is the product
in row zero at $W_1$. It increases by one for every
member of the family.

#### 1.19.43. One kick for every launch

The exchange in §1.19.42 generally adds a different
velocity at each point. What if the kick itself must
be the same?

Write $u=(S,W)$ for the list in §1.19.18 and $P(u)$
for its table. Call the $S$ entries the front. Adding
a fixed list $w$ adds the same velocity each time,
since undoing the rotations and supplying conjugate
partners are real linear operations. Keep the
horizontal wind fixed.

At row $k$, column $j$, addition of $w$ changes
the table by
$$
       [w_k,w_j]+[w_k,u_j]+[u_k,w_j].
$$
Take two lists with difference $d$. Subtracting
these changes shows that **the kick preserves
their table difference** exactly when
$$
        [w_k,d_j]+[d_k,w_j]=0
$$
for every front index $k$ and every index $j$.
For example $d=t\,i w$ passes for every real $t$,
by skew symmetry of the quarter turn.

Suppose $w_0\ne0$. Every solution has the form
$$
 \begin{gathered}
          d=t\,i w+e,\qquad e_0=0,\\
          [w_k,e_j]=[e_k,w_j]=0 .
 \end{gathered}
$$
Indeed the test at $(0,0)$ gives $d_0=t\,i w_0$.
Subtract the turn. Row zero then puts every $e_j$
on the line of $i w_0$. If $e_k\ne0$, the diagonal
test puts $w_k$ on the line of $w_0$. Thus
$[w_k,e_j]=0$, and the test gives the other zero.
If $e_k=0$ the test gives both zeros directly.
The converse follows by addition.

If the front of $w$ spans the plane, $e$ vanishes.
If the front lies on one line and
some later entry leaves it, $e$ vanishes
on the front and its remaining entries may vary
freely along $i w_0$. If the entire kick lies on
one line, any list perpendicular to that line
entry by entry passes.

**Can we use the test without observing tables?**
Suppose the sufficient test of §1.19.19 holds for
some number $M$ of readings. Write $C$ for the
table with entries $[w_k,d_j]+[d_k,w_j]$. This is
exactly the change in the table difference.
If the comparison of signed effects is unchanged
on $0\le t<T$ for any $T>0$, taking successive
right derivatives there gives $H_M C=0$. Now
$$
                 2C=P(d+w)-P(d-w).
$$
Both lists on the right are allowed launches. Thus
§1.19.19 gives $C=0$. Conversely $C=0$ preserves the
comparison at every date by §1.19.42. Agreement on
an arbitrarily short initial interval suffices.

#### 1.19.44. How much absolute history must we keep?

At a fixed width, suppose we want to tell whether
the centre was empty at launch. We have the first
$N$ readings of the signed effect at launch, its
value and successive right derivatives. Would fewer readings suffice if we also
knew **every difference between labelled histories
at every later date**?

Give each member of the family a label, with zero
the one of interest. A comparison reports $D_r(t)-D_s(t)$
for any two labels $r,s$ at the same date $t$.
An absolute reading concerns one member alone.

**In the worst case the required number is unchanged.**
Even supplying the first $N$ readings separately
at every label cannot lower it.

Indeed, whenever the single record fails to decide,
take two lists $u,v$ with that record, $u_0=0$ and
$v_0\ne0$. Put $w=v-u$. At each real label $r\ge0$
consider two possible launches
$$
          u_r=u+r\,i w,\qquad v_r=u_r+w .
$$
The lists $u_r-u_s$ pass the test of §1.19.43.
Comparing with label zero gives
$$
          P(v_r)-P(u_r)=P(v)-P(u).
$$
Apply $H_N$. The image of the right side vanishes, so the
alternatives agree on the first $N$ readings at
each label. Subtract the identity at two labels.
By §1.19.42 their difference in signed effects
is the same in both families for the entire coast.

These are distinct tables even within one family.
The centre squares at label $r$ are
$$
                r^2|w_0|^2,\qquad (1+r^2)|w_0|^2 .
$$
Thus label zero still admits either answer. Conversely,
if $N$ readings decide for a single launch, use those
at label zero alone.

The record at label zero need not be the record at
label one. Requiring a single record for all launches
changes the problem.

#### 1.19.45. One record for all six launches

Let $u,v,z$ give distinct tables sharing one record.
Add the same $w$, with $w_0\ne0$, preserving table
differences. Suppose $P(u+w)\ne P(u)$ and the record
at $u$ survives. Then all six launches share it, since
each table changes by $P(u+w)-P(u)$. Moving one
centre from empty to occupied meets both
nonvanishing conditions. Under the test in §1.19.43
we can check preservation of table differences on
the signed effects alone. The number $M$ used for
that test may exceed the shared record length $N$.

**Some nonzero table with symmetric front and rank
at most two is killed by $H_N$.** It can therefore
give a whole segment on some record by §1.19.39.

If the front of $w$ spans the plane, the three lists
have the form $u+t\,i w$ by §1.19.43. Three distinct
parameters give the same readings. These are quadratics
in $t$, so their leading coefficients vanish. The coefficient
of $t^2$ in the table is $P(w)$ since the quarter
turn preserves products. Its centre entry is nonzero.

If all of $w$ lies on one line, take $P(u+w)-P(u)$.
Its entries are
$$
        [w_k,u_j+w_j]+[u_k,w_j].
$$
Writing $w_j=a_j w_0$ displays two outer products.

It remains that $w_k=a_k w_0$ on the front alone.
Write $v-u=s\,i w+e$, $z-u=t\,i w+f$ as in
§1.19.43. Both remainders vanish on the front.
Choose real $x,y$, not both zero, with $xs+yt=0$.
Put $V=P(v)-P(u)$ and $Z=P(z)-P(u)$. Expand
$V_{kj}=[u_k,v_j-u_j]+[v_k-u_k,v_j]$ and likewise
for $Z$. The choice of $x,y$ cancels the turn in
the second slot of the first product, giving
$$
 \begin{aligned}
 (xV+yZ)_{kj}
   &=[u_k,xe_j+yf_j]\\
   &\quad +a_k[i w_0,xs v_j+yt z_j].
 \end{aligned}
$$
The first term has rank at most one since $e_j,f_j$
lie on the line of $i w_0$. The second also has rank
at most one. Both $V,Z$ have symmetric front and are
killed by $H_N$. Use this combination if nonzero.
If it vanishes, the three original tables lie on a
line, so $V$ itself suffices by §1.19.39.

Thus if $H_N$ kills no nonzero array of rank at most
two with symmetric front, a common kick with $w_0\ne0$
that changes a table and preserves all three differences
must change the shared record.

#### 1.19.46. Let another wave participate

Can the flow make a common change visible in a
comparison? Keep the same vertical kick and change
only the phase of one horizontal wave.

Suppress the last key coordinate, always zero.
Launch the horizontal velocity
$$
          2e_x\cos y+2e_y\Re(a e^{2ix})
$$
and give the vertical velocity just two coefficients
and their conjugate partners,
$$
           F_{(1,0)}=\alpha,\qquad F_{(1,1)}=i\alpha .
$$
Here $a,\alpha$ are complex. Let the whole velocity
coast. The horizontal motion is planar and global by
§1.11.2. Adding the vertical field gives global
coasts with that same horizontal motion by §1.7.1
and §1.7.2. If $U$ denotes this motion, the vertical
component $f$ satisfies
$$
            \partial_t f+U\cdot\nabla f=\Delta f .
$$
Hence vertical coefficients add under addition of
$\alpha$. Write $F_k(t)$ for these coefficients.

Read the contribution from $p=(1,-1)$ to $q=(1,0)$.
Let $h(t)$ be the actual $x$ coefficient at
$q-p=(0,1)$. Use
$$
       D_\alpha(t)=[F_q(t),-i h(t) F_p(t)] .
$$
For $a=0$ this is §1.19.1. For every $a$ the ordered
term of §1.14.5 satisfies
$$
 \Re\langle u_q,T_{qp}\rangle
       =\left.\Re\langle u_q,T_{qp}\rangle\right|_{\alpha=0}
          +D_\alpha .
$$
Indeed $p\cdot u_{q-p}=h$ by incompressibility.
The projection drops out against $u_q$. Horizontal
and vertical components pair separately.

**Compare two labels $r\ne s$.** At each real label
$r$ change $\alpha=ir$ to $1+ir$. This adds the same
velocity to every launch. For $a=0$ this is precisely
§1.19.44 with $u=0$ and $w=(1,1,0)$ in the order
$S_0,S_1,W_1$. For arbitrary $a$ the change in
the difference of the two ordered contributions
is exactly
$$
    \Delta=(D_{1+ir}-D_{1+is})-(D_{ir}-D_{is}) .
$$

#### 1.19.47. Which phase discloses the kick?

For the two labels of §1.19.46 we claim
$$
    \Delta(t)=0\text{ for every }t\ge0
              \quad\Longleftrightarrow\quad \Re a=0 .
$$
First look at the empty row $p=(1,-1)$. The vertical
equation there gives
$$
               F'_p(0)=-i\alpha+a\bar\alpha .
$$
The first wind carries the centre into $p$. The new
wave at $(2,0)$ carries the coefficient at $(-1,-1)$
into the same row. That coefficient is $-i\bar\alpha$
and the multiplier is $ia$. These are the only two
inputs at launch. Diffusion contributes zero there.

Since $h(0)=1$ and $F_p(0)=0$, only the derivative
of $F_p$ contributes. Thus
$$
     D'_\alpha(0)=[\alpha,-i(-i\alpha+a\bar\alpha)] .
$$
At label $r$ the kick changes this derivative by
$-1+\Im a-2r\Re a$. Subtract the change at $s$.
The first two terms cancel, leaving
$$
       \Delta(0)=0,\qquad \Delta'(0)=-2(\Re a)(r-s).
$$
For $\Re a\ne0$ the comparison changes at **every
sufficiently small positive time**.

Compare $a=1$ and $a=-i$. These give $2\cos(2x)$
and $2\sin(2x)$ in the $y$ direction. In the sine
case $D'_\alpha(0)=-2(\Re\alpha)^2$. The kick
changes each initial rate by $-2$.

In both cases the horizontal waves also produce a
new row. At $(2,1)$ their two ordered inputs before
projection sum to $-ia(1,2)$. Removing the component
along $(2,1)$ gives initial $y$ derivative $-6ia/5$
in a row that started empty.

The vanishing of $\Delta'(0)$ in the sine case
leaves every later comparison to be settled.

#### 1.19.48. Why the comparison stays silent

Suppose $\Re a=0$. Separate real and imaginary
vertical amplitudes. We show that for real $x,r$,
$$
                D_{x+ir}=D_x+D_{ir}
$$
throughout the coast. This will give $\Delta=0$ by
subtraction with $x=1$.

For integers $R_x,R_y$ reflect each Fourier coefficient by
$$
         u_k\longmapsto -i^{R_x k_x+R_y k_y}\overline{u_k}.
$$
This carries solutions to solutions. The powers of
$i$ multiply when keys add. The two minus signs
in the quadratic term cancel, and conjugation
reverses the sign of its factor $-i$. The projection
and diffusion are real. The reflection preserves
the norms, so uniqueness propagates either symmetry
from the initial data.

For $\alpha=x$ use $(R_x,R_y)=(2,2)$. At both horizontal
keys the real coefficient at $(0,1)$ and the imaginary
one at $(2,0)$ are fixed. The factors including
the minus sign at $(1,0),(1,1)$ are $+1,-1$, fixing
$x,ix$ after conjugation.

For $\alpha=ir$ use $(R_x,R_y)=(0,2)$. The horizontal
keys keep the same factors. The two vertical factors
are now $-1,+1$, fixing $ir,-r$. In each case the
conjugate partners are fixed as well.

Consequently $h$ stays real. At $q,p$ the same
reflections give
$$
 \begin{array}{c|cc}
       \alpha & F_q & F_p\\ \hline
       x & \text{real} & \text{imaginary}\\
       ir & \text{imaginary} & \text{real}
 \end{array}
$$
Add the two vertical solutions in the common
horizontal motion. Each mixed product in
$[F_q,-i h F_p]$ pairs a real number with a purely
imaginary one. Both vanish at every date. This
proves the identity and completes §1.19.47.

In the sine example the absolute change is the
whole function $D_1(t)$, common to every label.
Its initial derivative is $-2$. The comparison loses
a change that is already occurring in the fluid.

#### 1.19.49. When is a common change private?

Call a kick **private to a comparison** at a date if
it leaves the difference of the two readings unchanged
there. The readings themselves may change. What
arithmetic in the fluid decides this?

Keep the keys $q=(1,0)$ and $p=(1,-1)$ of §1.19.46.
Allow any admissible planar launch. Label the added
vertical fields by complex numbers, with addition
of labels giving addition of vertical fields. The
coasts are global by §1.11.2 and §1.7.2. Write
$F_k(x)$ for the vertical coefficient at key $k$ in
the coast with label $x$, all at the same date.
The planar motion is common to the labels.

Let $h$ be its horizontal $x$ component at $q-p$.
Put $Q_x=F_q(x)$ and $P_x=-ihF_p(x)$. The part
of the ordered contribution that depends on the
label is $D_x=[Q_x,P_x]$ by §1.19.46. Both factors
add under addition of labels. Indeed the sum of
two vertical solutions in this planar motion solves
the same linear equation with the sum of the initial
data. Uniqueness gives the assertion.

Give both labels $x,y$ the kick $d$. Expanding the
two products gives
$$
 \begin{aligned}
    D_{d+x}-D_x&=D_d+[Q_d,P_x]+[Q_x,P_d],\\
    D_{d+y}-D_y&=D_d+[Q_d,P_y]+[Q_y,P_d].
 \end{aligned}
$$
The contribution of the kick paired with itself
drops out. Hence the kick is private exactly when
$$
                [Q_d,P_{x-y}]+[Q_{x-y},P_d]=0 .
$$
One product uses the response to the kick at the
recipient, the other at the neighbour. Their sum
can vanish by cancellation. To conclude privacy
throughout the coast we need the equality at every
date. In §1.19.48 two reflections made each product
zero separately.

Can the fluid create a coefficient it needs to make
this sum nonzero?

#### 1.19.50. Leave the revealing wave out

In §1.19.47 the waves at $H=(0,1)$ and $A=(2,0)$
created $K=H+A=(2,1)$. Now seed $K$ and leave
$A$ empty. Can $K$ and the conjugate at $-H$
create the wave that discloses the kick?

Keep $q,p$ as before.
Launch just the following coefficients and their
conjugate partners, with $\alpha,b$ complex,
$$
 \begin{aligned}
     U_H&=(1,0), & U_K&=b(-1,2),\\
     F_q&=\alpha, & F_{(1,1)}&=i\alpha .
 \end{aligned}
$$
Here $U$ denotes the horizontal motion and $F$ the
vertical one. Both waves are transverse to their keys.
Again compare $ir,is$ before and after adding one.
The kick is exactly the velocity increment of §1.19.46.

Write $a(t)$ for the $y$ component of $U_A(t)$.
The two ordered inputs to $A$ at launch are from
$-H,K$ in either order. Before projection they sum to
$$
        -ib\big(2(-1,2)-2(1,0)\big)=-ib(-4,4).
$$
Projection removes the first component. Thus
$a(0)=0$ and **$a'(0)=-4ib$**. At $H$ only diffusion
acts initially, giving $h(0)=1$, $h'(0)=-1$.

For the vertical rows use
$$
 F'_k=-|k|^2F_k-i\sum_l ((k-l)\cdot U_l)F_{k-l}.
$$
At $p$ only transport of $F_q$ by $U_{-H}$ contributes.
At $q$ diffusion gives $-\alpha$, transport from
$(1,1)$ gives $\alpha$, and the new seed at $K$
transports $-i\bar\alpha$ from $(-1,-1)$. Hence
$$
        F_p(0)=0,\qquad F'_p(0)=-i\alpha,\qquad
        F'_q(0)=b\bar\alpha .
$$
So $D_\alpha=[F_q,-ihF_p]$ starts at zero with rate
$-|\alpha|^2$. The kick changes every rate by $-1$.
The change $\Delta$ in the comparison starts with
$\Delta(0)=\Delta'(0)=0$, whatever the seed.

The recipient already depends on $b$ through its
rate. How much of the next reading comes from $A$?

#### 1.19.51. Account for the moving recipient

Differentiate the vertical equation of §1.19.50
at $p$. All rates here are right rates at zero.
The product rule for the full sum holds by §1.11.5.
Each resulting sum has one undifferentiated factor,
so only its launch support needs to be visited.

**Differentiate the transporting velocity.** The four
possible vertical inputs have keys $q,(1,1),-q,(-1,-1)$.
The corresponding transporting keys are
$-H,(0,-2),(2,-1),A$. The middle two have zero rate.
The first contributes $i\alpha$. The last contributes
$$
       -i(-a'(0))(-i\bar\alpha)=a'(0)\bar\alpha .
$$

**Differentiate the transported velocity.** For
transport by $H,-H,K,-K$ we need the following
vertical rates, from the same launch equation,
$$
 \begin{array}{c|rrrr}
      k &(1,-2)& q &(-1,-2)&(3,0)\\ \hline
      F'_k&0&b\bar\alpha&\bar\alpha&0 .
 \end{array}
$$
At $(-1,-2)$ the wind at $-H$ transports the
conjugate at $(-1,-1)$. The two nonzero rates
contribute $-ib\bar\alpha+3ib\bar\alpha$ in sum.

Diffusion contributes $-2F'_p=2i\alpha$. Thus
$$
 F''_p=3i\alpha+a'(0)\bar\alpha+2ib\bar\alpha .
$$
Put $P=-ihF_p$. We have $P(0)=0$, $P'(0)=-\alpha$
and $P''(0)=5\alpha-i a'(0)\bar\alpha+2b\bar\alpha$.
Now take the second rate of the actual product,
$$
 \begin{aligned}
 D''_\alpha(0)
   &=[\alpha,P''(0)]+2[b\bar\alpha,-\alpha]\\
   &=5|\alpha|^2+[\alpha,-i a'(0)\bar\alpha]\\
   &=5|\alpha|^2-4\Re(b\bar\alpha^2).
 \end{aligned}
$$
The moving recipient cancels the entire contribution
from differentiating the transported velocity.
**All dependence on $b$ at this order comes through
the newly produced row $A$.**

#### 1.19.52. Read the sign in the new wave

Write $S(t)=\Re a(t)$. For distinct labels $r,s$
the change in the comparison is
$$
    \Delta=(D_{1+ir}-D_{1+is})-(D_{ir}-D_{is}).
$$
Insert §1.19.51. The changes from $5|\alpha|^2$
cancel and we obtain
$$
    \Delta''(0)=-8(r-s)\Im b=-2(r-s)S'(0).
$$
In §1.19.47 we had $\Delta'(0)=-2(r-s)S(0)$.
Here the wave at $A$ starts at zero. The cancellation
in §1.19.51 lets its rate enter with the same factor
one order later.

Suppose $\Im b\ne0$. Put $c=\Delta''(0)\ne0$. Both
$\Delta$ and its right rate start at zero. For all
sufficiently small $t>0$,
$$
       c\Delta'(t)>\tfrac12 c^2 t,\qquad
       c\Delta(t)\ge\tfrac14 c^2 t^2 .
$$
The first inequality follows from the right derivative
of the rate. For the second, the continuous function
$c\Delta(t)-c^2t^2/4$ has nonnegative right derivative
on the short interval, starting at zero. Since
$S(t)/t$ tends to $4\Im b$, we can read the sign
from the horizontal motion itself,
$$
                  (r-s)S(t)\Delta(t)<0 .
$$

Now let $b$ be real. The reflections of §1.19.48
conjugate and multiply by $-i^{R_x k_x+R_y k_y}$
with $(R_x,R_y)=(2,2)$ and $(0,2)$ respectively.
At $K=(2,1)$ the exponents are $6$ and $2$. Both
factors are $+1$, fixing the real seed. At $A=(2,0)$
the exponents are $4$ and $0$. Both factors are $-1$,
requiring a purely imaginary coefficient. The
horizontal motion is common to all labels. Thus $S$
stays zero, and the same argument as in §1.19.48
gives $\Delta=0$ throughout.

Consequently **privacy at every date is equivalent
to $S$ vanishing at every date**, and each is
equivalent to $\Im b=0$. For nonzero real $b$, $a'(0)$
is purely imaginary and nonzero. At all sufficiently
small positive times the new wave is present and
every label registers the same strictly negative
change $D_1(t)$, since $D'_1(0)=-1$ and $D_1(0)=0$.

This settles the opening sign and the question of
permanent privacy. What about a zero at just one date?

#### 1.19.53. What can change with the date?

Make the horizontal seed explicit in $D_\alpha(t;b)$
and $a(t;b)$. At each amplitude $\rho\ge0$, run two
coasts with **real seed** $\rho$. Keep the difference
$$
          J_\rho(t)=D_1(t;\rho)-D_i(t;\rho).
$$
Write $b=\rho z^2$ with $z=e^{i\theta}$. Translation
in $x$ by $\theta$ multiplies a row at $k$ by
$z^{k_x}$. These multipliers respect addition of keys,
so the translation commutes with the equation.
Uniqueness carries it along the whole coast.

It multiplies the seed by $z^2$ and the vertical
launch amplitude by $z$. In the reading, $F_p$ and
$F_q$ acquire the same factor and $h$ stays fixed.
Hence
$$
        D_\alpha(t;b)=D_{\bar z\alpha}(t;\rho).
$$
For a real seed the two reflections separate the
vertical axes. Scaling either vertical input by a
real number scales its solution by that number in
the common planar motion. Thus, for $\beta=\bar z\alpha$,
$$
   D_\beta(t;\rho)=(\Re\beta)^2D_1(t;\rho)
                     +(\Im\beta)^2D_i(t;\rho).
$$
For $\alpha=x+ir$ the components of $\beta$ are
$x\Re z+r\Im z$ and $r\Re z-x\Im z$. Compare $x=1$
with $x=0$, then subtract the answer at $s$.
The mixed terms give
$$
           \Delta(t)=(r-s)\Im(z^2)J_\rho(t).
$$
For $r\ne s$, **the kick is private at a given date
exactly when $\Im b=0$ or $J_\rho(t)=0$**. This
includes $b=0$ by §1.19.52.

Suppose the two readings meet at $C=D_1(t;\rho)=D_i(t;\rho)$.
Then for **every phase** of the seed the formula for
$D_\beta$ gives $D_\alpha(t;b)=C|\alpha|^2$. Give
arbitrary vertical labels $u,v$ the same increment $d$.
Expanding the four squares, the change in their comparison is
$$
      2C\Re\big(\bar d(u-v)\big).
$$
If $C\ne0$, precisely the increments perpendicular to
$u-v$ are private. If $C=0$, every increment is private.

What does the new wave retain? Translation gives
$a(t;b)=z^2a(t;\rho)$. Since $a(t;\rho)$ is purely
imaginary,
$$
              S(t)=-\Im(z^2)\Im a(t;\rho).
$$
The two observations share a fixed phase factor.
The factors that can change with time are different
readings of the real-seed motion. Whether their
later zeros must agree remains open.

#### 1.19.54. If the wave grows, do the readings move apart?

We can prescribe the two initial rates independently.
Here we **start with the wave present**. Keep the keys
of §1.19.50 and put $R=p+A=(3,-1)$. For real $B,c,m$
and $\alpha=x+iy$, launch
$$
 \begin{aligned}
 U_H&=(1,0),& U_K&=iB(-1,2),& U_A&=(0,1),\\
 F_q&=\alpha,& F_{(1,1)}&=i\alpha,&
 F_p&=icy,\qquad F_R=my .
 \end{aligned}
$$
Include the conjugate partners. At fixed $B$ the entire
horizontal motion is common to all these coasts by
§1.19.49. Adding one to $\alpha$ leaves $y$ fixed, so
this is still the same kick.

Write $S=\Re a$ as before and take $r=1,s=0$ in §1.19.52.
Thus $\Delta=(D_{1+i}-D_1)-(D_i-D_0)$. It also compares
two perpendicular directions of equal length in the
**label plane**. By additivity of the vertical solutions,
expanding the products gives
$$
       2\Delta(t)=D_{1+i}(t)-D_{1-i}(t).
$$

Take right derivatives at launch, where $S=1$.
The supply from $-H,K$ gives $4B$
as in §1.19.50. Diffusion costs $4$. At $H$ the pair
$-A,K$ contributes $-B$ in the first component. Hence
$$
        S'(0)=4(B-1),\qquad h'(0)=-1-B.
$$
At $q$ the new input from $p$ is $-iF_p=cy$. At $p$ the
waves $A,-A$ transport from $(-1,-1)$ and $R$ respectively.
Diffusion at the occupied $p$ now contributes $-2F_p$.
Including the inputs from §1.19.50 gives
$$
 F'_q=iB\bar\alpha+cy,\qquad
 F'_p=-2icy-i\alpha+\bar\alpha+imy .
$$
Only $F'_p$ depends on $m$, through **the measured wave
itself**. Its contribution from $R$ is $i\bar a F_R=imy$.

Differentiate $D_\alpha=[F_q,-ihF_p]$ at zero. We get
$$
 \begin{aligned}
 D_\alpha(0)&=cxy,\\
 D'_\alpha(0)&=-x^2+(Bc+c^2-1)y^2+
                    \big(m-2-c(3+B)\big)xy .
 \end{aligned}
$$
The comparison keeps only the mixed coefficient. Thus
$\Delta(0)=c$. For any desired rates $S'(0)=u$ and
$\Delta'(0)=v$, take
$$
             B=1+u/4,\qquad m=v+2+c(3+B).
$$
For example take $c=1$ and $B=2$. The wave grows at rate
$4$. With $m=8$ the comparison grows at rate $1$. Reverse
the sign of that one vertical input and the comparison
falls at rate $15$, with the whole horizontal future fixed.
Take $B=-2$ instead. The wave weakens at rate $12$ and
the same two choices give $\Delta'(0)=5,-11$ respectively.

What became of the sign rule of §1.19.52? There
$A$ and $p$ started empty. Here $r-s=S(0)=1$
and $\Delta(0)=c$. For $c\ne0$ the product
$(r-s)S(t)\Delta(t)$ keeps the sign of $c$ for
all sufficiently small positive times.

### 1.20. What can a row do at zero net work?

#### 1.20.1. Reverse the middle row

In §1.14.1 the effects of keeping a pair sum to $-2w_k$.
If the work $w_k$ at the pair vanishes, where did the effects go?

Take the shear of §1.14.2 with $a_1=a_{-1}=10$, so its horizontal
velocity at launch is $20e_x\cos y$. In the vertical rows
$(1,j,0)$ put
$$
  (c_0,c_1,c_2)=(10i,10\sigma,-10i),\qquad \sigma=\pm1 .
$$
Include conjugates and set all other coefficients to zero.
Both coasts are global. Every row starts with the same squared
amplitude in the two coasts. The middle receives
$-10i(c_0+c_2)=0$ in both.

Write $\lambda_j=1+j^2$. The equation along either coast is
$$
 c'_j=-\lambda_j c_j-10i e^{-t}(c_{j-1}+c_{j+1}).
$$
The launch rates $g_j=(|c_j|^2/2)'$ are therefore
$$
\begin{array}{c|rrr}
 \sigma & g_0 & g_1 & g_2\\ \hline
 +1 &-1100&-200&500\\
 -1 & 900&-200&-1500
\end{array}
$$
The two neighbours distinguish the launches at first order.
For the middle, $c'_1=-2c_1$. Differentiating once more gives
$c''_1=-196c_1+400$, since $c'_0+c'_2=40i-200i\sigma$.
Thus
$$
 g'_1=|c'_1|^2+\operatorname{Re}(\overline{c_1}c''_1)
      =-19200+4000\sigma .
$$
The distinction in the middle's squared amplitude comes at
second order. These are orders of right differentiation at the
same instant.

Now weight the rates by squared frequency as in §1.13.8.
Including the shear and both signs gives $Y=1800$, $D=6200$
and $P=8000\sigma$. The squared slope starts by rising at
$3600$ in the first coast and falling at $28400$ in the second.

#### 1.20.2. Measure the effect of one deletion

In §1.20.1 we compared the two signs of the middle pair.
Now delete that pair. The neighbours have only diffusion
left at launch, giving rates $-100$ and $-500$. Keeping the
pair adds $-1000\sigma$ and $1000\sigma$ respectively.
These changes cancel. With weights $1$ and $5$ and counting
conjugates, they give $2(-1000+5000)\sigma=8000\sigma$.[^middle_price]

[^middle_price]: Give only the launch sizes and the middle gain. They agree, so zero is the best shared prediction for this effect, with error $8000$ (§1.6.2). In the notation of §1.16.1 both transfers here are $1000\sigma$. The original one-sign cut in §1.41.1 would read $-2000\sigma$ and give away the sign. [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#middle_price)

For any attained state $u$ put $\lambda_k=|k|^2$. Let $u^{\setminus k}$
denote the state with the pair $\{k,-k\}$ removed. Use the
presence effect $D_{qk}(u)$ from §1.14.1, zero on the removed
pair. Define the redistribution at $k$ by
$$
 \mathcal R_k(u)=\sum_q(\lambda_q-\lambda_k)D_{qk}(u).
$$
It has a direct measurement,
$$
 \boxed{\mathcal R_k(u)=P(u)-P(u^{\setminus k}).}
$$
In our example deletion leaves $P=0$. The redistribution
at the middle pair is the whole $8000\sigma$ of §1.20.1.

To prove the formula use $\sum_q w_q=0$ in either state. In
$P=\sum_q\lambda_q w_q$ we may subtract $\lambda_k$ from
every weight. At $q=\pm k$ the new weight is zero. At every
other $q$ the difference of works is exactly $D_{qk}(u)$.
The sums of work and weighted work converge absolutely by
§1.13.1 and §1.13.8.

The measurement concerns the nonlinear term in
$Y'=2(P-D)$. Deleting the pair also changes $D$. That change
is excluded here. For different choices of $k$ we always
start again from the whole state $u$.

The reading varies continuously on every attained prefix.
Indeed $P$ pairs the velocity and its quadratic term with one
derivative on each. The velocity is continuous in $H^3$ and
the quadratic map from $H^3$ to $H^2$ is continuous.
Erasing the same two rows at every date is a bounded linear
operation on $H^3$. Apply the pairing before and after erasure.

#### 1.20.3. Sum the separate experiments

Count both signed keys of each pair. We claim
$$
 \sum_k\mathcal R_k=6P,\qquad
 \sum_q |(\lambda_q-\lambda_k)D_{qk}(u)|
       \le 6x_k\sqrt{YD},\qquad x_k=|u_k|.
$$
Write $y_q=|q|x_q$ and $z_q=|q|^2x_q$. By §1.14.7,
$$
 |D_{qk}(u)|\le x_k y_q(x_{k-q}+x_{-k-q}).
$$
For $p=k$ or $-k$ the reverse triangle inequality gives
$$
 |\lambda_q-\lambda_k|\le 2|q||p-q|+|p-q|^2 .
$$
Multiplying by $y_q x_{p-q}$ gives a bound of
$2z_q y_{p-q}+y_q z_{p-q}$. Each product has sum at most
$\sqrt{DY}$ by Cauchy–Schwarz. The two choices of $p$
give the claimed factor six. Summing also in $k$ is allowed
since $\sum_k x_k<\infty$.

To separate the weights, check the observer term on its own.
Multiplying the presence bound by $\lambda_q$ replaces
$y_q$ by $|q|^3 x_q$. For each $p$ this pairs with $x_{p-q}$
at cost at most $\|u\|_3\sqrt E$. The double sum with weight
$\lambda_q$ thus converges absolutely too.

Sum this term first over the changed pairs. By §1.15.7,
$\sum_k D_{qk}(u)=4w_q$. For the subtracted term sum first
over observers. By §1.14.1, $\sum_q D_{qk}(u)=-2w_k$.
Hence
$$
 \sum_k\mathcal R_k
   =\sum_q\lambda_q\,4w_q-\sum_k\lambda_k(-2w_k)=6P .
$$
The factor counts repeated use of the same interactions.
The sum of the separate changes is therefore different in
general from the change on removing a whole list at once.

#### 1.20.4. When must the squared frequencies be equally spaced?

Can every row have $w_k=0$ or $\mathcal R_k=0$ while $P>0$?
Return to the shear of §1.14.2 with just three vertical indices
$a,m,z$, ordered by $a^2<m^2<z^2$. Use
$$
 W_{nj}=\operatorname{Re}(\overline{c_n}(-i a_{n-j})c_j).
$$
Since $a_{-p}=\overline{a_p}$ we have $W_{jn}=-W_{nj}$.
Row $n$ receives $w_n=\sum_j W_{nj}$. Removing its pair
costs row $j$ the term $W_{jn}$. Hence, including both
observers $j$ and its conjugate,
$$
 \mathcal R_n=2\sum_j(n^2-j^2)W_{nj}.
$$

Put $x=W_{ma}$, $y=W_{zm}$ and $c=W_{za}$. Write
$d=m^2-a^2$, $e=z^2-m^2$. We get
$$
\begin{array}{c|rr}
 &w&\mathcal R/2\\ \hline
 a&-x-c&dx+(d+e)c\\
 m& x-y&dx+ey\\
 z& y+c&ey+(d+e)c
\end{array}
$$
The shear rows receive zero work. Thus
$P=2(dx+ey+(d+e)c)$, the sum of the last column.

Suppose the two readings have disjoint supports. Some entry
of the last column is nonzero, so the work there is zero.
The two other works are opposite and nonzero since $P>0$.
Both their entries in the last column must vanish.

Call the row with zero work $m$ temporarily, allowing signed
gaps $d,e$ in the table. Then $x=y$, and $x\ne0$ since the
middle entry of the last column is nonzero. Subtracting
the other two entries gives $(d-e)x=0$. Thus $d=e$. This
also puts $m$ strictly between the other squared frequencies,
so it is the original middle row.

#### 1.20.5. All the redistribution on shrinking rows

The squares $1,25,49$ are equally spaced. Take $a=1$, $m=5$,
$z=7$ in §1.20.4. Their squared frequencies are $2,26,50$.
The three differences of indices are distinct. We can set
the three transfers separately.

For $r>0$ take
$$
 (c_1,c_5,c_7)=(ir,r,-ir),\qquad
 (a_4,a_2,a_6)=(r,r,ir/2)
$$
and their conjugates. The first two transfers in the table
are $x=y=r^3$. The direct transfer from the first row to
the last has the opposite sign, $c=-r^3/2$. It spans twice
the gap. Thus
$$
\begin{array}{c|rr}
 j & w_j/r^3 & \mathcal R_j/r^3\\ \hline
 1& -1/2&0\\
 5&0&96\\
 7&1/2&0
\end{array}
$$
The shear rows and all empty rows have $w_k=0$.
Consequently **each** key with nonzero work has zero
redistribution. No cancellation between those keys is needed.

For any state, $\mathcal R_k\ne0$ implies $x_k>0$ by
§1.20.3 and hence $k\ne0$ by the zero mean. In this example
every such row is shrinking, since $g_k=-\lambda_k x_k^2<0$.

At launch the totals of §1.13.8 are
$$
 Y=214r^2,\qquad D=7552r^2,\qquad P=48r^3 .
$$
**Where is the rest of $6P$?** The two signs of vertical
row 5 give $192r^3$. Erase the shear pairs at $4,2,6$
in separate copies. This removes $x,y,c$ respectively
from §1.20.4, leaving $P/r^3$ equal to $0,0,96$.
Subtract each from 48 as in §1.20.2. Counting both signs
the shear rows give $2(48+48-48)r^3=96r^3$. Together
we have $288r^3=6P$.

Given $M\ge0$, take $r=158+5M$. Then
$P-D>M(1+Y)$. The coast is global for every $r$.
The construction varies the launch. What would it take to
repeat such a separation late in a single coast?

#### 1.20.6. How much can a chosen set contribute?

Suppose the unforced coast from $a$ has a finite endpoint
$H$. We use only attained dates $s<H$. For any set $S$
of signed keys, possibly infinite, put
$$
 X(S)=\sum_{k\in S}x_k,\qquad
 A(S)=\sum_{k\in S}|\mathcal R_k|.
$$
The bound in §1.20.3 and $2uv\le u^2+v^2$ give, for $L\ge1$,
$$
 2L A(S)\le12L X(S)\sqrt{YD}
       \le6\big(D+L^2X(S)^2Y\big).
$$

Fix also $B\ge0$. By §1.15.6, for every sufficiently large
integer $N$ there is a date $s$ with
$$
\begin{gathered}
 H-1/(2N)\le s<H-1/N^2,\qquad Y(s)<N/16384,\\
 P-D>(1+L^2 B)N(1+Y).
\end{gathered}
$$
At that date, simultaneously for all $S$,
$$
 \boxed{ X(S)^2\le BN\quad\Longrightarrow\quad
              2L A(S)<6P. }
$$
The right side is the signed total. On the left we took
absolute values before adding. In particular, if the keys
with zero work supply a fraction $1/(2L)$ of the total,
their amplitudes must sum to more than $\sqrt{BN}$.

For a list of at most $CN$ keys, Cauchy–Schwarz gives
$X(S)^2\le CN E(a)$ since $E$ decreases. Take $B=C E(a)$.
The list can depend on the entire present state. This bounds
the sum of its individual deletion experiments. For a single
experiment erasing many rows together see §1.13.10.

#### 1.20.7. Choose the date away from every boundary

There is a further choice in §1.20.6. We can require that
**every** row with $w_k(s)=0$ has $w_k(t)=0$ on an open
interval about $s$. The interval may depend on the row.

Fix $N$ and a date supplied by §1.20.6. Work on the attained
prefix ending at $T=H-1/N^2$. The functions $Y,D$ are
continuous there by continuity in $H^3$, and $P$ is continuous
by the pairing in §1.20.2. The two strict inequalities for
the rise persist on a nonempty open interval to the right
of our date, still before $T$.

For each key $k$ put
$$
 Z_k=\{t\in[0,T]\mid w_k(t)=0\}.
$$
The coefficient and its quadratic input are continuous,
so $Z_k$ is closed in the real line. Its boundary has empty
interior. By the Baire category theorem the intersection
$$
              \bigcap_k(\mathbb R\setminus\partial Z_k)
$$
is dense, since there are only countably many keys. Choose
$s$ from this intersection in the open interval of strict
rise. If $s\in Z_k$, it belongs to the interior of $Z_k$.
All the estimates of §1.20.6 apply at this new date.

For a row with zero work there, the squared amplitude obeys
$$
       (|u_k|^2)'=-2\lambda_k|u_k|^2
$$
throughout its own interval. This is the heat equation for
the squared amplitude alone. The component of $B_k$ perpendicular
to $u_k$ in the real inner product can still turn the velocity.

#### 1.20.8. Which rows had to grow earlier?

Fix a date $0<b<H$ and save $v=S_ba$. Choose $L\ge1$.
For large $N$ our rapid rise is later than $b$. At its date
$s$, write $u=S_sa$ and choose any list $F$ of at most $N$
keys. Set
$$
 S=F\cup\{k\mid |u_k|\le\sqrt N\,|v_k|\}.
$$
Cauchy–Schwarz on the list and direct summation elsewhere give
$$
 X(S)\le\sqrt{N E(a)}+\sqrt N\sum_k|v_k|.
$$
Thus in §1.20.6 we can fix
$$
             B=2\left(E(a)+\Big(\sum_k|v_k|\Big)^2\right)
$$
before choosing $N$. Choose $s$ as in §1.20.7. We have
$2L A(S)<6P$ for every such list.

Some $k$ outside $S$ must have $\mathcal R_k>0$. Otherwise
the signed total would be at most $A(S)$. This key satisfies
$$
 |u_k|>\sqrt N\,|v_k|,\qquad
 g_k(S_r a)>0\quad\text{for some }b\le r<s .
$$
Indeed the squared amplitude has increased since $b$. If
its right derivative were everywhere nonpositive on $[b,s)$,
it could only have decreased or stayed constant.

For any such key with $w_k(s)=0$, continuity of $\mathcal R_k$
and the choice of date give a whole interval about $s$ where
$$
             w_k=0,\qquad \mathcal R_k>0,\qquad g_k<0 .
$$
The growth date may depend on the row. Can one row grow
earlier and then spend an interval decreasing in squared
amplitude at precisely the heat rate while its removal
lowers production?

#### 1.20.9. How small can the work be?

Keep $b,L,N,s$ from §1.20.8. Set aside the keys satisfying
both of the following conditions.

* The row had $g_k>0$ at some date in $[b,s)$.
* On an open interval about $s$ it has $w_k=0$ and
  $\mathcal R_k\ne0$ throughout.

In the second condition either sign of $\mathcal R_k$ is
allowed. The row is shrinking there by §1.20.5.

Choose any set $J$ of the remaining keys and any finite
nonnegative scales $c_k$. For all sufficiently small $\delta>0$,
$$
 2L\sum_{\substack{k\in J\\ |w_k(s)|\le\delta c_k}}
                  |\mathcal R_k(s)|<6P(s).
$$
For example $c_k=\lambda_k|u_k|^2$ compares work with the
viscous loss on that row.

First take $\delta=0$. Any contributing key with
$|u_k|>\sqrt N\,|v_k|$ grew earlier. Its zero work persists
on an interval by §1.20.7, and its nonzero redistribution
persists by continuity. We would have set it aside. Hence
§1.20.8 with $F$ empty gives the strict bound. Now let
$\delta\downarrow0$. Each summand tends to the one for
$\delta=0$, and §1.20.3 gives an absolutely summable bound.
The strict inequality persists. The tolerance may depend on
the date, the set and the scales.

What would exclude the keys set aside? It would suffice for
each scalar $t\mapsto w_k(S_ta)$ to be real analytic on
$(0,H)$. Vanishing on the later interval would force it to
vanish at the earlier growth date, where $w_k\ge g_k>0$.
We will prove this analyticity on any unforced coast. First
we check why earlier growth matters.

#### 1.20.10. Keep the whole history of one row

The two conditions in §1.20.9 play different roles. Drop
the requirement of earlier growth. Can a row follow heat on
an interval and still change production throughout it?

Return to the two global coasts of §1.20.1. This time watch
the horizontal pair at $h=(0,1,0)$ and $-h$. In both coasts
the velocity is the sum of $20e^{-t}e_x\cos y$ and a vertical
field independent of $z$, as in §1.14.2. In particular no
velocity has a $y$ component. Put the derivative on the
output as in §1.1.4. Every input to $h$ contains a factor
$h\cdot u_p=0$. Hence in both coasts, for all $t\ge0$,
$$
 B_h(t)=0,\qquad u_h(t)=10e^{-t}e_x,\qquad w_h(t)=0 .
$$
Here $B_h$ denotes the coefficient of $B(u,u)$. The middle
identity follows by integrating the row equation.

Erase this pair from the state at any date. Only a vertical
field independent of $z$ remains. Its self-advection vanishes,
so its production is zero. Consequently
$$
             \mathcal R_h(t)=P(t).
$$
At launch the two values are $8000$ and $-8000$. By continuity
they retain opposite signs on a common interval of positive
length. Even the complete history of the coefficient and its
input fails to determine which sign we see in the deletion
experiment.

The horizontal row has been shrinking from the start. We now
restore the requirement of earlier growth. It will rule out
the later interval of zero work altogether.

#### 1.20.11. Bound the rows before choosing a restart

Consider any unforced coast $u(t)=S_ta$ on $0\le t<H$.
Here $H$ need not be a maximal time. We shall prove that
each $u_k$ is real analytic on $(0,H)$ by continuing it to
complex times near each interior date.

Fix an attained $T<H$ and bound $\|u(t)\|_3$ by $C$ on
$[0,T]$. This uses continuity in §1.1.1. The product estimate
of §1.3.7 gives $\|B(u,u)\|_2\le64C^2$, hence for $k\ne0$
$$
                  |B_k(t)|\le64C^2/|k|^2 .
$$
With $\lambda_k=|k|^2$, integration from any $b\ge0$ gives
for $0\le x\le T-b$
$$
 u_k(b+x)=e^{-x\lambda_k}u_k(b)
      +\int_0^x e^{-(x-y)\lambda_k}B_k(b+y)\,dy .
$$
Indeed multiply the row by $e^{x\lambda_k}$ and integrate
its continuous right derivative.

First use $b=0$. The integral of the exponential alone is
at most $1/\lambda_k$ for $k\ne0$. Thus one sequence works
over the entire prefix,
$$
 |u_k(t)|\le A_k=|a_k|+64C^2/|k|^4\quad(k\ne0),
 \qquad A_0=0,\qquad m=\sum_k A_k<\infty .
$$
Summability follows from §1.1.4. We can now choose the length
of a short time interval using $m$ alone, and move its starting
point $b$ to put the date of interest inside it.

#### 1.20.12. Recover one derivative on a complex disc

For a complex array $v$ use the quadratic expression
$$
 Q_k(v)=\Pi_k\sum_p(-i\, k\cdot v_p)v_{k-p},\qquad Q_0=0 .
$$
This agrees with $B_k$ on the coast by incompressibility.
The dot product shown is linear in $v_p$. For the complex
calculation we impose no relation between opposite keys.

Starting at $b$, define one iteration by
$$
 (\Phi v)_k(z)=e^{-z\lambda_k}u_k(b)+
 z\int_0^1 e^{-(1-s)z\lambda_k}Q_k(v(sz))\,ds .
$$
For real $z=x$ the path $v(x)=u(b+x)$ satisfies this
equation by $y=sx$ in §1.20.11.

Take $D_R=\{z\in\mathbb C\mid |z-R|<R\}$ with $R>0$.
Its real diameter is $(0,2R)$ and $sz\in D_R$ for
$0<s\le1$ and $z\in D_R$. Moreover
$$
           |z|^2<2R\,\Re z .
$$
Choose $\eta>0$ with $2R\le\eta^2$. If the input to the
integral is bounded by $|Q_k(v(sz))|\le |k|D_k$, the whole
integral term, including $z$, has length at most $\eta D_k$.
Indeed, for $k\ne0$ put $y=\lambda_k\Re z>0$. Then
$$
 |z|\,|k|\int_0^1 e^{-(1-s)y}\,ds
 \le\eta\sqrt y\min(1,1/y)\le\eta .
$$
This estimate holds up to arbitrarily large frequencies and
for rays approaching the imaginary axis inside the disc.

#### 1.20.13. One summable bound for all the iterates

For nonnegative sequences write $(F*G)_k=\sum_p F_pG_{k-p}$.
If $|v_p|\le M_p$ for every $p$, then
$$
            |Q_k(v)|\le |k|(M*M)_k
$$
since projection does not increase length. By §1.20.12
the bound needed for the next iterate is $A+\eta M*M$.
Here $A$ already bounds the starting state at any restart.

Choose $\eta>0$ so that $\eta m\le1/8$ and set
$$
 M^{(0)}=A,\qquad M^{(n+1)}=A+\eta M^{(n)}*M^{(n)} .
$$
The entries are nondecreasing, by induction from $M^{(1)}\ge A$.
If the current sum is $p$,
the next sum is $m+\eta p^2$, since every ordered pair
occurs once in the convolution. Thus $p\le2m$ implies
$m+\eta p^2\le2m$.

Let $M$ be the entrywise limit. Each finite partial sum
is at most $2m$, so $M$ is summable. Passing to the limit
in each convolution, dominated by $M*M$, gives
$$
           A+\eta M*M\le M,\qquad \sum_k M_k\le2m .
$$
It follows that the iterations of $\Phi$ starting at the
zero array all satisfy $|v_k(z)|\le M_k$ on $D_R$ and
at zero. The same bound holds for the given real path
on the diameter whenever $b+2R\le T$.

#### 1.20.14. Integrate from the edge of the disc

Each iteration preserves continuity on $D_R\cup\{0\}$ and
holomorphy on $D_R$, row by row. To see this, assume both
properties for $v$. In $Q_k(v)$ the summands have them and
their lengths are bounded by $|k|M_p M_{k-p}$. The sum
converges uniformly by §1.20.13, so it has both properties.

There is a point to check in the integral. Its starting
point $0$ is on the boundary. For fixed $k$ put
$$
 f(z)=e^{z\lambda_k}Q_k(v(z)),\qquad
 F(z)=z\int_0^1 f(sz)\,ds .
$$
The function $f$ is bounded, say by $C_k$, since $\Re z<2R$
and $k$ is fixed. Thus $|F(z)|\le |z|C_k$, giving continuity
at zero.

Inside the disc $f$ has a holomorphic primitive $G$, taken
component by component. For $0<\theta\le1$,
$$
 z\int_\theta^1 f(sz)\,ds=G(z)-G(\theta z).
$$
The right side is holomorphic in $z$. It differs from $F(z)$
by at most $2R C_k\theta$ throughout the disc. Hence $F$ is
holomorphic there by uniform convergence. There was no need
to give $G$ a value at zero.

Finally $(\Phi v)_k(z)=e^{-z\lambda_k}(u_k(b)+F(z))$.
This proves the assertion, beginning with the zero array.

#### 1.20.15. Identify the motion on the real diameter

Suppose $v,\widetilde v$ satisfy the bound $M$ and differ
by at most $d$ in every row, throughout the disc. Change
the two factors in the convolution one at a time. Then
$$
 |Q_k(v)-Q_k(\widetilde v)|
 \le |k|d\sum_p(M_p+M_{k-p})
 =2|k|d\sum_p M_p .
$$
By §§1.20.12–13 the difference after one iteration is at most
$$
             2\eta d\sum_p M_p\le4\eta m d\le d/2 .
$$
The argument works unchanged on the real diameter alone.
The value at the single integration point $s=0$ has no effect.

Starting from zero, the first difference is bounded by
$\sum_p M_p$. Successive differences decrease geometrically,
so each row has a uniform limit, holomorphic by §1.20.14.
On the real diameter compare each iterate directly with
$x\mapsto u(b+x)$. This path satisfies the same integral
equation and its initial discrepancy from the zero iterate
is at most $\sum_p M_p$. After $n$ iterations the discrepancy
is at most $2^{-n}\sum_p M_p$. Thus the complex limit agrees
with the prescribed coast there.

Given $0<t<H$, first choose $t<T<H$ and obtain $m$ from
§1.20.11. Choose $\eta>0$ with $\eta m\le1/8$, then
$$
       0<R<\min(t,T-t,\eta^2/2),\qquad b=t-R .
$$
The centre of the disc now corresponds to $t$. Restriction
to the real diameter proves real analyticity of $u_k$ at $t$.

#### 1.20.16. When one zero gives the whole history

On the real time axis the squared amplitude is a real
quadratic polynomial in the real and imaginary parts of
the coefficient. It is real analytic by §1.20.15. From the
row equation,
$$
           w_k(t)=\tfrac12 (|u_k(t)|^2)'
                         +\lambda_k|u_k(t)|^2 .
$$
The right derivative used for the coast agrees here with
the derivative of the analytic function. Thus $w_k$ is
real analytic on $(0,H)$.

If this work vanishes on any open subinterval, it vanishes
on $(0,H)$ by the identity theorem and at zero by continuity.
Then $g_k=-\lambda_k|u_k|^2\le0$ throughout. In particular
a row that grew at any date cannot later spend an interval
decaying at precisely the heat rate in squared amplitude.

If the work is ever nonzero, its interior zeros are isolated. There are only finitely
many on each compact subinterval of $(0,H)$, since an
accumulation point there would force identical vanishing.
Thus there are at most countably many such dates for this
key, and still at most countably many on taking their union
over all keys. Outside this union, simultaneously for every
row,
$$
         w_k(s)=0\quad\Longrightarrow\quad
         w_k(t)=0\quad(0\le t<H).
$$
The same implication holds at every date selected in
§1.20.7 by the open interval obtained there for each zero.

This conclusion concerns work within one unforced coast.
It gives no sign for the effect of deleting the row, as
§1.20.10 shows. It makes no assertion across a kick.

#### 1.20.17. Choose the tolerance before the list

Suppose again that the unforced coast stops at finite $H$.
Fix $0\le b<H$ and $L\ge1$. For all sufficiently large $N$
choose the date $s$ of §1.20.8 with $2L$ in place of $L$.
The argument there also allows $b=0$ since the launch has
summable coefficients. Write $u=S_sa$ and $v=S_ba$.

Choose any finite nonnegative scales $c_k$ after seeing the
state. For every sufficiently small $\delta>0$ and **every**
list $F$ of at most $N$ signed keys put
$$
 \begin{aligned}
 S_F&=F\cup\{k\mid |u_k|\le\sqrt N\,|v_k|\},\\
 Z_\delta&=\{k\mid |w_k(s)|\le\delta c_k\}.
 \end{aligned}
$$
Then, with $A$ the sum of absolute deletion effects in §1.20.6,
$$
                2L A(S_F\cup Z_\delta)<6P(s).
$$

Indeed §1.20.8 gives $4L A(S_F)<6P(s)$ for all the lists.
By §1.20.16 no keys need be set aside in §1.20.9. Use all
keys there to get $4L A(Z_\delta)<6P(s)$. This second bound
makes no reference to $F$. Add the bounds and divide by two.

If no key outside the union had $\mathcal R_k(s)>0$, the
signed total $6P(s)$ could be at most $A(S_F\cup Z_\delta)$,
contradicting the bound. Take a key with positive redistribution
outside the union. It satisfies all three conditions
$$
 \mathcal R_k(s)>0,\qquad |w_k(s)|>\delta c_k,\qquad
 g_k(r)>0\ \text{for some }r\in[b,s).
$$
The last follows from §1.20.8. The sign of the present work
remains undecided. Even with $c_k=\lambda_k|u_k|^2$, can we
take a single positive tolerance as the dates approach $H$?

#### 1.20.18. How recently did the same row do positive work?

In §1.20.17 we could name a row with positive redistribution
and nonzero work at $s$. Somewhere earlier it had gained
squared amplitude. Can we locate a substantial supply of work
on that row shortly before $s$?

First take any attained interval $[b,s]$ on one unforced coast.
Fix a key $k$, write $\lambda=|k|^2$, $U(t)=|u_k(t)|^2$ and suppose
$$
              e^{-\lambda(s-b)}U(b)<U(s)/2 .
$$
This test uses half the heat rate for squared amplitude.
At the full rate the row equation gives
$$
 U(s)-e^{-2\lambda(s-b)}U(b)
       =2\int_b^s e^{-2\lambda(s-t)}w_k(t)\,dt .
$$
Indeed differentiate $e^{2\lambda(t-s)}U(t)$ and integrate its
continuous right derivative. Since $e^{-2\lambda(s-b)}\le
e^{-\lambda(s-b)}$, the signed integral with its factor two
exceeds $U(s)/2$.

To locate the work, use the slower rate again. Put
$$
         f(t)=e^{\lambda(t-s)}\big(U(t)-U(s)/2\big).
$$
Then $f(s)=U(s)/2>\max(0,f(b))$. Choose a level strictly
between this maximum and $f(s)$. By continuity the last visit
to the level exists. From there to $s$ the function stays
positive. By the secant argument of §1.13.8 it has a positive
right derivative at some $t$ in this last stretch, strictly
before $s$. At that instant, substituting $U'=2w_k-2\lambda U$
gives
$$
 0<e^{\lambda(s-t)} f'_+(t)
   =2w_k(t)-\lambda\big(U(t)+U(s)/2\big).
$$
Thus on this same row we have
$$
 \boxed{\quad w_k(t)>\lambda\big(U(t)/2+U(s)/4\big),\qquad
              U(z)>U(s)/2\quad(t\le z\le s).\quad}
$$
In particular $w_k(t)>\lambda U(s)/2$. The bound alone
does not settle the sign of $U'(t)$.

#### 1.20.19. Use the earlier slope or the earlier energy

Keep $0\le b<s$ and put $d=s-b$, $\lambda_k=|k|^2$.
Group together the rows on which the test of §1.20.18 fails,
$$
 T=\{k\mid |u_k(s)|^2/2\le e^{-\lambda_k d}|u_k(b)|^2\}.
$$
Take an integer $m\ge1$ with $d\ge2/m^2$. For the sum of
amplitudes at $s$ we claim
$$
       X(T)^2\le104m\min\{m^2 E(b),Y(b)\}.
$$

Omit the zero key since the mean vanishes. Write
$W_k=e^{-\lambda_k d/2}$. Then $W_k\le1$ and
$\lambda_k W_k\le m^2$ by $e^x\ge x$ at $x=\lambda_k d/2$.
Split at the cube $|k|_\infty\le m$. By §1.13.7,
$$
 \sum_{k\ne0}\frac{W_k^2}{\lambda_k}
 \le \sum_{\rm inside}\frac1{\lambda_k}
      +m^2\sum_{\rm outside}\frac1{\lambda_k^2}
 \le 26m+26m .
$$
The same split gives
$$
 \sum_{k\ne0}W_k^2
 \le m^2\sum_{\rm inside}\frac1{\lambda_k}
      +m^4\sum_{\rm outside}\frac1{\lambda_k^2}
 \le 52m^3 .
$$

On $T$, $|u_k(s)|\le\sqrt2\, W_k |u_k(b)|$.
Pair $W_k/|k|$ with $|k||u_k(b)|$ by Cauchy–Schwarz.
This gives $X(T)^2\le104mY(b)$. Pair $W_k$ with
$|u_k(b)|$ instead to get $104m^3 E(b)$. Both estimates
use one common earlier date for all the rows.

#### 1.20.20. How far back must we look?

Assume a finite stop $H$. Fix $0\le r<H$ and $L\ge1$.
Use §1.20.17 with earlier date $r$ and factor $2L$. For
each sufficiently large $N$ choose $s$, then the scales,
then any sufficiently small positive tolerance. For every
list $F$ of at most $N$ signed keys we have
$4L A(S_F\cup Z_\delta)<6P(s)$.

Now choose any $b\ge0$ and integer $m\ge1$ satisfying
$$
 s-b\ge 2/m^2,\qquad
 (2L)^2\cdot104m\min\{m^2 E(b),Y(b)\}\le N .
$$
For $T$ of §1.20.19 we have $(2L)^2 X(T)^2\le N$.
Our visit has $P-D>N(1+Y)$. Thus the first estimate in
§1.20.6 gives $4L A(T)\le6(D+NY)<6P$. Adding,
$$
             2L A(S_F\cup Z_\delta\cup T)<6P .
$$
As in §1.20.17 a key outside this union has positive
redistribution. **That very key** passes the work test
at $s$, grew since $r$ and satisfies §1.20.18 on $[b,s]$.
The tolerance works for every admissible window. The key
can depend on the window and the list.

Take $b=s-2/m^2$. Since $E(b)\le E(0)$, choosing
$m=\lfloor cN^{1/3}\rfloor$ with a sufficiently small
fixed $c>0$ gives a window of order $N^{-2/3}$.
For a shorter window try $m=\lfloor c\sqrt N\rfloor$.
If $Y(b)\le K\sqrt N$ for a fixed $K>0$ and
$104(2L)^2 cK\le1$, the window now has length at most
$8/(c^2 N)$ once $c\sqrt N\ge2$. Both choices give $b\ge0$
eventually since $s\to H>0$.

Can we locate the work within $C/N$ of the visit without
the extra slope hypothesis? Even this would leave open
the sign and a uniform tolerance for the work at $s$.

### 1.21. What if we let go just before the stop?

#### 1.21.1. Keep the date and move the switch

A forced motion reaches every date before $H>0$. At each of
those dates we could turn the force off. Could **every** one
of the resulting coasts last forever and the forced motion still
miss $H$?

Keep the original force $g$ prescribed and continuous in $H^5$
through $H$. At an attained date $s<H$ release from $u(s)$
and give the coast just $h=H-s$ units of time. Put
$$
 R_s=\int_s^H X(g(t))\,dt,\qquad
 D_s=K_h1(u(s)),\qquad X=W_{-1}.
$$
Thus $D_s$ is the discount of the coast **up to the original
date** $H$. It is zero by convention if the coast misses that
date (§1.2.5). A positive $D_s$ still allows a stop later.
Indeed $G(u(s))\le D_s$ by §1.1.2.

We shall prove a distinction visible on the shrinking interval
alone.

* If the forced motion reaches $H$, then $D_s\to1$ as $s\uparrow H$.
* If it misses $H$, then at every earlier release
  $D_s\le(eR_s/2)^4$. In particular $D_s\to0$.

In the second case a coast that gets to $H$ must spend at least
$4\log(2/(eR_s))$ in action during those $h$ units of time,
however much more action it might spend later.

The second bound will use just one attained $s$ at a time.
We do not need the assumption of arrival at every earlier date
to test for arrival from a single release. The proof starts by
asking how far the two velocities can separate while both exist.

#### 1.21.2. Follow the separation alone

Reset the clock at $s$. Use $V$ for the coast and $U(t)=u(s+t)$
for the forced motion. Work on a common attained interval
$[0,b]$. Set
$$
\begin{aligned}
 a(t)&=W_0(V(t)), &r(t)&=X(g(s+t)),\\
 I(t)&=\int_0^t a^2, &w(t)&=\exp[-I(t)/4].
\end{aligned}
$$
Write $x,y,z$ for $W_{-1},W_0,W_1$ of $U-V$. They start at zero.
Section 1.1.5 gives, with $D^+$ the upper right derivative,
$$
 D^+x\le ay+y^2/2+r-z,\qquad y^2\le xz .
$$
Here the force enters the difference with a plus sign. Expand
the nonlinear term about $V$, so that $a$ belongs to the coast.

Section 1.1.6 paid for the change in the discount as well. For
the separation alone try $F(x)=xe^{-x/2}$. While $x\le2$ put
$c=1-x/2$. Then
$$
 c(ay+y^2/2+r-z)\le c(ay-cz)+cr\le a^2x/4+cr .
$$
For $x>0$ multiply the second inequality by $x$ and use
$(cy-ax/2)^2\ge0$ and $y^2\le xz$. At $x=0$ we have $y=0$.

Since $F'(x)=ce^{-x/2}$ and $w'=-a^2w/4$, this gives
$D^+(wF(x))\le wr$. To justify the chain estimate use the
tangent to $F$ at $x(t)$. It bounds $F$ above on $[0,2]$ since
$F''(x)=(x/4-1)e^{-x/2}\le0$ there, and its slope is nonnegative.
Integrating as in §1.1.5 gives, provided $x\le2$ throughout,
$$
 w(b)F(x(b))\le P(b),\qquad P(b)=\int_0^b w(t)r(t)\,dt .
$$

#### 1.21.3. What must happen while both runs exist?

Suppose $V$ reaches $h$. We first show that a single bound
$x\le\theta$ with $0<\theta<2$ on every attained forced prefix
through time $h$ suffices for the forced run to reach $h$ too.

Put $c_0=1-\theta/2$. In §1.21.2 use
$$
 y^2\le\theta z,\qquad
 ay\le c_0z/2+\theta a^2/(2c_0).
$$
Integrate the difference inequality to any attained $b\le h$.
Since $x(0)=0$ and $x(b)\ge0$,
$$
 \int_0^b z\le\frac{\theta}{c_0^2}I(h)+\frac{2}{c_0}R_s .
$$
Using $W_0(U)^2\le2a^2+2y^2$ we get
$$
 \int_0^b W_0(U)^2
 \le\left(2+\frac{2\theta^2}{c_0^2}\right)I(h)
       +\frac{4\theta}{c_0}R_s .
$$
One positive lower bound on the forced discount now works for
every prefix. Section 1.3.16 gives arrival. The shifted force is
continuous through $h$, and the resulting arc joins the original
motion at $s$.

Consequently, if the forced run misses $H$, **every** level
$0<\theta<2$ must be reached by $x$ at some common attained
time strictly before $h$. Indeed some attained prefix exceeds
$\theta$. It ends before $h$ and continuity gives a first contact
$b$ on it. At that time
$$
 x(b)=\theta,\qquad w(b)\theta e^{-\theta/2}\le P(b)
$$
by §1.21.2. Uniqueness (§1.3.5) identifies the forced motion
up to that contact. Only the coast is used at $h$.

#### 1.21.4. How much action must fit before the date?

Continue to suppose that the coast reaches $h$. The weight
$w$ decreases or stays constant and $P$ increases or stays
constant. Thus if the forced motion misses $H$, §1.21.3 gives
$$
 w(h)\theta e^{-\theta/2}\le P(h)\qquad(0<\theta<2).
$$
Let $\theta$ increase to two. We obtain
$$
 \frac{2}{e}\exp[-I(h)/4]
 \ \le\ \int_0^h e^{-I(t)/4}X(g(s+t))\,dt
 \ \le\ R_s .
$$
In particular $P(h)<2w(h)/e$ suffices for forced arrival.

The middle quantity distinguishes two orders of events.
Divide by $w(h)$. A unit of force size at $s+t$ now carries
a factor
$$
 \exp\!\left[\frac14\int_t^h W_0(V(r))^2\,dr\right].
$$
Only the coast action **after** that instant and up to $h$
enters this factor. The comparison with $R_s$ loses this
information.

The left side is positive. Thus $R_s=0$ already rules out a
miss when the coast reaches $h$. For $R_s>0$ take logarithms
under the same hypothesis of a forced miss to obtain
$$
 I(h)\ge4\log\frac{2}{eR_s}.
$$
Equivalently $D_s=e^{-I(h)}\le(eR_s/2)^4$. If the coast itself
misses $h$, the same bound on $D_s$ holds by the zero convention.
We make no estimate of a velocity there.

If the forced motion misses $H$ and $X(g)\le K$ with $K>0$,
any coast that reaches $h$ must spend at least $4\log(2/(eKh))$
on its first $h$ units of time.
A constant force size bound is available by continuity on $[0,H]$
and §1.1.4.

#### 1.21.5. One release can settle arrival

Now suppose the forced run reaches $H$. Take its last piece,
from $s$ to $H$, as the reference for the coast from $u(s)$.
The starting states agree. Its residual is $g$ on that piece
and the reference discounts are at most one. Use (3) of
§1.2.5 with the constant test one to get
$$
 |D_s-q_u(s,H)|\le3R_s .
$$
This inequality allows the possibility that the coast misses
$H$. But $R_s\to0$ and $q_u(s,H)\to1$ by continuity of the
integrands on the attained interval. Hence $D_s\to1$. All
sufficiently late releases reach $H$.

Combining this with §1.21.4 gives a test for any initial
state and any prescribed force as in §1.21.1.
$$
\begin{aligned}
 &\text{The forced motion reaches }H\\
 &\quad\Longleftrightarrow\quad
 \text{at some attained }0\le s<H,\quad D_s>(eR_s/2)^4 .
\end{aligned}
$$
Indeed at arrival the strict inequality holds for all
sufficiently late $s$. In the reverse direction any single
such $s$ excludes a miss. A failed test at one date is
inconclusive.

If the forced motion reaches every earlier date but misses
$H$, §1.21.4 gives $D_s\to0$. Even if $G(u(s))>0$ at every
release, each of these global coasts must spend a growing
amount of action in a shrinking time. Can the coasts from
successive points of **one and the same forced motion** all
do this? We have not excluded it. Nor does the arrival test
decide whether $G(u(H))>0$ when $H$ is attained.

#### 1.21.6. Move the switch along one motion

Take a forced motion reaching every $s<H$. Suppose each
release reaches $H$. Compare switching at $s$ with switching
at $r$, where $0\le s\le r<H$. What changes **from $r$ on**?

At $r$ the earlier coast has reached $S_{r-s}u(s)$, while the
force has taken the other run to $u(r)$. Give both states the
same time $H-r$ to coast. The two readings are
$$
 Z_{s,r}=K_{H-r}1(S_{r-s}u(s)),\qquad D_r=K_{H-r}1(u(r)).
$$
By splitting the earlier coast at $r$ (§1.1.2 and §1.2.5),
$$
 0<D_s=\exp[-I_s(r-s)]Z_{s,r}\le Z_{s,r}\le1 ,
$$
where $I_s$ counts coast action from the switch at $s$.

Measure cost on any nonincreasing scale $C$ on $(0,1]$ with
$C(d)\to\infty$ as $d\downarrow0$. For instance $C(d)=-\log d$
counts action. Charge only the increase from delaying the switch,
$$
 L(s,r)=\max\{0,C(D_r)-C(Z_{s,r})\}.
$$
Since $C(Z_{s,r})\le C(D_s)$, every finite list
$0\le s_0\le\cdots\le s_n<H$ satisfies
$$
 \sum_{i=0}^{n-1} L(s_i,s_{i+1})
 \ \ge\ C(D_{s_n})-C(D_{s_0}) .
$$

Fix $s_0$. If the forced motion misses $H$, then $D_{s_n}\to0$
as $s_n\uparrow H$. Given any budget, **every** list ending
sufficiently late exceeds it, however finely we divide the
interval. This says nothing about the size of any one increase.

Could we bound the sum on even one sequence of lists from
that fixed start ending arbitrarily late? It would suffice to
compare the particular pairs of states above. They all come
from a single prescribed force.

#### 1.21.7. Make two cuts before the date

What if we read a release before $H$? For $0\le s\le r\le t\le H$
write
$$
 D(s,t)=K_{t-s}1(u(s)).
$$
Assume the forced motion reaches $r$. We claim
$$
 |D(s,t)-D(s,r)D(r,t)|\le3\int_s^r X(g(v))\,dv .
$$
Neither coast needs to succeed. Even the forced motion after
$r$ is absent from the proof.

Use $\phi=K_{t-r}1$ and the test
$\psi(a)=|\phi(a)-\phi(u(r))|$. By §1.2.6, $\phi$ is stable.
So is $\psi$ by the reverse triangle inequality and the range
$[0,1]$. Compare the coast from $u(s)$ with the forced motion
on $[s,r]$ by (3) of §1.2.5. The reference term vanishes since
$\psi(u(r))=0$. This bounds $K_{r-s}\psi(u(s))$ by the right
side of the claim.

If the coast reaches $r$, splitting it there gives
$$
 K_{r-s}\psi(u(s))=D(s,r)|\phi(S_{r-s}u(s))-D(r,t)|,
$$
exactly the left side. Otherwise $D(s,r)=D(s,t)=0$.

Suppose again that the forced motion reaches every date before
$H$. Cut when the fraction $b$ of the time from $s$ to $H$
remains, at $r_b(s)=H-b(H-s)$. Suppose the limits
$$
 f(b)=\lim_{s\uparrow H}D(s,r_b(s))\qquad(0<b\le1)
$$
exist. Make a second cut at $r_c(r_b(s))=r_{bc}(s)$.
Since $r_b(s)\uparrow H$ and the impulse between the first two
switch dates tends to zero, our estimate gives
$$
 f(bc)=f(b)f(c)\qquad(0<b,c\le1).
$$
Here we used the full limit at the second switch date. A limit
along one chosen sequence of first switches need not supply it.

#### 1.21.8. Which shapes can persist?

The fraction $b$ in §1.21.7 measures time **left**. At $b=1$
the coast has run for zero time, so $f(1)=1$. Everywhere on
$(0,1]$ we have $0\le f\le1$. There are just two possibilities.

* $f(b)=0$ whenever $0<b<1$.
* $f(b)=b^\alpha$ for $0<b\le1$, with one $\alpha\ge0$.

If $f(a)=0$, take any $0<b<1$. Choose $n$ with $b^n<a$.
Then $f(b)^n=f(a)f(b^n/a)=0$.

Otherwise put $A(x)=-\log f(e^{-x})$ for $x\ge0$.
By §1.21.7 this function is nonnegative and additive, hence
nondecreasing. For $m=\lfloor nx\rfloor$ we have
$$
 mA(1)\le nA(x)\le(m+1)A(1).
$$
Divide by $n$ and let it tend to infinity. This gives
$A(x)=xA(1)$ and the power with $\alpha=A(1)$.

We have made no assumption of a limit at $b=0$ in this
calculation. That cut would be at $H$ itself. If the forced
motion reaches $H$, then $D_s\to1$ by §1.21.5. Since
$D_s\le D(s,r_b(s))\le1$, the profile exists and is constant
one. Hence an immediate drop or a strictly positive exponent
would imply a miss.

At a miss $D_s\to0$. The product rule alone still allows
$f(b)=1$ at every **positive** fraction, with all the loss
concentrated near the very end. Does the equation allow it?
And must a profile exist at all?

### 1.22. What does a difference need from the agreement?

#### 1.22.1. Subtract half a turn

In §1.21.2 we estimated how far two velocities could separate.
Suppose we keep their difference down to the sign of every
coefficient. How much of what we cancelled will we have to put
back to calculate the rate of change of the difference? When two
contributions cancel, can their common value determine how the
cancellation ends?

We can ask this of **one motion**. Take
$$
 u=2d\cos y\,e_x+V(x,y)e_z,\qquad d'=-d,
$$
where $d$ and $V$ vary along the motion. Give it a vertical
force $f(t,x,y)e_z$ continuous in $t$ with values in $H^5$,
possibly zero. Use mean-zero data as in §1.1.1. The horizontal
shear alone coasts forever by heat decay. By §§1.7.1–2 the run
reaches every finite
date on which the prescription is given, with a global coast
available there. The vertical equation is
$$
 V'=\Delta V-2d\cos y\,\partial_x V+f.
$$

Translate through $\pi$ in $y$. Call this operation $R$. The
translated motion has input $Rf$. Two applications of $R$ give
the identity. Put
$$
 E=(V+RV)/2,\qquad O=(V-RV)/2.
$$
The full difference $u-Ru$ contains the horizontal shear twice
and $2O$ vertically. It contains none of $E$. Yet
$$
 O'=\Delta O-2d\cos y\,\partial_x E+(f-Rf)/2 .
$$
Indeed multiplication by $\cos y$ interchanges the two parities.

Keep $d\ne0$, $O$ and the prescription $f$ fixed. Two choices
of $E$ give the same $O'$ exactly when they differ by a function
of $y$ alone. Divide by $-2d\cos y$ off its zeros and use
continuity of the $x$ derivative at the zeros. Such an addition
evolves by heat in $y$ alone and stays common. Thus on any common
interval of positive length the odd parts agree throughout if
and only if their rates agree at the start.
At $d=0$ the horizontal shear stays zero and every common part
drops out of this calculation.

Here is the row test for the same conclusion. At longitudinal
frequency $K$ let $w_j$ be the change of the vertical coefficient
at $(K,j,0)$. At odd $j$ we have $w_j=0$ and
$w'_j=-iKd(w_{j-1}+w_{j+1})$. If $Kd\ne0$ and all these
rates vanish, successive even entries are negatives of one
another. Square summability forces them all to vanish. The
exception $K=0$ is precisely the freedom to add a function of $y$.

#### 1.22.2. Go out along the even rows

Where does the motion itself use what the subtraction lost?
Keep just the longitudinal frequencies $\pm1$ in $V$ and $f$.
On the positive line put
$$
 c_j=\widehat V(1,j,0),\quad
 a_j=i^j c_j,\quad b_j=i^j\widehat f(1,j,0),\quad q_j=1+j^2.
$$
Use data and input even in $y$ with $a_j,b_j$ real. Thus
$c_{-j}=c_j$ and $a_{-j}=(-1)^j a_j$. The shear contributes
$-id(c_{j-1}+c_{j+1})$ to $c'_j$. Consequently
$$
 a'_j=-q_j a_j+d(a_{j-1}-a_{j+1})+b_j,\qquad j\ge0 .
$$
At zero the term in parentheses is $-2a_1$. These restrictions
persist. Each longitudinal frequency evolves separately, reflection
in $y$ preserves the complex equations, and conjugation preserves
the rotated equations. The bounded-row uniqueness argument of
§1.7.6 applies on each compact interval since $d$ is bounded there.
All rates at a starting point are taken from the right.

At a fixed point of the motion write $e_k=a_{2k}$ and take
$n=2k+1$. Form the transfer
$$
 T_k=a'_n+q_n a_n-b_n=d(e_k-e_{k+1}).
$$
On adding consecutive transfers almost everything cancels,
$$
 \sum_{i=0}^{L-1}T_{k+i}=d(e_k-e_{k+L}).
$$
Let $L$ increase. The rows tend to zero by square summability.
At $d\ne0$ division of the limit by $d$ recovers $e_k$.

All of this works also for the difference between two choices
of the common part. Give them the same shear, odd part and
prescription. Then $e_k$ denotes the change of the common row
and $T_k$ the change of the odd rate. At $d\ne0$ no common row
on this line can be discarded without changing some rate.

#### 1.22.3. What does one rate cost?

Take $d>0$. How large a change of the common part could we have
made for a given size of the change in the odd rates? Use $W_{-1}$
on the former, $W_0$ on the latter, counting the keys as in §1.1.1.
Up through $k=N$ the two sizes are
$$
 X_N(e)=4\sum_{k=0}^N h_k|e_k|,\qquad
 Y_N(T)=4\sum_{k=0}^N |T_k|,\qquad
 h_0=\tfrac12,\quad h_k=\frac1{\sqrt{1+4k^2}}\quad(k\ge1).
$$
There are four keys for each positive transverse frequency
and just two at zero. Write $P_N=\sum_{k=0}^N h_k$.

If $e_{N+1}=0$ the best constant in
$$
 d X_N(e)\le P_N Y_N(T)
$$
is exactly $P_N$. Indeed $d|e_k|\le\sum_{j=k}^N|T_j|$ by
§1.22.2. Interchanging the two finite sums gives the upper
bound $4\sum_{j=0}^N P_j|T_j|$.

For equality put the **same** nonzero number $A$ at every
$e_k$ from $0$ through $N$ and zero thereafter. All the
transfers in the sum vanish except $T_N=dA$. These are
admissible polynomial data even with zero input and all odd
values zero. Remove the requirement at $N+1$ and extend the
constant part just one place. Now $Y_N=0$.

With $H_m=\sum_{j=1}^m 1/j$, $H_0=0$, we have
$$
 H_{N+1}\le 2P_N\le 1+H_N,\qquad
 \tfrac12\log(N+1)\le P_N\le \tfrac12\log(N+1)+1.
$$
For $k\ge1$ use $1/(k+1)\le2h_k\le1/k$, then compare the
harmonic sums with the integral of $1/x$ on successive unit
intervals. The price grows without bound even at fixed shear.

#### 1.22.4. Two divisions at one row

Can we do the calculation at the row itself? We shall use
$T_k$ and its rate of change. Keep $n=2k+1$ and abbreviate
$T_k$ to $T$. Write
$$
 L=d a_{n-1},\qquad U=d a_{n+1},\qquad T=L-U.
$$
These products enter the motion even when they cancel. Nor
does cancellation depend on a choice of origin. Before the
rotation by $i^n$, with horizontal coefficient $D$ at $(0,1,0)$,
the two incoming terms are $-iD c_{n-1}$ and $-i\overline D c_{n+1}$.
Translation by $(x_0,y_0)$ multiplies both by $e^{i(x_0+ny_0)}$.

Differentiate $L-U$ by the two neighboring equations. No derivative
of the input is needed. The factor $d$ contributes $-T$ and
the two rows give
$$
\begin{aligned}
 C&=d^2(a_{n-2}-2a_n+a_{n+2})+d(b_{n-1}-b_{n+1}),\\
 T'+T-C&=-q_{n-1}L+q_{n+1}U.
\end{aligned}
$$
At $n=1$ use $a_{-1}=-a_1$.

The multipliers in the second sum differ in magnitude by
$q_{n+1}-q_{n-1}=4n$. Hence
$$
 L=\frac{T'+(1+q_{n+1})T-C}{4n},\qquad
 U=\frac{T'+(1+q_{n-1})T-C}{4n}.
$$
The first division recovers both products, even at $T=0$.
A second division, by the horizontal coefficient $d$, recovers
the common rows when $d\ne0$. At zero shear both products are
determined and neither common row is.

The horizontal part of the difference already supplies $d$.
The two neighbors enter $T$ with opposite signs and $T'$ with
unequal weights. Thus one more rate replaces the sum to infinity
by a calculation involving three odd rows and the input.
Neither division requires the middle row to be moving.

#### 1.22.5. An agreement that undoes itself

Let the motion go without forcing. Take $d>0$. At any odd
$n\ge1$ suppose that
$$
 a_{n-2}=a_n=a_{n+2}=0,\qquad a_{n-1}=a_{n+1}=A\ne0 .
$$
At $n=1$ the first equality follows from $a_1=0$.

The two incoming products agree. The middle row is zero and
its first derivative is zero. What starts it?

Look at the two copies of $A$. The three odd zeros leave
each copy to decay at its own rate at this point. Therefore
$$
 \begin{aligned}
 (a_{n-1}-a_{n+1})'&=(q_{n+1}-q_{n-1})A=4nA,\\
 a''_n&=T'_k=4ndA .
 \end{aligned}
$$
The same number that cancels out of the first derivative
determines the sign of the second. The unforced row equations
give continuous second derivatives by differentiation of the
first derivatives. Integrate twice. Throughout some interval
immediately to the right the sign of $a_n$ is that of $A$.

**How many rows can start this way together?** Give the motion
the polynomial of §1.22.3, equal to $A$ on the even levels
$0,2,\ldots,2N$ and zero elsewhere. At the preparation we get

$$
\begin{array}{c|ccc}
 n & a_n & a'_n & a''_n\\ \hline
 1,3,\ldots,2N-1 &0&0&4ndA\\
 2N+1 &0&dA&-(1+q_{2N}+q_{2N+1})dA
\end{array}
$$

In the last line $U=C=0$ in §1.22.4, so $T'=-(1+q_{2N})T$.
Change $A$ to $-A$. The whole difference from the half turn
stays the same at the preparation. We can keep its first rates
the same on as many consecutive odd levels as we please.
Every one of those levels starts the other way.

Keep the tie and $a_n=0$, but free the two outer odd values.
Now add $d^2(a_{n-2}+a_{n+2})$ to $4ndA$ by §1.22.4.
With $a_{n-2}=0$ we can set $a_{n+2}=-4nA/d$ and cancel
the second derivative too.

#### 1.22.6. Can the agreement occur inside the motion?

Fix any $s<t$ and let the shear coast from $0<d(s)\le1/4$.
Choose $J\ge1$. At $t$ prescribe **any** real values for
$a_0,\ldots,a_J$, leaving the higher rows free. Can an unforced
motion starting at $s$ have these values and go on past $t$?

At $s$ use only the same $J+1$ levels, filling in reflections
and conjugates as in §1.22.2. Each choice gives a global motion
by §1.22.1. The map to the first $J+1$ values at $t$ is linear
by the row equations and uniqueness. It suffices to show that
if those values vanish then all the starting values vanish.

Put
$$
 \lambda=\tfrac12(q_J+q_{J+1}),\qquad
 y_j(r)=e^{\lambda(r-s)}a_j(r),\qquad
 M=\sup_{j\ge0,\ s\le r\le t}|y_j(r)|.
$$
This is finite by continuity of the velocity in $H^3$ on the
compact interval. Now
$$
 y'_j=(\lambda-q_j)y_j+d(y_{j-1}-y_{j+1}).
$$
The last term has magnitude at most $M/2$, including at zero.
The distance from $\lambda$ to every $q_j$ is at least
$(2J+1)/2$.

For $j>J$ integrate forward from the zero at $s$. For $j\le J$
integrate backward from the zero at $t$. In each direction the
exponential factor decays. This is the exponential
dichotomy of §4.3. In either case
$$
 |y_j(r)|\le\frac M2\int_0^\infty e^{-(2J+1)v/2}\,dv
           =\frac{M}{2J+1}.
$$
Thus $M=0$. The linear map is injective and hence onto.

Take $J=2N+2$ and prescribe the values in §1.22.5 through
that level, including the zero at $2N+2$. This gives every
indicated first rate and every inner second rate at $t$.
The first $N+1$ odd values vanish, so their rates equal their
transfers. These finite sums give equality in §1.22.3 whatever
the higher rows do. We have prescribed only a finite part of
the difference at this interior point.

#### 1.22.7. How much does the second rate save?

Take two motions with the same $d>0$ and the same prescription.
At the point of comparison let all their odd values agree.
Write $e_k$ for the difference of their even values and
$v_k,w_k$ for the first and second derivatives of the difference
at $n=2k+1$. Subtract the equations **before** differentiating.
The source cancels on the common interval. Thus $w_k$ exists
even for a merely continuous prescription.

Now $C$ of §1.22.4 vanishes for the difference. At the point
of comparison the difference of transfers is $v_k$, and its
derivative is $w_k+q_n v_k$. The first division there gives
$$
 4nd e_k=w_k+(1+q_n+q_{n+1})v_k.
$$
With $X_N,Y_N$ as in §1.22.3 put
$$
 Z_N(w)=4\sum_{k=0}^N\frac{|w_k|}{q_{2k+1}} .
$$
This is the corresponding part of $W_{-2}$. At **every** cutoff,
$$
 dX_N(e)\le \tfrac54 Y_N(v)+\tfrac12 Z_N(w).
$$
In particular we no longer need $e_{N+1}=0$.

Indeed $h_k(1+q_n+q_{n+1})\le5n$ and $h_k q_n\le2n$.
At $n=1$ use $h_0=1/2$. For $n\ge3$ use $h_k\le1/(n-1)$.
The two remaining inequalities reduce to
$3n^2-7n-4\ge0$ and $n^2-2n-1\ge0$.
Multiply the identity by $h_k/n$, take absolute values
and sum.

The extra rate removes the logarithm. Recovering the common
rows themselves still costs a division by $d$. The products
$d e_k$ are what the motion uses. This estimate compares sums
over frequencies at one point. The sum in §1.21.6 runs along
a motion and remains to be bounded.

#### 1.22.8. Every odd row at every later date

What happens if we add just one common cosine? Let
$d=e^{-t}/4$, $t\ge0$, and take no force. Give $V$ the
initial value $b\cos x$, $b>0$. For $b=0$ the difference from
the half turn consists of the horizontal shear twice, forever.
For $b>0$ the initial difference is exactly the same.

We claim $a_j(t)>0$ for **every** $j\ge0$ and **every** $t>0$.
In particular all odd vertical levels differ from their translates.

Put $g_j=a_j-a_{j+1}$. Initially $a_0=g_0=b/2$ and all other
entries vanish. By subtraction, for $j\ge1$,
$$
\begin{aligned}
 a'_j+q_j a_j&=d(g_{j-1}+g_j),\\
 g'_j+q_j g_j&=(2j+1-d)a_{j+1}+d g_{j-1}+d a_{j+2},\\
 g'_0+\tfrac32 g_0&=(\tfrac12-d)g_0+(1-3d)a_1+d a_2 .
\end{aligned}
$$
All coefficients on the right are nonnegative since $0<d\le1/4$.

On any $[0,H]$ let $c$ be the infimum of all the gaps $g_j$
there, finite by the uniform row bound. Suppose $c<0$.
The first line gives $a'_j+q_j a_j\ge 2dc\ge q_j c/4$.
Multiplication by $e^{q_jt}$ and integration give $a_j\ge c/4$
for $j\ge1$. In the second line the right side is now at least
$$
 \big((2j+1)/4+d\big)c\ge q_j c/2
$$
since $j^2\ge j$. In the last line it is at least
$(3/4-3d/2)c\ge3c/4$. The same integration gives $g_j\ge c/2$
for **all** $j$, contradicting the infimum.

Hence the gaps and then the $a_j$ are nonnegative, using
$a_0=g_0+a_1$. The last line gives $g_0>0$. Successively
the term $d g_{j-1}$ in each of the first two lines gives
$a_j,g_j>0$ throughout $(0,H]$.

#### 1.22.9. Reverse just one common sign

Can we leave even the magnitudes of **all** the initial
coefficients alone? Keep $d=e^{-t}/4$. For $m=1$ or $-1$ start at
$$
 u_m(0)=\tfrac12\cos y\,e_x+
       (m\cos x+\tfrac12\sin x\cos y)e_z .
$$
Give both motions and their half turns the same prescription
$$
 f e_z=F(t)\cos x\cos^2 y\,e_z,\qquad F(t)=(1+t)e^{-3t}/4 .
$$
The input is unchanged by the half turn. Its nonzero coefficients
are $F/4$ at level zero and $F/8$ at level two, all strictly
positive. The rotation of §1.22.2 gives $b_0=F/4$ and $b_2=-F/8$.
In both cases the full initial difference from
the half turn is
$$
 \cos y\,e_x+\sin x\cos y\,e_z .
$$

For $m=1$ put $B=(1+t)e^{-2t}$. The vertical solution is
$$
 V=e^{-t}\cos x+\tfrac12 B\sin x\cos y .
$$
Indeed $B'+2B=e^{-2t}$. In $2d\cos y\,\partial_x V$ the first
term cancels $(\partial_t-\Delta)V$ and the second is exactly
$f$. The difference from the half turn occupies six keys forever,
two horizontal and four vertical.

For $m=-1$ subtract its vertical solution from the preceding
one. The shear is the same and the prescription cancels. The
result solves the vertical equation of §1.22.8 with $b=2$.
Every rotated row of this subtraction is strictly positive
at every positive date. Since the preceding solution has no
rows above level one, the new one has a strictly negative
rotated coefficient at every level $j\ge2$. Its difference
from the half turn therefore occupies **infinitely many** keys
at every positive date.

At level zero the two translates agree throughout either run.
It is just there that we changed the sign. In the first
multiplication $-2d\cos y\,\partial_x(m\cos x)$ the sign
already enters the calculation of a row on which they differ.

### 1.23. How far can a cancellation continue?

#### 1.23.1. What comes after the two equal rows?

On the line of §1.22.2 take $d=1/4$ and
$$
 (a_0,a_1,a_2,a_3,a_4)=(1,0,1,-16,B).
$$
With zero input the two ones cancel in $a'_1$. The $-16$ cancels the second
derivative by §1.22.5. What must $B$ be to cancel the third?

We have $a'_0=a'_2=-1$ and
$a'_3=160+(1-B)/4$. Since $a'_1=a''_1=0$, we get
$$
 \begin{aligned}
 a''_0&=1,\\
 a''_2&=5-4-\tfrac14\big(160+(1-B)/4\big),\\
 a'''_1&=\tfrac14(a''_0-a''_2)=\frac{641-B}{64}.
 \end{aligned}
$$
The $-4$ comes from differentiating $d$. We need $641$.
Take $B=640$ and the first row starts positive. Take $B=642$
and it starts negative. At $641$ the next row has a say.

**Can we go on?** We can cancel any finite number of orders,
even inside a motion. But on a fixed bounded line, cancellation
to all orders at **one** positive row forces the **whole** line
to vanish there. This holds at every point with some interval
of the equations remaining to the right.

Keep $d>0$, $d'=-d$, $q_j=1+j^2$. We may equally take the
difference of two lines with the same shear and the same input.
Subtract the equations first. The input disappears even if it
has no derivatives. Write $z_j=(-1)^j a_j$. In either case
$$
 z'_0=-z_0+2dz_1,\qquad
 z'_j=-q_jz_j+d(z_{j+1}-z_{j-1})\quad(j\ge1).
$$
Each further differentiation uses only finitely many neighbors,
so the derivatives of every order exist and are continuous,
from the right at a start. Count the value as order zero.

#### 1.23.2. Each derivative fixes one more row

Suppose the first $m$ orders of $z_1$ vanish at a point.
Which values elsewhere on the line does this require?

Put $\rho=1/d$. As $d'=-d$, we have $\rho'=\rho$. Form
polynomials in $\rho$ by
$$
 P_0=1,\quad P_1=0,\qquad
 P_{j+1}=P_{j-1}+\rho(\rho\partial_\rho+j^2)P_j\quad(j\ge1).
$$
The first three new values are $1,4\rho,1+40\rho^2$.
At $\rho=4$ they give $1,16,641$ in the new signs.

All $P_j$ from $P_2$ on are positive for $\rho>0$ by
nonnegativity of their coefficients and the recurrence.
For $j\ge2$ each ratio $r_j=P_{j+1}/P_j$ has a finite continued
fraction. Read backwards from $j$ to $2$ in
$$
 r_2=4\rho,\qquad
 r_j=\rho\left(j^2+\rho\frac{\partial_\rho P_j}{P_j}\right)
            +\frac1{r_{j-1}}\quad(j\ge3).
$$
In particular $r_3=10\rho+1/(4\rho)$. Holding the previous
coefficient fixed while differentiating would give $9\rho$
in place of $10\rho$. The product $r_2\cdots r_m$ gives
$P_{m+1}$ for $m\ge2$.

Put $e_j=z_j-P_j z_0$ along the motion. We have $e_0=0$,
$e_1=z_1$. Substitute in §1.23.1. The recurrence cancels the
coefficient of $z_0$ exactly, leaving
$$
 e'_j=-q_j e_j+d(e_{j+1}-e_{j-1})-2dP_j e_1 .
$$
In particular the center need not be following heat decay
on any interval. The last term keeps its actual change.

For every $k\ge0$ we get
$$
 z_1^{(k)}=d^k e_{k+1}+\sum_{j=1}^k C_{kj}e_j
$$
with smooth coefficients. Indeed this starts with $e_1$.
When we differentiate, only $d^k e'_{k+1}$ reaches $e_{k+2}$
and its coefficient there is $d^{k+1}$.

Now read the equations in order at the point. Since $d^k\ne0$,
$$
 \begin{aligned}
 z_1^{(k)}=0\ (0\le k<m)
 &\quad\Longleftrightarrow\quad z_j=P_jz_0\ (0\le j\le m),\\
 \text{in which case}\qquad z_1^{(m)}
 &=d^m(z_{m+1}-P_{m+1}z_0).
 \end{aligned}
$$
The sign of the first nonzero derivative persists on a short
interval to the right. Integrate back down through the zero
orders. The row itself takes that sign throughout the interval.
For $a_1$ reverse it.

#### 1.23.3. How large are the required values?

We can estimate every $P_j$ by just its highest power. Put
$$
 F_k=P_{k+2},\qquad L_k=\frac{k!(k+3)!}{6},\qquad
 \lambda_k=(k+1)(k+4).
$$
For all $k\ge0$ and $\rho>0$,
$$
 L_k\rho^k\ \le\ F_k\ \le\
 L_k\rho^k\exp\!\left(\frac{5}{144\rho^2}\right).
$$

Indeed $F_0=1$, $F_1=4\rho$. By §1.23.2 all coefficients
are nonnegative. On going from degree $k$ to degree $k+1$,
the leading coefficient picks up the factor
$k+(k+2)^2=\lambda_k$. This gives $L_k$ and the lower bound.
These [leading coefficients, A010792](https://oeis.org/A010792)
start $1,4,40,720,20160$ at $k=0$. At $\rho=4$ the term
$40\rho^2$ supplies $640$ of the $641$ in §1.23.2.

For the upper bound, $\rho\partial_\rho F_k\le kF_k$ term by
term. Divide by the leading monomial, writing $U_k=F_k/(L_k\rho^k)$.
Then $U_0=U_1=1$ and
$$
 U_{k+2}\le U_{k+1}+\frac{U_k}{\rho^2\lambda_k\lambda_{k+1}} .
$$
Thus the larger of two successive ratios grows by a factor
at most $1+1/(\rho^2\lambda_k\lambda_{k+1})$. Use $1+x\le e^x$
and subtract successive terms of
$$
 K_k=\frac{2k+5}{6(k+1)(k+2)(k+3)(k+4)},\qquad
 K_k-K_{k+1}=\frac1{\lambda_k\lambda_{k+1}} .
$$
This gives the stated factor since $K_0=5/144$.

**One bounded line.** Suppose $z_1$ vanishes to every order.
Then $z_j=P_j z_0$ for all $j$. Even just boundedness of these
values at the point forces $z_0=0$, hence every $z_j=0$.
Conversely, zero values throughout the line give all the zero
orders. On any other bounded line a first order survives.
In particular zeros of $z_1$ accumulating from the right
force the whole line to be zero at the point by §1.23.2.
We used no power series for the motion.

#### 1.23.4. Which rates still fit?

Keep $z_0=A$ and prescribe $m$ vanishing orders of $z_1$.
Allow at most $M\ge0$ in absolute value on each row through
$m+1$ at the point. We first need
$$
 P_j|A|\le M\quad(0\le j\le m).
$$
For $m\ge2$ and $\rho\ge4$ it suffices to test $j=m$.
Indeed $P_2=P_0=1$ and the recurrence increases the values
from $P_2$ on.

Provided these tests pass, the **whole interval** of possible
$R=z_1^{(m)}$ is given by
$$
 |R+d^mP_{m+1}A|\le d^m M.
$$
To see this, let $B=z_{m+1}$ vary from $-M$ to $M$ in
$R=d^m(B-P_{m+1}A)$. The nearest allowed $B$ to $P_{m+1}A$
gives
$$
 \min |R|=d^m\max(0,P_{m+1}|A|-M).
$$

For example take $A=M=1$, $d=1/4$. Two orders fit. The
third would need $z_3=16$. At best $z_3=1$ and the second
derivative of $a_1$ is still $15/16$.

**Are these actual motions?** Take $d(t)=e^{-t}/4$ and any
$0\le t<H$. Prescribe the indicated values through $m+1$
at $t$, reversing the signs on odd rows. At zero use the
polynomial itself. At positive $t$ use §1.22.6 with $J=m+1$.
Thus every rate in the interval occurs on an unforced motion
going on past the point. No bound was imposed on earlier
values or on higher rows there.

With the cap removed and $A$ fixed, every real $R$ is possible.
In particular the order of the first nonzero derivative can
be arbitrarily large as we vary the motion.

#### 1.23.5. Subtracting nearly equal terms

How much does the next derivative change if the entries in the
subtraction change? Keep $m$ and $d$ fixed. Write
$$
 P=P_{m+1},\qquad R=d^m(B-PA).
$$
Increasing $B$ by one changes $R$ by $d^m$. Increasing $A$ by
one changes $R$ by $-d^mP$, provided we also reset each
$z_j$ through row $m$ to $P_j$ times the new $A$. Otherwise
an earlier order can already have changed.

For $m\ge1$ the magnitude of this second multiplier satisfies
$$
 d\,\frac{(m-1)!(m+2)!}{6}\le d^mP\le
 d\,\frac{(m-1)!(m+2)!}{6}\exp(5d^2/144)
$$
by §1.23.3. Multiplication by $d^m$ cancels all $m-1$ powers
of the reciprocal shear. Both factorials remain.

Now take $\epsilon\ge0$. Allow independent changes of size at
most $\epsilon|A|$ and $\epsilon|B|$ in $A$ and $B$, maintaining
the earlier cancellations as above. The triangle inequality
gives
$$
 \max|\Delta R|=d^m\epsilon(|B|+P|A|).
$$
For equality subtract $\epsilon|A|$ from $A$ and add
$\epsilon|B|$ to $B$. Use either set of data to start
a motion from polynomial data at any $d>0$ by §1.22.1. For the shear in
§1.23.4 we can also make both comparisons at an interior point.
When $R\ne0$ we get
$$
 \max\frac{|\Delta R|}{|R|}
    =\epsilon\,\frac{|B|+P|A|}{|B-PA|}.
$$
The ratio multiplying $\epsilon$ is the relative condition
number for adding $B$ and $-PA$ (§4.3). The earlier rows
had to move with $A$ to realize that change.

**How much change buys one more cancellation?** It is possible
exactly when
$$
 |B-PA|\le\epsilon(|B|+P|A|).
$$
Necessity follows from the absolute bound. For sufficiency put
$S=|B|+P|A|$. If $S=0$ the terms already agree. Otherwise
take $c=(B-PA)/S$. Then $|c|\le\epsilon$ and
$$
 B-c|B|=P(A+c|A|).
$$
Below this allowance every permitted change preserves the strict
sign of a nonzero $R$. Above it the sign can be reversed.

In §1.23.1 take $B=640$. Increasing just $B$ by one cancels
the third derivative. If both entries can change, the least
relative allowance is $1/1281$. Even at fixed order with
$PA\ne0$, the relative multiplier tends to infinity as $B$
approaches $PA$. At equality the relative change is undefined.
The test for the next cancellation moves out one more row.

#### 1.23.6. Start at any positive row

Keep $n\ge1$ fixed. Give the values $z_0,\ldots,z_{n-1}$ at
the point. How many orders can vanish at $z_n$?

In expressions linear in those lower rows, let $\partial$
differentiate $d$ by $-d$ and the lower rows by §1.23.1
with $z_n$ replaced by zero. Compute
$$
 p_{n-1}=z_{n-1},\quad p_n=0,\qquad
 p_{j+1}=p_{j-1}+\rho(\partial+q_j)p_j\quad(j\ge n).
$$
Thus $p_{n+1}=z_{n-1}$, and for $n\ge2$,
$$
 p_{n+2}=4n\rho z_{n-1}-z_{n-2}.
$$
The two terms can cancel. At $n=1$ the predictions are
just $p_j=P_j z_0$.

**Why may we put a zero in the calculation?** Along the actual
motion $p'_j-\partial p_j$ is a smooth multiple of $z_n$.
Only the last lower equation has changed, by $dz_n$ for
$n>1$ and $2dz_1$ for $n=1$. Put $e_j=z_j-p_j$ for
$j\ge n-1$. Then $e_{n-1}=0$, $e_n=z_n$ and
$$
 e'_j=-q_j e_j+d(e_{j+1}-e_{j-1})-(p'_j-\partial p_j)
 \quad(j\ge n).
$$
The induction of §1.23.2 still applies. At the point
$$
 \begin{aligned}
 z_n^{(i)}=0\ (0\le i<m)&\quad\Longleftrightarrow\quad
 z_j=p_j\ (n\le j<n+m),\\
 \text{in which case}\qquad z_n^{(m)}&=d^m(z_{n+m}-p_{n+m}).
 \end{aligned}
$$
For any finite $m$ and any real $R$, prescribe these values
and set $z_{n+m}=p_{n+m}+R/d^m$. The construction of §1.22.6
as used in §1.23.4 gives an actual motion with the given lower values,
all $m$ cancellations and next derivative $R$. Either sign
can follow, even with every lower value held fixed.

#### 1.23.7. Can the lower rows keep cancelling?

At the first row we had a single multiple of $z_0$ to estimate.
At a higher row even a very large multiplier can be undone by
another term in the same sum. We will bound the largest of a
fixed number of consecutive predictions from below. The number
may depend on $n$ and $d$. It will be independent of how far
out we go and of all the lower values.

Put $h=d^2$, $y_i=z_i/(-d)^i$ for $0\le i<n$,
$Y=(y_0,\ldots,y_{n-1})^\top$, and $\mu_i=q_i-i=1+i(i-1)$.
The rule $\partial$ of §1.23.6 now reads $\partial Y=B(h)Y$,
where, setting $y_n=0$,
$$
 (BY)_0=-y_0-2hy_1,\qquad
 (BY)_i=-\mu_i y_i+y_{i-1}-hy_{i+1}\quad(1\le i<n).
$$
For a polynomial row $G$ in $h$ put
$$
 D=-2h\partial_h,\qquad \mathcal L G=DG+GB .
$$
Then $\partial(GY)=(\mathcal L G)Y$.

For this $n$ use the factors
$$
 \begin{aligned}
 \lambda_k&=q_{n+1+k}-q_{n-1}+k
 =(k+1)(k+4)+2(n-1)(k+2),\\
 A_0&=1,\qquad A_{k+1}=\lambda_k A_k.
 \end{aligned}
$$
We have $A_k\ge k!(k+3)!/6$. Take this growth out of the
predictions by writing
$$
 p_{n+1+k}=(-1)^{n-1}A_k d^{n-1-k}G_k(h)Y .
$$
Thus $G_0$ picks out the last entry of $Y$. Substituting in
§1.23.6 gives
$$
 G_{k+1}=G_k+
 \frac{\mathcal L G_k+\mu_{n-1}G_k}{\lambda_k}
 +\frac{hG_{k-1}}{\lambda_k\lambda_{k-1}},
$$
omitting the last term at $k=0$. Indeed differentiating the
power of $d$ contributes $k-n+1$, and
$q_{n+1+k}+k-n+1=\lambda_k+\mu_{n-1}$.

#### 1.23.8. A bound independent of the distance

For $R>0$ write
$$
 \|F\|_R=\sum_i |f_i|R^i,\qquad F(h)=\sum_i f_i h^i .
$$
Sum over the entries for a row or matrix. The triangle inequality
applied to coefficients gives $\|FU\|_R\le\|F\|_R\|U\|_R$
for any compatible product.

For each $R$ the numbers $\|G_k\|_R$ are bounded independently
of $k$. To see this, the recurrence of §1.23.7 first gives
$\deg G_k\le k$. Combine the terms $G_k+DG_k/\lambda_k$.
The coefficient of degree $i$ is multiplied by
$$
 1-\frac{2i}{\lambda_k},
$$
which lies between zero and one for $0\le i\le k$.
With $C_R=\|\mu_{n-1}I+B\|_R$, the larger of two successive
bounds therefore increases by a factor at most
$$
 1+\frac{C_R}{\lambda_k}+\frac{R}{\lambda_k\lambda_{k-1}} .
$$
Again omit the last term at zero. The product stays bounded
by the exponential of the sum of the increments, since
$\lambda_k\ge(k+1)(k+2)$.

Now $2i\le2^i$ gives $\|DF\|_R\le\|F\|_{2R}$. Thus for
each fixed $s$, the rows $\mathcal L^s G_k$ are also bounded
in this norm for every $R$, uniformly in $k$. Each application
uses the preceding bound at radii $R$ and $2R$.

Make a square matrix $W_k$ with successive rows
$$
 G_k,\ \mathcal L G_k,\ \ldots,\ \mathcal L^{n-1}G_k .
$$
Its determinant $\Phi_k$ is a polynomial. Expanding by
permutations gives a bound on $\|\Phi_k\|_R$ independent of
$k$. How much of this polynomial can disappear at the actual
value of $h$?

#### 1.23.9. The determinant at zero

First compute the constant term. At $h=0$ every $DF$ vanishes,
so with $B_0=B(0)$ the rows of $W_k(0)$ are
$$
 G_k(0)B_0^i,\qquad 0\le i<n .
$$
Here $B_0$ has diagonal $-\mu_i$, ones immediately below it
and zeros elsewhere. Starting with the last coordinate row
$G_0$, multiplication by $B_0$ extends the row one place to
the left, putting a one in the new place. Reverse the columns
of $W_0(0)$ to obtain a lower triangular matrix with ones on
its diagonal.

For the next step the recurrence of §1.23.7 says
$$
 G_{k+1}(0)=G_k(0)T_k,\qquad
 T_k=I+\frac{\mu_{n-1}I+B_0}{\lambda_k}.
$$
Since $T_k$ commutes with $B_0$, it multiplies **every** row
on the right. As $\mu_0=\mu_1=1$ and the rates increase
thereafter, each diagonal entry of $T_k$ is at least one.
Consequently
$$
 |\Phi_k(0)|=\prod_{j=0}^{k-1}\prod_{i=0}^{n-1}
 \left(1+\frac{\mu_{n-1}-\mu_i}{\lambda_j}\right)\ge1 .
$$
The repeated rate causes no loss.

**Back to the given shear.** Fix $x=d^2>0$ and take
$M\ge\|\Phi_k\|_{3x}$ for all $k$ by §1.23.8.
Write $\Phi_k(x+v)=\sum_i b_i v^i$. Expanding each power
of $x+v$ gives $\sum_i|b_i|(2x)^i\le M$. Choose $r$ with
$2^{r+1}\ge2M$. At $v=-x$ the terms above $r$ contribute
at most $M/2^{r+1}\le1/2$ in absolute value. Thus
$$
 \sum_{i=0}^r \frac{x^i}{i!}|\Phi_k^{(i)}(x)|\ge\tfrac12
 \qquad\text{for every }k .
$$
We evaluated polynomials at zero. The shear on the motion
has stayed positive throughout.

#### 1.23.10. Which rows can cancel together?

Set $\ell=n-1+r$ with $r$ as in §1.23.9. For some $c>0$
depending only on $n,x$, we claim
$$
 \max_{0\le i\le\ell}|(\mathcal L^iG_k)(x)Y|
       \ \ge\ c\|Y\|_\infty
$$
for every $k$ and every column $Y$.

First, $h^i F^{(i)}$ is a fixed linear combination of
$F,DF,\ldots,D^iF$. To go to the next order apply
$-D/2-i$. So §1.23.9 bounds the largest of
$|D^i\Phi_k(x)|$, $0\le i\le r$, away from zero uniformly
in $k$.

For a matrix $U$ of polynomial rows $R_j$, let $U[j:S]$
replace row $j$ by $S$. Then
$$
 D\det U=\sum_j\det U[j:\mathcal L R_j]
                  -(\operatorname{tr} B)\det U .
$$
Indeed the product rule gives the sum with $DR_j$.
The extra terms with $R_j B$ add up to the coefficient of
$v$ in $\det(U(I+vB))=\det U\det(I+vB)$.

Apply this identity repeatedly to $W_k$. Each $D^i\Phi_k$,
$i\le r$, is a sum of determinants with polynomial multipliers
independent of $k$. Differentiating a multiplier only changes
that multiplier. Each row in a determinant has the form
$\mathcal L^jG_k$ with $j\le n-1+i$. Thus at $x$ at least
one of these finitely many determinants has magnitude bounded
below by a positive constant independent of $k$.

Its entries are bounded by §1.23.8. Its cofactors are therefore
bounded too. Divide the adjugate by the determinant. The inverse
has bounded entries, so the products of these rows with $Y$
give the claimed bound. The choice of rows may change with $k$.

#### 1.23.11. A large value among neighboring predictions

We need the predictions themselves. The derivatives in
§1.23.10 were operations on polynomial rows. We can replace
them all by neighboring rows in the same calculation. Rearrange §1.23.7 as
$$
 \mathcal L G_j=\lambda_j G_{j+1}-(\lambda_j+\mu_{n-1})G_j
                    -\frac{h}{\lambda_{j-1}}G_{j-1}
 \qquad(j\ge1).
$$
Take $k\ge\ell$. After $i\le\ell$ applications,
$\mathcal L^iG_k$ is a combination of $G_{k+u}$, $|u|\le i$.
The multipliers are polynomials of degree at most $i$. Each
coefficient has magnitude at most $C_i(k+1)^{2i}$ for constants
depending only on $n,i$.

Indeed start with multiplier one. At each step use
$\mathcal L(fG)=(Df)G+f\mathcal L G$. On the multipliers
$D$ costs at most $2i$ at step $i$. The displayed formula
moves at most one place, increases degree by at most one and
costs at most a constant times $(k+1)^2$ since $|j-k|\le i$.
This proves the coefficient bound by induction.

Evaluate at $x$ and multiply by $Y$. By §1.23.10 we now get,
for some $c'>0$ depending only on $n,d$,
$$
 \max_{|u|\le\ell}|G_{k+u}(x)Y|
      \ge\frac{c'\|Y\|_\infty}{(k+1)^{2\ell}} .
$$
Restore the factors from §1.23.7. Since $A_{k+u}\ge A_{k-\ell}$
and $\min_{|u|\le\ell}\rho^u>0$, for another such constant
$c''>0$,
$$
 \max_{|u|\le\ell}|p_{n+1+k+u}|
 \ \ge\ c''\|Y\|_\infty\,\frac{A_{k-\ell}\rho^k}{(k+1)^{2\ell}} .
$$
For $Y\ne0$ this grows without bound by the factorial estimate.
All these predictions must be actual values if $m\ge k+\ell+2$
orders vanish. A cap on the rows and fixed nonzero lower data
therefore put a finite limit on $m$. If $Y=0$, every prediction
is zero and the distance to the first nonzero row at or above
$n$ gives the order exactly. Only the zero line can cancel
every order.

#### 1.23.12. Can reversals accumulate?

Take one of the lines of §1.23.1 on a compact interval $[s,T]$,
$s<T$, with continuous values up to both ends. Assume the rows are bounded together there, as they are
for our motions. If the line is nonzero anywhere, **each fixed
positive row has only finitely many zeros**, counting multiplicity.

First suppose the whole line vanishes at $t>s$. Apply the
calculation of §1.22.6 on $[s,t]$ for arbitrarily large $J$.
Put $\lambda=(q_J+q_{J+1})/2$ and
$$
 M_J=\sup_{j\ge0,\ s\le v\le t}e^{\lambda(v-s)}|z_j(v)|.
$$
Write $C$ for a bound on all starting values and $D_*$ for
a bound on $d$. The gap from $\lambda$ to every $q_j$ is
at least $g=J+1/2$. Integrate the weighted equations backwards
for $j\le J$ and forwards for $j>J$. The low rows have zero
terminal value. The high rows can contribute as much as $C$
from the start. At distance $w$ from the respective end the
weighted magnitude is at most
$$
 e^{-gw}C+(1-e^{-gw})\frac{2D_*}{g}M_J .
$$
Take $g\ge4D_*$. Then $M_J\le\max(C,M_J/2)$ and hence
$M_J\le C$. At any $v>s$ in this interval,
$|z_j(v)|\le Ce^{-\lambda(v-s)}$. Let $J$ increase and then
use continuity at $s$. The whole earlier line was zero.
Forward uniqueness from a zero line follows from §1.7.6.

Consequently the line is nonzero at every point. At any zero
of $z_n$, §1.23.11 gives a finite first nonzero derivative.
At $T$ use derivatives from the left. Indeed the row equations
extend continuously to $T$, and integration up to $T$ gives
the same successive derivative formulas from that side.

An order $m$ zero is isolated. Integrate the derivative of
constant strict sign down through the $m$ orders on each
available side. Each integration reverses the sign on the
left and preserves it on the right. An interior zero changes
sign exactly for odd $m$. Infinitely many zeros would have
an accumulation point on $[s,T]$, itself a zero by continuity.

#### 1.23.13. How many turns fit in a short interval?

Fix $n\ge1$, $0\le t<H$ and all values strictly below $n$
at $t$. Take $d(v)=e^{-v}/4$. Choose any $m\ge1$ and
$0<\delta<H-t$. There are an unforced motion and a point
$b\in(t,t+\delta)$ with **exactly** $m$ simple reversals of
$z_n$ in $(t,b)$. We can also prescribe the first surviving
order $k\ge0$ at $t$ and its sign $\sigma$.

Start with $k+m$ orders zero and derivative of order $k+m$
of sign $(-1)^m\sigma$ by §1.23.6. Choose $b$ so close to
$t$ that this derivative has that strict sign on $[t,b]$.
The row takes that sign at $b$. Keep this first signed value.

Now add a small positive multiple of a line with all lower
values zero at $t$ and first surviving derivative of order
$k+m-1$ there, of the opposite sign. Both lines have the same
shear. Add only their vertical parts. This gives another motion
because the vertical equation is linear for this shear.

Preserve the sign at $b$ and the strict sign of the derivative
of order $k+m$ throughout $[t,b]$. This is possible by continuity
on the compact interval. The first surviving order at $t$ is now
$k+m-1$. Take a value of the opposite sign to the one at $b$
strictly between $t$ and $b$.

Continue down to order $k$, each time choosing the opposite sign
to the earliest value kept so far. Preserve all the signs already
obtained and the strict inequality for the highest derivative.
At each step §1.23.6 supplies the added line with zero lower
values. Take the new signed value strictly after $t$ and before
all the others.

The $m+1$ alternating signs give at least $m$ interior zeros.
Counting also $k$ orders at $t$ gives $k+m$. An additional
zero or a multiple interior zero would force a zero of the
derivative of order $k+m$ by repeated Rolle. Thus all $m$
turns are simple. The construction uses starting data through
row $n+k+m$. No later perturbation needs a higher starting row.

The two motions in a subtraction may have a common input
throughout the argument of §1.23.12. If a term remains after
subtraction, it can change the conclusion. In §1.22.9 one
forced solution has nonzero vertical rows only at levels zero
and one throughout a whole interval.

### 1.24. What does a return cost?

#### 1.24.1. Keep the two ends

A row can leave zero and come back to zero. What has to
change elsewhere for it to do that? Take any attained
interval $[s,b]$. Write $[X]=X(b)-X(s)$ and integrate over
this interval unless otherwise indicated.

If $z'+\mu z=F$ with constant $\mu$ and continuous $F$, then
$$
 \int F^2=\int (z')^2+\mu^2\int z^2+\mu[z^2].
$$
The cross term is the derivative of $\mu z^2$. Right derivatives
in the interior and continuity up to the ends suffice. Use the
continuous expression $F-\mu z$ in the integral.

In §1.22.4 keep both incoming products $L=d a_{n-1}$,
$U=d a_{n+1}$ at an odd row $n\ge1$. Write $m=a_n$,
$T=L-U$, $Q=1+n^2$, $A=n^2+3$ and $B=A^2+4n^2$.
There are two successive equations,
$$
 \begin{aligned}
 m'+Qm&=T+b_n,\\
 T'+AT&=2n(L+U)+C,\\
 C&=d^2(a_{n-2}-2m+a_{n+2})+d(b_{n-1}-b_{n+1}).
 \end{aligned}
$$
Here $a_{-1}=-a_1$. The two product decay rates are $A-2n$
and $A+2n$. Add $C/(4n)$ to each product, giving $L_*,U_*$.
Their difference is still $T$. Taking their sum and difference
gives
$$
 8n^2(L_*^2+U_*^2)=(T'+AT)^2+4n^2T^2.
$$
Consequently
$$
 8n^2\int(L_*^2+U_*^2)
 =\int (T')^2+B\int T^2+A[T^2].
$$
To keep the original products, replace $(T')^2$ on the right
by $(T'-C)^2-2ACT$. Indeed both original products can be
equal and nonzero throughout, with $C=-4nL$ and both corrected
products zero. For example, hold the two even neighbours at
one and all other vertical rows at zero by prescribing the
residual in §1.22.2. Then $C=d(q_{n-1}-q_{n+1})$.

When $b_n=0$, substitute
$\int T^2=\int(m')^2+Q^2\int m^2+Q[m^2]$.
Even if $m$ returns to zero, the two values of $T$ can still
enter the price.

#### 1.24.2. Many returns on one interval

Keep $b_n=0$. This includes a difference under the same shear
and input after subtracting the equations. Take any finite
family of intervals $[u_i,v_i]$ inside $[s,b]$, of positive
lengths $\Delta_i$ and **disjoint interiors**. Suppose $m$
vanishes at both ends of each. Choose any $p_i\in[u_i,v_i]$
and put $M_i=|m(p_i)|$. Then
$$
 \sum_i\frac{(|T(u_i)|+|T(v_i)|)^2+4B M_i^2}{\Delta_i}
 \ \le\ 8n^2\int(L_*^2+U_*^2)-A[T^2].
$$

Indeed $2M_i\le\int_{u_i}^{v_i}|m'|$ by integrating on both
sides of $p_i$. Square and use Cauchy–Schwarz. The endpoint
term for $m$ vanishes on this interval, so
$$
 4M_i^2/\Delta_i\le\int_{u_i}^{v_i}(m')^2
             \le\int_{u_i}^{v_i} T^2 .
$$
Now $e^{Qt}m(t)$ has equal values at the two ends. At some
interior point $c_i$ its derivative vanishes, giving $T(c_i)=0$.
Integrate on both sides of $c_i$ to obtain
$$
 (|T(u_i)|+|T(v_i)|)^2/\Delta_i\le\int_{u_i}^{v_i}(T')^2 .
$$
Sum and apply §1.24.1 once. The zeros may be multiple and
we may skip zeros. Charging an interval as well as its two
halves would use the same integrals twice.

**What did the row keep of the trip?** On a single gap
follow $(m,T)$, joining the two ends along $m=0$. The closing
segment contributes nothing to
$$
 \oint T\,dm=\int_{u_i}^{v_i}(m')^2
             +\tfrac Q2[m^2]_{u_i}^{v_i}
             =\int_{u_i}^{v_i}(m')^2\ge 4M_i^2/\Delta_i .
$$
The middle equation gives the first equality. Even if the curve
crosses itself, its signed area in this convention is strictly
positive on every nonconstant trip. In particular the transfer
cannot be a continuous single-valued function of $m$ along
such a trip. Its integral would be the change of a primitive.

There is a further price for a very short return. On this gap
$|T(t)|^2\le |t-c_i|\int_{u_i}^{v_i}(T')^2$. Hence
$$
 \int_{u_i}^{v_i}T^2\le\frac{\Delta_i^2}{2}
       \int_{u_i}^{v_i}(T')^2 .
$$
So in the sum we may replace the first charge on any gap by
$8 M_i^2/\Delta_i^3$ if that is larger. This argument needs no
count of the zeros. For a continuous middle input we still
have the height estimate with $T+b_n$ in place of $T$. The
step giving $T(c_i)=0$ can fail.

#### 1.24.3. When does a count follow?

Fix an interval $[s,b]$ of positive length, the shear
$d(t)=d(s)e^{s-t}$ with $d(s)>0$, and a positive row $n$.
Allow the whole line of §1.23.1 to vary. Write
$V=2|z_0|+4\sum_{j\ge1}|z_j|$. Fix a row $j_*$ and constants
$K,\eta>0$. Suppose
$$
 \int_s^b V^2\le K,\qquad
 \max_{[s,b]} |z_{j_*}|\ge\eta .
$$
Then the number of zeros of $z_n$ on $[s,b]$, counted with
multiplicity, is bounded **uniformly over these lines**.

Suppose the counts grow without bound. Each row has a common
$L^2$ bound. The equation gives an $L^2$ bound $O(1+j^2)$
on its derivative. On the fixed interval, integrating from a
point with magnitude at most the root mean square gives the
same polynomial bound in supremum norm. Integrating between
any two points gives equicontinuity by Cauchy–Schwarz.
By compactness and diagonal selection take a subsequence
converging uniformly in each fixed row. Pass to the integral
equations. Every finite derivative of each fixed row now
converges uniformly too, by repeated use of the equations on
finitely many neighbours.

The limiting line retains the lower bound at $j_*$. For
$t>s$, integration with the diagonal exponential gives
$$
 |z_j(t)|\le C(1+j^2)e^{-q_j(t-s)}+C/\sqrt{q_j}.
$$
Indeed the source has bounded $L^2$ norm and the exponential
has $L^2$ norm at most $1/\sqrt{2q_j}$. The line is jointly
bounded on every $[s+\epsilon,b]$ of positive length.
Thus it cannot vanish as a whole at any $t>s$ by §1.23.12
and continuity at $s$. If it vanished at $s$ the first term
would drop out everywhere and forward uniqueness would apply.

The factorial bound in §1.23.11 beats even the polynomial
bound at $s$. So at every point some finite derivative of
$z_n$, possibly of order zero, is nonzero. Cover $[s,b]$ by
finitely many relative intervals on each of which one such
derivative stays bounded away from zero. The same holds on
the subsequence eventually. Repeated Rolle bounds the count
on each interval by the chosen order, a contradiction.

#### 1.24.4. Keep the low row and move the returns

Which of the choices in §1.24.3 matter? Use the actual
unforced lines of §1.23.13 with $s=0$, $d(t)=e^{-t}/4$
and fixed $b>0$. The action of the whole velocity is
$\int_0^b(2d+V)^2$.

First drop the lower bound. Multiplying the vertical field by
any positive constant preserves all of its simple reversals.
After prescribing as many as we wish, we can make $\int V^2$
arbitrarily small.

Next keep **$z_0(0)=1$**. For any $m\ge1$ choose $n>m$.
Give all other rows zero initial values except row $n+m$.
At row $n$ the first $m$ orders vanish. Its derivative of
order $m$ is $d(0)^m z_{n+m}(0)$. Indeed fewer than $n$
steps cannot bring in row zero, and only the path taking a
step upwards at every differentiation reaches row $n+m$.

Choose that last nonzero value as small as desired. As in
§1.23.13, add small initial values at $n+m-1,\ldots,n$ in
that order. At each step choose the new sign opposite to
the earliest sign already secured. The first nonzero order
drops by one. Preserve the old signs and the strict sign of
the derivative of order $m$ on the short interval already
chosen. Thus we obtain $m$ simple reversals inside $(0,b)$,
with $\sum_{j>0}|z_j(0)|\le\epsilon$ for any $\epsilon>0$.

The action stays bounded independently of $m$. In fact, the
absolute row integrals with their diagonal exponentials give
$$
 V(t)\le e^{-t} V(0)+\int_0^t e^{-(t-r)}2d(r)V(r)\,dr .
$$
Each column of the neighbour terms costs at most twice its
own weight, including the doubled entry in the equation at
zero. Sum by nonnegativity. Since $2d\le1/2$, Grönwall gives
$V(t)\le e^{-t/2}(2+4\epsilon)$.

One low row stays fixed at the start and the full interval
is unchanged. The row making the returns has moved. A bound
for each fixed row leaves precisely that possibility.

#### 1.24.5. Move both factors in three dimensions

Return to an arbitrary attained forced arc. At a fixed nonzero
output $k$ let $S$ be any finite set of transported keys $q$.
For each $q$ put $p=k-q$ and
$$
 J_q(x,y)=-i(q\cdot x)\Pi_k y,\qquad
 P_q=J_q(u_p,u_q),\qquad \lambda_q=|p|^2+|q|^2 .
$$
Here $\Pi_k$ projects off the direction $k$. Reversing the
two keys preserves $\lambda_q$ and can change $P_q$.

Each row satisfies $u'_j+|j|^2u_j=D_j$, where
$D=B(u,u)+g$ uses **all** the rows. Thus
$$
 P'_q+\lambda_q P_q=C_q,\qquad
 C_q=J_q(D_p,u_q)+J_q(u_p,D_q).
$$
Keep $T=\sum_{q\in S}P_q$ and $C=\sum_{q\in S}C_q$.
No derivative of the force or of an infinite sum enters. For
any real $\mu$,
$$
 T'+\mu T-C=\sum_{q\in S}(\mu-\lambda_q)P_q .
$$
For example split $S$ into two parts with rates $a,b$ and
respective sums $X,Y$. Taking $\mu=b$ gives
$(b-a)X=T'+bT-C$. With the correction included, a nonzero
gap suffices to recover both sums. At equality the entire
identity is $T'+aT=C$.

**What would a second division recover?** Suppose a class has
just one member. If the factor $-i q\cdot u_p$ is available
and nonzero, dividing $P_q$ gives $w=\Pi_k u_q$.
Incompressibility then gives
$$
 u_q=w-\frac{q\cdot w}{q\cdot k}\,k
 \qquad(q\cdot k\ne0).
$$
At $q\cdot k=0$, adding any multiple of $k$ to $u_q$
respects transversality at $q$ and leaves this ordered
interaction unchanged. This freedom in one product need
not survive its reverse order.

#### 1.24.6. What remains at equal rates?

Keep the two parts of §1.24.5 and put
$\mu=(a+b)/2$, $\delta=(b-a)/2$. Then
$$
 T'+\mu T=C+\delta(X-Y).
$$
Apply §1.24.1 in real coordinates, taking both parts of each
complex component. On any attained interval,
$$
 \begin{aligned}
 &2\int\left(\left|\delta X+C/2\right|^2
                  +\left|\delta Y-C/2\right|^2\right)\\
 &\qquad =\int |T'|^2+(\mu^2+\delta^2)\int |T|^2
                  +\mu[|T|^2].
 \end{aligned}
$$
Indeed the sum of the two vectors on the left is $\delta T$
and their difference is $T'+\mu T$. Use the parallelogram
identity. In the shear calculation $X=L$, $Y=-U$ and
$\delta=2n$. At equal rates the left side reduces to
$\int |C|^2$. It measures the correction **after** summing.

Here is a cancellation between two different unordered pairs
that lasts through every finite interval. Use §1.7.2 with
no force and initial velocity
$$
 (2d\cos y,\,0,\,-4A\cos x\sin y),\qquad
 0<d\le1,\quad A\ne0 .
$$
For $z_j=\widehat u_z(1,j,0)$ we have $z_{\pm1}(0)=\pm iA$,
all other initial values on this line zero, and
$$
 z'_j+(1+j^2)z_j=-id e^{-t}(z_{j-1}+z_{j+1}).
$$
Reflection with a minus sign solves the same equations with
the same start. By §1.7.6, $z_{-j}=-z_j$. In particular
$z_0=0$. At $k=(1,0,0)$ only the two transported keys
$(1,\pm1,0)$ can contribute. The reverse orders vanish since
a vertical vector has zero dot product with a horizontal key.
Both rates are three. The two vertical contributions
$-id e^{-t}z_{\pm1}$ survive projection and sum to zero.

#### 1.24.7. Does either term vanish?

In §1.24.6 put $w_j(t)=e^{2t}z_j(t)$. We claim
$$
 |w_1(t)-iA|\le d(1-e^{-t})|A|<|A|
 \qquad(0\le t<\infty).
$$
Fix any finite $H$ and let $M$ be the supremum of $|w_j|$
over $j\ge2$ and $0\le t\le H$. It is finite by regularity
on this attained interval. The equations now read
$$
 w'_j+(j^2-1)w_j=-id e^{-t}(w_{j-1}+w_{j+1}).
$$
At $j=1$ we have $w_0=0$, so
$$
 |w_1(t)-iA|\le d(1-e^{-t})M,\qquad |w_1(t)|\le|A|+M.
$$
At $j\ge2$ the initial value is zero. The two neighbours
have total magnitude at most $2M+|A|$, and $j^2-1\ge3$.
Integration gives
$$
 |w_j(t)|\le(2M+|A|)\int_0^t e^{-3(t-r)}\,dr
              \le(2M+|A|)/3 .
$$
Hence $M\le|A|$, proving the claim. The strict inequality
holds even for $d=1$ at every finite $t$.

Neither contribution vanishes. At any fixed date their
magnitudes can be made arbitrarily large by increasing $|A|$.
The whole transfer history at this output is unchanged.
Its summed correction vanishes too, by the equal-rate equation
in §1.24.5. Other outputs can distinguish these motions.

**Can both terms beat their heat decay?** Keep $A>0$ and add
$4B\sin x\sin(2y)$ to the initial vertical velocity, $B>0$.
The reflection argument still applies. Now $z_2(0)=-B$, so
$z'_1(0)+2z_1(0)=idB$. For $P(t)=-id e^{-t}z_1(t)$ this gives
$$
 P(0)=dA,\qquad P'(0)+3P(0)=d^2B>0.
$$
For all sufficiently small positive $t$, both $P$ and $-P$
therefore have magnitude greater than $e^{-3t}dA$. Here each
magnitude is the product of the two row magnitudes. Indeed
there is no vertical velocity on the horizontal shear keys,
since the longitudinal zero line starts empty and stays empty.
We used the first rate alone for this variation. The higher
rows no longer start empty.

These are global coasts. For continuation, how much of the
arithmetic at equal rates can we omit altogether?

### 1.25. Which products must replace what heat removes?

#### 1.25.1. An allowance on every attained interval

The two products in §1.24.7 can exceed their heat predictions
while their sum stays zero. Now take **all** ordered pairs of
keys in the three-dimensional problem. Compare the products
of the two lengths. These are the summands of $W_0^2$ in the
continuation test. A pair enters even if its projected vector
in §1.24.5 vanishes.

Fix $0\le s\le H$, the initial state $u(s)=a$ and the
prescribed projected force $g$ continuous in $H^5$ on $[0,H]$.
Use any attained prefix $[s,b]$, $b\le H$. Write
$$
 x_p=|u_p|,\quad W=\sum_p x_p,\quad
 E=\sum_p x_p^2,\quad Y=\sum_p|p|^2 x_p^2,\quad
 X(a)=W_{-1}(a).
$$
Throughout, keys of length zero may be omitted. First take
a bound independent of $b$,
$$
 E(b)+\int_s^b Y\le M,\qquad
 M=\|a\|_0^2+\int_s^H\|g\|_{-1}^2 .
$$
Here the norm on $g$ uses the sum of **squares** in §1.1.1.

Indeed the equation and the cancellation of total nonlinear
work in §1.13.1 give
$$
 E'+2Y=2\operatorname{Re}\sum_p \overline{u_p}\cdot g_p
          \le Y+\|g\|_{-1}^2 .
$$
One may first integrate the row equations on finite sets.
On this attained prefix the velocity is continuous in $H^3$,
so the Laplacian and the projected quadratic term are continuous
in $L^2$. For the latter use the convolution bound
$\|B(u,v)\|_0\le W_0(u)\|v\|_1$ and $W_0(v)\le(\sum_{k\ne0}|k|^{-6})^{1/2}\|v\|_3$. Thus the row
integrals give the $L^2$ increment by equality of all
coefficients. Differentiate its squared norm and integrate
the inequality above.

This pays for the time integral of $Y$. We still need a bound
for the time integral of $W^2$. The cross terms in that square
are the difficulty.

#### 1.25.2. Look back one half-life of the product

For a pair $p,q$ put
$$
 A_{pq}=x_p x_q,\qquad \lambda_{pq}=|p|^2+|q|^2 .
$$
This is the same decay rate as in §1.24.5. Suppress the
indices. At $s\le t\le b$ put
$$
 h=\frac{\log 2}{\lambda},\qquad
 r=\max\{s,t-h\},\qquad O(t)=e^{-\lambda(t-r)}A(r).
$$
Thus $O$ is what heat alone would leave of the actual earlier
product. The run follows its given equation throughout.

We claim
$$
 \int_s^b O(t)\,dt\le\frac{A(s)}{2\lambda}
                           +\frac12\int_s^b A(t)\,dt .
$$
Until $s+h$, integrate $e^{-\lambda(t-s)}A(s)$. Even the full
half-life costs just $A(s)/(2\lambda)$. If $b>s+h$, the rest
is exactly $\tfrac12\int_s^{b-h}A(t)\,dt$. The intervals
$[r,t]$ overlap. The translation by a fixed $h$ for this pair
is what gives the factor $1/2$.

Take any finite set $F$ of keys and put $W_F=\sum_{p\in F}x_p$.
Summing the estimate gives
$$
 \int_s^b \sum_{p,q\in F} O_{pq}
    \le\frac{X(a)^2}{4}+\frac12\int_s^b W_F^2 .
$$
Indeed $\lambda_{pq}\ge 2|p||q|$. The initial allowance
therefore uses only the inverse-frequency sum at the start.

So if we were to subtract **all** these earlier products from
the current ones, they could account for at most half the
integral, apart from the fixed allowance. We will even allow
a multiplier $1\le c<2$ on the earlier products.

#### 1.25.3. Omit different partners for each key

Choose a fixed $R\ge0$. At every $t$, for each $p\in F$,
omit any list $U_p(t)$ of partners satisfying
$$
 \sum_{q\in U_p(t)} |q|^{-2}\le R.
$$
The lists are finite. They can depend on the entire motion
on this prefix. No symmetry of the choices is required.
For $\epsilon>0$ the omitted current products cost at most
$$
 \sum_{p\in F} x_p\sum_{q\in U_p(t)}x_q
   \le W_F\sqrt{RY}
   \le \epsilon W_F^2+\frac{R}{4\epsilon}Y .
$$
Apply Cauchy–Schwarz to $|q|^{-1}$ and $|q|x_q$ separately
on each list. A single $q$ may occur in every list.

For example, **for each $p$** choose at most $L$ values of
$\lambda_{pq}$ and omit every partner in $F$ with one of these
rates. Take $R=18L$. Indeed at fixed $p$ and fixed rate the
partners lie on a sphere of some radius $r\ge1$, if any are
present. Choose two integer coordinates, each of magnitude
at most $r$, and the sign of the third. There are at most
$2(2\lfloor r\rfloor+1)^2\le18r^2$ possibilities. The weight of
each is $1/r^2$.

This allows the removal of every pair of equal lengths at once.
It also allows the removal of all the pairs at any one proposed
output $k$, by choosing $q=k-p$. Neither the radii nor the
output need stay fixed as the motion proceeds.

The estimate concerns the products of the lengths. Dividing
the summed equation at an output to recover the individual
incoming vectors would be a different operation. The example
in §1.24.7 shows what can go wrong with that division.

#### 1.25.4. One comparison for arrival

Use the current list on **both** terms of each comparison. Put
$$
 J_F(t)=\max\left\{0,\,
   \sum_{p\in F}\sum_{q\in F\setminus U_p(t)}
          \big(A_{pq}(t)-cO_{pq}(t)\big)\right\}.
$$
Take the positive part only once, after all cancellations.
Require the resulting function to be integrable. For any fixed
$1\le c<2$ and $R\ge0$ the following are equivalent.

* The forced motion reaches $H$.
* There is a finite $K$ such that **on every attained prefix**
  $[s,b]$ and **for every finite $F$**, some lists allowed
  by §1.25.3 give $\int_s^b J_F\le K$.

At arrival take empty lists. In fact $J_F\le W_F^2\le W^2$
for every choice. By uniqueness all prefixes agree with the
full motion there, and the integral of $W^2$ up to $H$ is finite.

Conversely the retained current products are bounded in sum by
$J_F+c\sum_{p,q\in F}O_{pq}$. We have enlarged the sum over
earlier products to **all pairs**, even those omitted now.
Add the bound for the omitted current products. Using
§§1.25.1–3 gives
$$
 \left(1-\epsilon-\frac c2\right)\int_s^b W_F^2
 \le K+\frac{cX(a)^2}{4}+\frac{R M}{4\epsilon}.
$$
Choose $\epsilon=(2-c)/4$. On this prefix let $F$ increase to
all keys. The right side stays fixed, even though the lists
could change with $F$. Monotone convergence gives the same
bound for $W$. The discount $\exp(-\int_s^b W^2)$ therefore
has one positive lower bound on every attained prefix.
Section 1.3.16 gives arrival.

The starting point and the finite horizon were arbitrary.
There was no need to switch off the force. Whether the state
at $H$ admits a global coast remains the other question.

#### 1.25.5. Choose the rows before the omissions

Suppose the forced motion misses $H$. Fix any $c$ as in
§1.25.4. Give any budget $K>0$ and integer $L\ge0$.

There is an attained prefix ending **strictly before** $H$
and one finite $F$ on which
$$
 \int_s^b J_F(t)\,dt>K
$$
for **every** integrable choice omitting up to $L$ decay rates
per first key and date. Even part of a class may be omitted.
Indeed take $R=18L$ and negate the second assertion of
§1.25.4. The prefix on which it fails cannot end at $H$.

For example take $c=3/2$. After a full half-life a pair
contributes positively only when its present magnitude
exceeds three quarters of its earlier magnitude. Until then
it must beat $3/2$ times the heat prediction from the start.
The other retained pairs can still reduce the sum. In
particular a large number of pairs, each just following heat,
cannot produce the required integral.

The factor two in the proof has a specific source. For a
constant positive product the comparison with $c=2$ is zero
after a full half-life and nonpositive before it. Holding a
single wave steady by the force realizes this calculation.
Such a motion reaches $H$. This tests the loss of the positive
coefficient in the estimate, without settling what criterion
might hold at equality.

There is an important order of choice left to examine.
Omitting one rate for each **first key** $p$ puts all its
omitted partners on one sphere. Choosing one rate for each
**output** $p+q$ gives no such sphere as $q$ varies. Can
the latter choice remove enough to affect the test?

#### 1.25.6. One rate at each output can take almost everything

At one instant it is possible to have $W=1$, $Y$ arbitrarily
small, and to capture arbitrarily close to the whole of
$W^2$ by selecting **one** rate $\lambda$ at each output
$k=p+q$.

Use $J$ blocks of keys
$$
 F_j=\{d_j z:\ z\in\mathbb Z^3,\ N_j/2\le |z|_\infty\le N_j\},
 \qquad 1\le j\le J .
$$
Take positive integers, starting with $d_1=1$. After choosing
$d_j$ take $N_j\ge8$ as large as desired, then take
$d_{j+1}>2d_j N_j$. Assign every key in $F_j$ magnitude
$1/(J\,\#F_j)$, with zero elsewhere. Use real transverse unit
directions, the same at opposite keys. These are admissible
finite initial data. Since $\#F_j\gtrsim N_j^3$,
$$
 W=1,\qquad Y\le \sum_j\frac{3d_j^2N_j^2}{J^2\,\#F_j}
                  \lesssim \sum_j\frac{d_j^2}{J^2N_j}.
$$
Here and below $\lesssim$ allows a fixed numerical factor.

For $p\in F_i$, $q\in F_j$ with $i<j$, the output $k$
determines the unordered pair among all pairs from different
blocks. Indeed $|k|_\infty>2d_{j-1}N_{j-1}$, greater than every
sum from earlier blocks. Thus two representations must have
the same larger block. Reducing $k$ modulo $d_j$ in each
coordinate determines $p$, since $|p|_\infty<d_j/2$.
Then $q=k-p$.

At each such output select the rate of that pair. Both orders
have that rate. All pairs from different blocks are selected,
of total mass $1-1/J$. There may also be pairs from the same
block. First take $J$ large and then make $Y$ small in the
construction above.

So the bound in §1.25.3 by $\epsilon W^2+C_\epsilon Y$
fails for this selection whenever $\epsilon<1$. We used only
the current products. How much did they gain over heat?

#### 1.25.7. What has to be bounded along the motion?

Keep any attained prefix and finite $F$. Put
$I=\int_s^b W^2$ and $I_F=\int_s^b W_F^2$. At each $t$
allow all the following omissions together, for fixed $R,L$.

* A list as in §1.25.3 for each first key $p$. For instance,
  $R=18L$ allows $L$ rates per first key.
* Up to $L$ rates for each output $k=p+q$.
* All pairs with $p\cdot q=0$, $p\cdot k=0$ or $q\cdot k=0$.
* All pairs with $q\cdot u_p(t)=0$ or $p\cdot u_q(t)=0$.

The choices can change at every date. Write $\mathcal D(t)$
for any subset of this union inside $F\times F$. We will
prove that
$$
 \sum_{(p,q)\in\mathcal D(t)} (A_{pq}(t)-O_{pq}(t))_+
 \le D(t),\qquad
 \int_s^b D\le C(1+\sqrt I).                                      \tag{11}
$$
Here $z_+=\max(z,0)$. The constant can depend on $R,L$, the
initial data, the force and the horizon. It is independent
of the prefix, $F$ and the choices. We will give integrable
upper bounds before taking any integral of a selected sum.

For the first list §1.25.3 already gives
$W\sqrt{R Y}$. Its integral is at most $\sqrt{R M I}$.
For the others we need the motion. For a pair use the tensor
$Z=u_p\otimes u_q$ of the two complex coefficients, with
entries $(u_p)_i(u_q)_j$. Its Euclidean norm is $A_{pq}$.
Write $V=B(u,u)+g$ and $d_p=|V_p|$. By the product rule
$$
 Z'+\lambda Z=V_p\otimes u_q+u_p\otimes V_q .
$$
Integrating from the earlier date $r$ of §1.25.2 gives
$$
 (A(t)-O(t))_+
 \le\int_r^t e^{-\lambda(t-v)}
       (d_p x_q+x_p d_q)(v)\,dv .                                \tag{12}
$$
This retains both terms even if the projected interaction
at $p+q$ vanishes. There is no division at a zero of either
row.

#### 1.25.8. A circle for each pair of heights

We first prove a finite estimate. At each output $k$ select
one rate $\rho(k)$. Give nonnegative weights $x_p,y_q$ on
two independently translated lattice cubes of side $N\ge1$.
We claim
$$
 \sum_{|p|^2+|q|^2=\rho(p+q)} x_p y_q
       \lesssim N^2\|x\|_{\ell^2}\|y\|_{\ell^2}.                  \tag{13}
$$
No decay or regularity of the weights is assumed. The power
two will cancel a time integral.

Write $p=(a,i)$, $q=(b,j)$ with $a,b\in\mathbb Z^2$.
Fix the two heights $i,j$ and the horizontal output $h=a+b$.
Both horizontal points lie on the same circle $\Gamma$,
$$
 2|a-h/2|^2=\rho(h,i+j)-i^2-j^2-|h|^2/2 .
$$
Skip negative right sides and allow a circle of radius zero.
Use one triple $(i,j,\Gamma)$ for each such $i,j,h$.
The centre determines $h$. There are $O(N^2)$ possible $h$
per height pair and $O(N^4)$ triples altogether.

The same circle might be used many times. Let $d_{i\Gamma}$
count its partners $j$ at $i$, and $e_{j\Gamma}$ its partners
$i$ at $j$. Then
$$
 \sum_{i,\Gamma}d_{i\Gamma}^2+\sum_{j,\Gamma}e_{j\Gamma}^2
       \lesssim N^4 .
$$
For the first sum the diagonal just counts triples. Off the
diagonal fix $h$ and two distinct output heights $m=i+j$
and $m'=i+j'$. Coincidence of the two circles requires
$$
 \rho(h,m)-(m-i)^2=\rho(h,m')-(m'-i)^2.
$$
The coefficient of $i$ in the difference is $2(m-m')\ne0$.
Thus the two outputs determine **at most one** shared input
height. There are $O(N^2)$ choices each of $h$ and of the
ordered height pair $(m,m')$. Interchange the two inputs for
the other sum.

#### 1.25.9. How often can a circle use the same rows?

In slice $i$ on each circle $\Gamma$, set aside the two
largest weights $x_{(a,i)}$ there, or all if fewer. Use the
same choice for every partner $j$. Do likewise for $y$.
Since $b=h-a$, at most four pairs per triple are set aside.
Every selected pair belongs to a unique triple. Cauchy–Schwarz
bounds the cost of these $O(N^4)$ pairs by
$O(N^2)\|x\|_{\ell^2}\|y\|_{\ell^2}$.

Let $A_i,B_j$ be the full slice norms and
$X_{i\Gamma},Y_{j\Gamma}$ the remaining $\ell^2$ norms on
each circle. The key estimates are
$$
 \sum_\Gamma X_{i\Gamma}^6\le A_i^6,\qquad
 \sum_\Gamma Y_{j\Gamma}^6\le B_j^6 .
$$
Indeed on a given circle sum the products of squared original
weights over ordered triples of **distinct** points. At each
choice, even with two points excluded, the available squares
sum to at least $X_{i\Gamma}^2$. And three distinct points on
a circle determine that circle. Summing over distinct circles
therefore uses each ordered triple at most once.

By Cauchy–Schwarz within each triple, it remains to bound
$\sum X_{i\Gamma}Y_{j\Gamma}$ over the list of §1.25.8.
Drop zero slices and compute multiplicities on the remaining
list. Suppress indices and write
$$
 (XY)^6=
 \frac{X^6}{A^4d}\ \frac{Y^6}{B^4e}\ d\ e\
             (A^2B^2)(A^2B^2).
$$
Apply Hölder with six factors. The sum of the first factor
is at most $\sum_i A_i^2$ since $d$ cancels the repetitions.
The second costs at most $\sum_j B_j^2$. Summing $d$ and $e$
over triples gives the two sums of squares in §1.25.8, each
$O(N^4)$. Each last factor sums to at most
$O(N^2)\|x\|_{\ell^2}^2\|y\|_{\ell^2}^2$. The sixth root
gives (13). For $L$ rates at each output, sum $L$ such
estimates.

#### 1.25.10. Two different frequency scales

Take $P,Q$ powers of two starting at one. Restrict $p$ to
$P\le |p|<2P$ and $q$ to $Q\le |q|<2Q$. Put
$M_0=\max(P,Q)$ and $m_0=\min(P,Q)$. On this block the
selection of (13) satisfies
$$
 \sum_{\rm selected} x_p y_q
 \lesssim M_0^2\sqrt{m_0/M_0}\,\|x\|_{\ell^2}\|y\|_{\ell^2}.       \tag{14}
$$
Indeed for $P\le Q$ cover the first shell by a cube of side
$4P$ and partition the second among $O((Q/P)^3)$ disjoint
cubes of that size. Use (13) in each and Cauchy–Schwarz on
their $y$ norms. The factor is $P^2(Q/P)^{3/2}$. Exchange
the inputs if $P>Q$.

**Planes.** The same bound holds if each $p$ selects partners
on an affine plane and at most $O(P^2)$ first keys share any
one plane. Let $T_{pq}$ be the zero or one recording this
selection. Every row sum of $TT^\top$ is at most
$$
 C(P^2 Q^2+P^3 Q).
$$
For fixed $p$ the repeated planes contribute $O(Q^2)$ points
each. Any other plane meets this one in at most a line, with
$O(Q)$ points. These counts follow by projection onto two
suitable coordinates or one, respectively. There are $O(P^3)$
possible first keys. Since $TT^\top$ is symmetric, use
$2x_p x_{p'}\le x_p^2+x_{p'}^2$ to bound
$\|T^\top x\|_{\ell^2}^2$ by this row bound times
$\|x\|_{\ell^2}^2$. Taking the square root gives (14) in
either order.

For $p\cdot q=0$ or $p\cdot k=0$ the planes have normal $p$,
so repeated normals up to scale cost only $O(P)$ keys.
For $q\cdot u_p=0$ with $u_p\ne0$, take a nonzero real or
imaginary part of $u_p$ as normal. Incompressibility puts
$p$ itself in the plane through zero. Thus at most $O(P^2)$
keys can share it. Use the same argument in reverse for the
other two conditions. If either velocity is zero at $t$,
$(A(t)-O(t))_+=0$ and the pair needs no estimate.

#### 1.25.11. Use the selection at the later date

Fix $t$. In (12) extend the nonnegative integral back to $s$.
The pairs being omitted are those chosen at $t$, even when
the integrand uses an earlier $v$. Bound the exponential by
$e^{-M_0^2(t-v)}$ on the block of §1.25.10. Apply (14) at
each $v$ to the two products on the right of (12).

Write $x_P(v),d_P(v)$ here for the $\ell^2$ norms of the
sequences of §1.25.7 on the full $P$ shell. An upper bound
for the omitted positive differences on this block, for the
output and plane choices together, is
$$
 C_L M_0^2\sqrt{m_0/M_0}\int_s^t e^{-M_0^2(t-v)}
            (d_P x_Q+x_P d_Q)(v)\,dv .
$$
This expression is continuous in $t$ and independent of the
choices. Add the estimates for the different omissions even
if they overlap. Use just the finitely many blocks meeting
$F\times F$.

Integrate in $t$ on $[s,b]$. At fixed $v$, the integral of
the exponential from $v$ to $b$ costs at most $M_0^{-2}$.
Writing $P=2^i,Q=2^j$ leaves the factor $2^{-|i-j|/2}$.
Its row and column sums are bounded by
$(1+2^{-1/2})/(1-2^{-1/2})$. Thus by weighted Cauchy–Schwarz
the integral of the sum over blocks is at most
$$
 C'_L\int_s^b \sqrt E\,\|V\|_0
 \le C'_L\sqrt M\left(\sqrt{M I}+\int_s^H\|g\|_0\right).
$$
Indeed $\|V\|_0\le W\sqrt Y+\|g\|_0$ by §1.25.1. We summed
the shell norms before using $\int Y\le M$.

Together with the first list in §1.25.7 this proves (11).
The moving omissions used no time derivative of any list.
The intervals in (12) were allowed to overlap throughout.

#### 1.25.12. Put the two orders back together

There is a further reason to keep the two orders of a pair
together. They always have the same product decay. Can the
pressure projection erase their sum even when both orders
are nonzero? Compare the pair test of Kishimoto and Yoneda
(§4.3). We will also recover what the projection removed.

Write $k=p+q$, $\alpha=q\cdot u_p$, $\beta=p\cdot u_q$ and
$$
 Z=-i(\alpha u_q+\beta u_p),\qquad T=\Pi_k Z .
$$
Here $Z$ is the vector before projection. Incompressibility
gives two equal contractions,
$$
 p\cdot Z=q\cdot Z=-i\alpha\beta .
$$
Thus $Z$ lies in the plane perpendicular to $p-q$. The
projection removes a multiple of $k$. When $|p|\ne|q|$ the
plane fixes exactly which multiple it removed,
$$
 Z=T-\frac{(p-q)\cdot T}{|p|^2-|q|^2}\,k .
$$
In particular the projected sum cannot vanish if both
transporting factors are nonzero. This calculation determines
the unprojected sum. It requires no reconstruction of either
input velocity.

The unequal-length premise matters. At $p=(1,0,0)$ and
$q=(0,1,0)$ take $u_p=(0,1,0)$ and $u_q=(1,0,0)$, the same
at opposite keys and zero elsewhere. Both transporting factors
are one and $Z=-ik$. The projection kills the whole sum.

Use one extra rate per first key in §1.25.7 to omit all
$|p|=|q|$. Also omit the plane cases there. Each remaining
pair has a nonzero projected sum of its two orders. Each
individual ordered product is nonzero as well. For instance,
if $\Pi_k u_q=0$, the nonzero $u_q$ is parallel to $k$ and
$q\cdot k=0$, already omitted.

This gives no lower bound on the size of the projected sum
relative to $|k|x_p x_q$. Different unordered pairs can also
cancel at the same output, as in §1.24.6.

#### 1.25.13. One finite set against all the lists

Use $J_F$ from §1.25.4 with the enlarged omissions of
§1.25.7. Increasing $R$ by $18$ covers the extra rate in
§1.25.12. The exclusions there are measurable since the
velocities are continuous.
Take any $1\le c<2$. For every attained prefix,
$$
 (1-c/2) I_F\le \int_s^b J_F
           +\frac{c X(a)^2}{4}+C(1+\sqrt I).
$$
Indeed split the sum of $A-cO$ into retained and omitted
pairs. The retained sum is at most $J_F$. Each omitted
term is at most $(A-O)_+$ since $c\ge1$. Use (11) and
then add $c$ times the earlier products **once**, using
§1.25.2 on the full set.

On this prefix $I$ is finite. Given $\eta>0$, choose $F$
large enough that $(1-c/2)(I-I_F)<\eta$. This **one set**
works for every allowed integrable choice of the lists.
For all of them,
$$
 \int_s^b J_F>(1-c/2)I-C(1+\sqrt I)-cX(a)^2/4-\eta .
$$
If $H$ is missed, prefixes with arbitrarily large $I$ exist
by §1.3.16. Otherwise the discounts would have a common
positive lower bound. So the price exceeds any given budget
on some prefix and finite set, even after all the omissions.
If $H$ is reached the upper bound $\int_s^H W^2$ still works.
This proves the equivalence of §1.25.4 with the enlarged lists.

For example take $c=3/2$. As $I$ grows the guaranteed fraction
approaches a quarter. Even if we omit an independently chosen
rate at **every** output, the remaining price must still
supply this much up to the displayed error. The example in
§1.25.6 explains why the comparison with an earlier value is
essential to our proof.

#### 1.25.14. How much came directly from the force?

In (12) the factor $d_p$ includes the force. We can remove
its direct contribution from the test while the velocity
throughout the calculation still follows the forced equation.

For any field $h$ put
$$
 \mathcal R_{pq}(h)=\int_r^t e^{-\lambda(t-v)}
    (h_p\otimes u_q+u_p\otimes h_q)(v)\,dv .
$$
Keep the same $r$ and $\lambda$ for each product as before.
By §1.25.7,
$$
 u_p(t)\otimes u_q(t)
 = e^{-\lambda(t-r)}(u_p\otimes u_q)(r)
       +\mathcal R_{pq}(B(u,u))+\mathcal R_{pq}(g).
$$
Replace $A_{pq}(t)$ in $J_F$ by the norm of the sum of the
first two terms. The absolute change in the price is at most
$\sum_{p,q\in F}|\mathcal R_{pq}(g)|$, by the two triangle
inequalities and the Lipschitz bound for the positive part.

At fixed $v$ a pair enters at dates from $v$ up to at most
$v+(\log 2)/\lambda$. Thus integrating its exponential costs
at most $1/(2\lambda)\le 1/(4|p||q|)$. Summing both terms
gives an integrated error bounded by
$$
 \frac12\int_s^b W_{-1}(g) W_{-1}(u)
 \le\frac12\left(\sum_{q\ne0}|q|^{-4}\right)^{1/2}
       \left(M\int_s^H W_{-1}(g)^2\right)^{1/2}.
$$
Use Cauchy–Schwarz against the squared slope. The lattice
sum converges by the shell count of §1.13.7. This bound is
uniform in the prefix and lists. The same arrival test
therefore works with the replacement. Use empty lists at
arrival and the error bound directly in §1.25.13 for a miss.

Can the nonlinear response left in this sum sustain the
required excess on one motion? We have no general bound for
it. A bound on the number of reversals at each fixed row
would still leave the moving rows of §1.24.4.

#### 1.25.15. How small can a transporting factor be?

Nonvanishing in §1.25.12 gave no size. Could the products
needed in §1.25.13 all have arbitrarily small transporting
factors? Fix $t$ and $p\ne0$ with $v=u_p(t)\ne0$. In a single
shell $Q\le |q|<2Q$ consider the partners satisfying
$$
 |q\cdot v|\le \frac{|v|}{8|p||q|}.                              \tag{15}
$$
**They all lie in one plane through the origin containing
$p$.** Indeed take any two such partners $q,r$. The cofactor
identity and $p\cdot v=0$ give
$$
 \det(p,q,r)v=(q\cdot v)(r\times p)+(r\cdot v)(p\times q).
$$
It holds componentwise also for complex $v$. Each term on
the right has norm at most $|v|/4$ since the two partner
lengths are within a factor two. Thus the integer determinant
has magnitude at most $1/2$. It must be zero. Choose any
partner independent of $p$ to span the plane with $p$. If
none exists any plane containing $p$ works.

The shell matters. Take $p=e_z$, $q=e_x$, $r=(32,1,0)$ and
$v=(1,-32,0)$. Both inequalities hold, but the determinant
is one.

We can therefore enlarge the omissions of §1.25.7 to include
(15) and its reverse. Choose the plane separately for each
$p$, partner shell and date. On any one block at most
$O(P^2)$ first keys can share a plane, since each lies in it.
This is exactly the premise used in §1.25.10. When $v=0$
the omitted positive difference is zero as before.

Also omit $\big||p|-|q|\big|\le1$. For $a=|p|\ge1$ the
unit cubes centred at such nonzero $q$ have disjoint interiors
in the annulus $(a-2)_+\le |x|\le a+2$. Its volume is
$O(a^2)$, and $|q|\ge a/2$. Thus a fixed increase of $R$
in §1.25.3 suffices. With these additions (11) and the
conclusion of §1.25.13 still hold.

#### 1.25.16. How much of a pair survives projection?

Write $a=|p|$, $b=|q|$ on this page. Keep the notation
$\alpha,\beta,Z,T$ of §1.25.12. At $k=p+q\ne0$,
$$
 |k|^2(p\cdot T)=(b^2-a^2)(p\cdot Z).
$$
Indeed $k\cdot Z=2p\cdot Z$ and
$2p\cdot k=|k|^2+a^2-b^2$. Insert both into the formula
for the projection. Taking lengths gives
$$
 |a-b|\,|\alpha\beta|
 \le (a+b)\min(a,b)|T|\le 2ab|T|.
$$
Here $|k|\le a+b$ and $|p\cdot T|=|q\cdot T|$.

Outside (15) and its reverse, multiply the two lower bounds
for $|\alpha|$ and $|\beta|$. For $|a-b|>1$ we obtain
$$
 x_p x_q\le w_{pq}|T|,\qquad
 w_{pq}=\frac{128a^3 b^3}{|a-b|}.                                \tag{16}
$$
The factor grows quickly. This is a real loss for these
exclusions. For a positive integer $N$ take
$$
 \begin{aligned}
 p&=(N,0,0),&q&=(1,N+1,0),&d&=1/(ab),\\
 u_p&=(0,d/(N+1),1),&
 u_q&=(d/N,-d/(N(N+1)),-1).
 \end{aligned}
$$
Use the same data at the negative keys and zero elsewhere.
Both vectors are transverse. Here $b-a>1$, the three key
dot products in §1.25.7 are nonzero, and $\alpha=\beta=d$.
Both velocity lengths tend to one. In particular both
transporting factors exceed the thresholds for large $N$.
Yet $k=(N+1,N+1,0)$ and
$$
 T=-\frac{i d^2}{N(N+1)}(1,-1,0).
$$
Thus $|T|$ is of order $N^{-6}$. This example tests a
single pair. It says nothing about how many such pairs
can occur together on a motion.

#### 1.25.17. Compare the projected sums with their own past

Keep any finite set $F$ of nonzero keys. From $F\times F$
take all ordered pairs with $\big||p|-|q|\big|>1$. We may
further drop up to $L$ rates per output. Call the resulting
set $S$. Choose it once for this prefix. The choice may
use the whole prefix. Keep both orders in the count, as
in $W_F^2$, and write $T_{pq}$ for the **sum** of the two
orders after projection. Put
$$
 D_{pq}(t)=w_{pq}|T_{pq}(t)|,\qquad D_S=\sum_{(p,q)\in S} D_{pq}.
$$
At both ends of the comparison use this same quantity. For
$1\le c<2$ put
$$
 P_S(t)=\left(\sum_{(p,q)\in S}
  \big[D_{pq}(t)-c e^{-\lambda_{pq}(t-r_{pq})}D_{pq}(r_{pq})\big]
       \right)_+ ,
$$
where $r_{pq}=\max(s,t-(\log 2)/\lambda_{pq})$ as before.
Here every term uses the actual projected interactions on
the forced motion. Nothing else is tested at the earlier date.

**Claim.** Fix $L,c$. The motion reaches $H$ exactly when a
single bound on $\int_s^b P_S$ works on every attained
prefix and every $F$, with some allowed choice of $S$ for
each. At arrival the same bound works for all choices.

The half-life calculation of §1.25.2 gives
$$
 (1-c/2)\int_s^b D_S
    \le\int_s^b P_S+\frac c2\sum_{(p,q)\in S}
                             \frac{D_{pq}(s)}{\lambda_{pq}} .     \tag{17}
$$
Indeed the projected sums are continuous and their two
orders have the same heat rate. The estimate of the earlier
integral applies to each $D_{pq}$. Sum before taking the
positive part. The set $S$ stays fixed in (17). We will
still use moving omissions to bound its left side from below.

#### 1.25.18. Can the weights alone exhaust the budget?

First we prove, for every state, uniformly in $S$,
$$
 D_S\lesssim \|u\|_5^2 .
$$
Write $m=|p|$, $n=|q|$ and $z_p=m^5 x_p$. By §1.1.4,
$|T_{pq}|\le |k|x_p x_q\le(m+n)x_p x_q$. Thus it suffices
to sum $z_p z_q$ with the weight
$$
 \frac{m+n}{m^2 n^2 |m-n|},\qquad |m-n|>1.
$$
Outside $m/2\le n\le 2m$ this is at most $3/(m^2 n^2)$.
Use Cauchy–Schwarz and $\sum_{p\ne0}|p|^{-4}<\infty$.
Inside that range it is $O(m^{-3})$ with $O(m^3)$ partners
in each row, and similarly in each column. Use
$2z_p z_q\le z_p^2+z_q^2$. This proves the bound. In
particular the initial sum in (17) is bounded independently
of $F$ and $S$.

An attained arc takes values in $H^5$ but we assumed
continuity only in $H^3$. To check the time integral, take
$j=3,4$ in turn. Testing the row equations against
$|p|^{2j}\overline{u_p}$ and using $2xy\le x^2+y^2$ gives
$$
 \int_s^b\|u\|_{j+1}^2
 \le \|u(s)\|_j^2+\int_s^b\|B(u,u)+g\|_{j-1}^2 .
$$
Integrate on finite sets first, drop the nonnegative end
term and increase the sets. By transversality the derivative
in $B$ can be taken at the output. The convolution inequality
and $|p+q|^j\le2^{j-1}(|p|^j+|q|^j)$ give
$\|B(u,u)\|_{j-1}\le2^j W\|u\|_j$.
Both $W$ and $\|u\|_3$ are bounded on this arc. The first
step gives $\int\|u\|_4^2<\infty$, the second
$\int\|u\|_5^2<\infty$.

At arrival take the full arc. Since $P_S\le D_S$, its
integral has one bound for all choices on all prefixes.

#### 1.25.19. What a missed horizon requires of the projected sums

Suppose $H$ is missed. On any attained prefix put
$I=\int_s^b W^2$. Use §1.25.13 with multiplier **one** for
the products of lengths, with the enlarged omissions in
§1.25.15 and $\eta=1$. It gives one finite $F$ before any
choice of $S$.

For each choice of $S$ in §1.25.17, remove from the scalar
comparison everything outside $S$ and also the pairs satisfying
(15) or its reverse at the current date. These additional
omissions are measurable by continuity. The resulting
$J_F(t)$ is at most the sum of $x_p x_q$ on the remaining
pairs. By (16) this is at most $D_S(t)$. The small factors
may change at every date. We used them only to bound $D_S$
from below.

Consequently **every** such $S$ satisfies
$$
 \int_s^b D_S>\tfrac12 I-C(1+\sqrt I)
$$
with a common constant after absorbing the initial allowance
and $\eta$. Now use (17) with the given $c$ and §1.25.18.
Increasing the constant if necessary gives
$$
 \int_s^b P_S>\tfrac12(1-c/2) I-C'(1+\sqrt I).
$$
There are attained prefixes with arbitrarily large $I$.
This proves the claim of §1.25.17. For $c=3/2$ the coefficient
is $1/8$ with the weights (16). In particular a miss requires
arbitrarily large excess in a comparison using only projected
sums of two orders, their keys and their own earlier values.
The factor of order $N^6$ in §1.25.16 is a reason to keep the
weights explicit. This proof gives no such conclusion for
unweighted sums.

The date dependence of the choices differs in the two tests.
Section 1.25.13 permits changing the omitted rates at each
date. Here each output may choose its own rates, but must
hold them fixed over the prefix so that (17) applies.

#### 1.25.20. Does a whole rate survive?

What if we add **all** projected vectors of the same rate
at an output before taking a length? In §1.24.6 the reverse
orders vanished. Both pairs there would already be removed
by (15). Here is a cancellation that survives those exclusions.

Use the two keys and coefficients
$$
 p=(1,1,0),\quad q=(3,-1,0),\qquad
 u_p=(1,-1,0),\quad u_q=(1,3,0).
$$
Reflect both the keys and the velocities in $y=0$ to
obtain a second pair. Include the same real coefficients
at the four negative keys. Set all other coefficients to
zero. This is a transverse field. At $k=(4,0,0)$ only
these two unordered pairs contribute, both at rate $12$.

In the first pair $\alpha=\beta=4$,
$|q|-|p|=\sqrt{10}-\sqrt2>1$, and
$p\cdot q=2$, $p\cdot k=4$, $q\cdot k=12$. Neither
transporting factor satisfies (15). The same holds after
reflection. Yet their projected sums are
$$
 T_{pq}=-8i e_y,\qquad T_{\rm reflected}=8i e_y .
$$
Hold this polynomial field fixed with the prescribed
constant force $g=-\Delta u-B(u,u)$. The cancellation
persists. With $c=1$ each pair exceeds its heat prediction
at every date after the start. The summed vector and its
heat prediction are both zero throughout.

This motion reaches every finite horizon. The example
prevents recovering the individual contributions from one
summed rate. Can cancellations of this kind persist across
enough outputs and rates on **one motion** to hide the excess
required by §1.25.19? The comparison above leaves this open.

### 1.26. Can the same rows cancel everywhere?

#### 1.26.1. Three requests for a cancellation

In §1.25.20 we found two nonzero vectors whose sum was zero.
How freely could we have specified the second vector? Try
asking for three cancellations at once.

Choose three distinct positive integers. For each $m$ among
them take two keys and velocities
$$
 p_m=(m,0,0),\quad q_m=(m,1,0),\qquad
 u_{p_m}=A_m e_y,\quad u_{q_m}=B_m(-1,m,0),
$$
with all six coefficients nonzero. Include their conjugates
at opposite keys. Set the rest to zero.

Take any two indices $m<n$. At output $(m+n,1,0)$ and
rate $m^2+n^2+1$ the only occupied unordered pairs are
$\{p_m,q_n\}$ and $\{p_n,q_m\}$. The heights have to be
zero and one, and the sum and sum of squares determine the
two horizontal coordinates up to exchange.

Write $d=n^2-m^2$. In §1.25.12 the vector before projection
for the first pair is $-i A_m B_n(-1,n-m,0)$. Test it
against $(-1,m+n,0)$, already perpendicular to the output.
The other pair exchanges $m,n$. Both have zero last component,
so cancellation is equivalent to
$$
 (1+d)A_m B_n+(1-d)A_n B_m=0 .
$$
For $b_m=B_m/A_m$ this requires
$$
 b_n=f(d)b_m,\qquad f(d)=\frac{d-1}{d+1}.
$$

Any two of our three requests can be met. Choose a nonzero
ratio at their shared index and solve for the others. For
all three we need $f(a+b)=f(a)f(b)$, where $a,b$ are the
two successive differences of squares. But $f$ is strictly
increasing and takes values between zero and one here. For
indices $1,2,3$ the two routes demand $b_3=b_1/3$ and
$b_3=7b_1/9$.

#### 1.26.2. A shortest pair

We will need no special arrangement of the keys now.
Fix any one state. Call a key **occupied** if its velocity
is nonzero. For two keys $p,q$ let $T_{pq}$ be the projected
sum of the two orders in §1.25.12. Call the pair **active**
if $T_{pq}\ne0$ and **quiet** otherwise. An active pair has
both keys occupied and $p\ne\pm q$, by transversality.

At output $k$ and product rate $\rho$ write
$$
 G_{k,\rho}=\sum_{\substack{p+q=k\\|p|^2+|q|^2=\rho}}
                 -i(q\cdot u_p)\Pi_k u_q .
$$
This counts ordered pairs. Equivalently add $T_{pq}$ once
per unordered pair. The diagonal contributes zero. At $k=0$
every term is zero. This notation groups terms in an identity.
It specifies no order of operations for the motion.

**Claim.** If any active pair exists, take **any** one
minimizing $|p-q|^2$ over all active pairs. At its output
and rate it is the only unordered pair of occupied keys.
In particular
$$
 G_{p+q,\,|p|^2+|q|^2}=T_{pq}\ne0 .
$$
The support can be infinite. The squared distances are
nonnegative integers, so the minimum exists. Once we have
such a pair, the argument for uniqueness uses the geometry
of the keys and the presence of their opposites.

Indeed fix $k,\rho$. Every representation satisfies
$$
 |p-q|^2=2\rho-|k|^2,\qquad p+q=k .
$$
Thus the pairs are diameters of one sphere about $k/2$.
There are finitely many lattice points on it.

How many ordered pairs are there before we require both keys
to be occupied?
Let $r_3(D)$ count integer triples of squared length $D$,
including all signs and orders. The first cube shell of §1.13.7,
for example, splits across three spheres. The
[sphere counts, A005875](https://oeis.org/A005875) give
$r_3(1)+r_3(2)+r_3(3)=6+12+8=26$.

Here $D=2\rho-|k|^2$ and $p-q$ must match $k$ modulo two
so that halving $k\pm(p-q)$ gives integers. If $k$ has $h$
odd coordinates we need $D\equiv h\bmod 4$ since each odd
square contributes one. Then exactly $h$ coordinates are odd
and permutations give each choice equally often. This leaves
$r_3(D)/\binom{3}{h}$ ordered pairs.

Now suppose our shortest active pair $\{p,q\}$ shares the
sphere with a different diameter $\{r,s\}$. Then
$$
 |p-r|^2+|p-s|^2=|p-q|^2,
$$
and likewise with $q$ in place of $p$. All four distances
across the two diameters are strictly smaller. So for our
shortest active pair all four crosses are quiet. We must
show that $r,s$ cannot both be occupied.

#### 1.26.3. Unequal lengths

Suppose all four keys are occupied. For a quiet pair of
unequal lengths, **both** transporting factors vanish. By
§1.25.12 the unprojected sum vanishes too, and its contraction
gives the product of the two factors zero. In the sum the
remaining factor multiplies a nonzero velocity, so it is
zero as well.

If $\{|p|,|q|\}$ and $\{|r|,|s|\}$ have no common length,
apply this to all four crosses. Then $u_p$ annihilates
$r,s$ and $p$, hence $q=r+s-p$ too. Similarly $p\cdot u_q=0$.
This contradicts activity. If one length is common then
both match by the equality of the rates.

After exchanging $r,s$ if needed, suppose
$|p|=|r|\ne|q|=|s|$. Now $p,s$ are independent. Indeed
for $d=p-r=s-q$ we have
$$
 p\cdot d=s\cdot d=|d|^2/2>0.
$$
Proportionality would give $p=s$. Similarly $q,r$ are
independent. The quiet pair $p,s$ has both velocities
perpendicular to both keys. In three dimensions this leaves
one complex line. Thus for nonzero scalars $A,B$,
$$
 u_s=A u_p,\qquad u_r=B u_q .
$$
Write $Z_{pq}$ for the sum before projection. Since
$r\cdot u_p=q\cdot u_p$ and $s\cdot u_q=p\cdot u_q$,
$$
 Z_{pr}=B Z_{pq},\qquad Z_{qs}=A Z_{pq}.
$$
The two projections on the left vanish. But $Z_{pq}\ne0$,
so both $p+r$ and $q+s$ lie on its line. Neither can be
zero since opposite keys give zero unprojected sum.
Their sum is $2k\ne0$. This makes $T_{pq}=0$, again
a contradiction. It remains to consider four equal lengths.

#### 1.26.4. Which velocity lines can be quiet together?

Suppose all four keys have length $\ell$. Write
$$
 \begin{aligned}
 p&=He+Rx,& q&=He-Rx,\\
 r&=He+Ry,& s&=He-Ry,
 \end{aligned}
 \qquad H=|k|/2,\quad e=k/|k|,\quad \ell^2=H^2+R^2 .
$$
Here $H,R>0$ and $x,y$ are unit vectors perpendicular to
$e$. Put $c=x\cdot y$, $t=e\cdot(x\times y)$, so
$c^2+t^2=1$ and $t\ne0$. The two directions are measured
in the same plane, with no need to order the four keys.

At $p$ write $v_x$ for the two complex coordinates of $u_p$
in the orthonormal frame
$$
 \left(\frac{Hx-Re}{\ell},\ e\times x\right).
$$
Use the analogous frames at the other three keys. Put
$$
 M(c,t)=
 \begin{pmatrix}a&b\\-b&a\end{pmatrix},\qquad
 a=R^2+(\ell^2+H^2)c,\quad b=2H\ell t .
$$
This matrix is invertible. If $t=0$ the diagonal entries
are $2\ell^2$ or $-2H^2$, and otherwise $a^2+b^2>0$.

**Rule.** The pair $p,r$ is quiet exactly when $v_y$
lies on the complex line of $M(c,t)v_x$. Indeed
$(p-r)\cdot Z_{pr}=0$ by §1.25.12. Since $p+r$ is
perpendicular to $p-r$, it suffices to test $Z_{pr}$
against $p\times r$. Substitution gives
$$
 (p\times r)\cdot Z_{pr}
    =-i\,\frac{R^2(1-c)}{\ell}\det(M(c,t)v_x,v_y).
$$
For example, writing $v_x=(A,B)$ gives
$r\cdot u_p=R[H(c-1)A+\ell t B]/\ell$ and
$(p\times r)\cdot u_p=R[-\ell t A+H(c-1)B]$.
Exchange $x,y$ and reverse the cross product for the
other two factors. The rule also applies to $p,q$,
with $M(-1,0)=-2H^2 I$. Activity of $p,q$ therefore
means that $v_x,v_{-x}$ are independent.

#### 1.26.5. Two routes across the circle

All four crosses are quiet. The coordinate rule in
§1.26.4 can take the line at $p$ to the line at $q$ by
way of $r$ or by way of $s$. Thus both matrices
$$
 M(-c,t)M(c,t),\qquad M(c,-t)M(-c,-t)
$$
take $v_x$ into the line of $v_{-x}$. Add the matrices.
The off-diagonal entries cancel, giving
$$
 \begin{aligned}
 2\big(R^4-(\ell^2+H^2)^2 c^2-4H^2\ell^2 t^2\big)I
     =2\big(R^4 t^2-4H^2\ell^2\big)I .
 \end{aligned}
$$
The columns $v_x,v_{-x}$ are independent, so
$$
 R^4(1-c^2)=4H^2\ell^2 .                                        \tag{18}
$$

This is restrictive, but possible. We have yet to use the
fact that our velocity field is real. In particular the
key $-r$ is occupied. Where is it relative to $p,q$?

Equation (18) gives $R^2>2H^2$ and
$$
 (R^2-2H^2)^2-R^4c^2=8H^4>0 .
$$
Thus $R^2|c|<R^2-2H^2$. Both squared distances from
$-r$ to $p,q$ are strictly less than $|p-q|^2$,
$$
 |p+r|^2,\ |q+r|^2\ \le\ 4H^2+2R^2(1+|c|)<4R^2 .
$$
The pairs $p,-r$ and $q,-r$ must therefore be quiet too.

We now have two ways to determine the line of the velocity
at $-r$ from the one at $r$. These use the pairs through
$p$ and through $q$. The next step compares the two answers
in the common plane perpendicular to $r$.

#### 1.26.6. The opposite key

For any two nonparallel unit directions $n,m$ put
$N=(n\times m)/|n\times m|$. Write the velocities at
$\ell n,\ell m$ in the frames
$$
 (N\times n,N),\qquad (N\times m,N)
$$
as $(A,B)$ and $(C,D)$ respectively. The component along
$N$ of the two orders together is
$-i\ell|n\times m|(AD-BC)$. Thus when the two occupied
keys are quiet their coordinate lines agree.

Take $n=r/\ell$, $m=p/\ell$. Going from $n$ through $m$
to $-n$ uses the same $N$ on both steps. At $-n$ the first
frame vector reverses while the second stays fixed. So
the line of $u_{-r}$ in $r^\perp$ is the reflection of
the line of $u_r$ about the axis $r\times p$. Going by $q$
gives a second reflection about $r\times q$. Compare
the closed chain of Kishimoto and Yoneda in §4.3.

These axes are neither parallel nor perpendicular. Indeed
$$
 (r\times p)\cdot(r\times q)
    =\ell^2(H^2-R^2)-(H^2+R^2c)(H^2-R^2c)=-R^4t^2 ,
$$
and the squared area of their parallelogram is
$\ell^2\det(r,p,q)^2=4H^2R^4\ell^2t^2>0$.

Choose a real orthonormal frame of $r^\perp$ with first
axis $(1,0)$. Write the direction of the second axis as
$(a,b)$ of unit length. Then
$ab\ne0$. For a complex column $(A,B)$ the two images are
$$
 (A,-B),\qquad
 \big((a^2-b^2)A+2ab B,\ 2ab A-(a^2-b^2)B\big).
$$
Their determinant $2ab(A^2+B^2)$ must vanish. This gives
$A^2+B^2=0$, an identity unchanged by real orthonormal
changes of frame. These are squares, with no conjugation.

In the frame of §1.26.4, $v_y$ must therefore lie on one
of the two lines $(1,\pm i)$. Every matrix $M$ preserves
each such line. The quiet pairs from $r$ to $p,q$ now
put $v_x,v_{-x}$ on the **same** line, contradicting
activity. This proves the claim of §1.26.2.

#### 1.26.7. What did the opposite key supply?

We used only the presence of $-r$ with a nonzero velocity.
Even its phase was immaterial. To see the effect of dropping
this premise, allow complex fields without the requirement
of conjugate coefficients. Use only the four keys
$$
 \begin{aligned}
 p&=(2,1,-2),&q&=(0,0,3),\\
 r&=(0,3,0),&s&=(2,-2,1).
 \end{aligned}
$$
Here $k=(2,1,1)$, $\ell=3$, $H^2=3/2$, $R^2=15/2$,
$c=1/5$ and $t^2=24/25$. Thus (18) holds. In the frames
of §1.26.4 take
$$
 v_x=(1,0),\quad v_{-x}=(0,1),\qquad
 v_y=M(c,t)v_x,\quad v_{-y}=M(-c,-t)v_x .
$$
Both products of matrices in §1.26.5 have zero diagonal
and are invertible. Thus all four crosses are quiet. Both
diameters are active, since the columns at $y,-y$ have
determinant $4H\ell t R^2\ne0$. The two diameters share
the shortest active distance, output and rate.

**Could they cancel?** At equal lengths $T_{pq}$ lies along
$k\times p$, by §1.25.12. The second vector lies along the
distinct line $k\times r$. Cancellation would need at least
three active diameters. If they were shortest, (18) would
apply to every two. Their three horizontal unit vectors
would have all pairwise dot products of one magnitude $d<1$.
The Gram determinant gives $1-3d^2\pm2d^3=0$, hence $d=1/2$.
Equation (18) now requires
$$
 3(1-u)^2=16u,\qquad u=H^2/\ell^2 .
$$
This is impossible since $u=|k|^2/(4\ell^2)$ is rational
and the discriminant is $448=64\cdot7$. Thus even without
opposite keys the shortest active distance leaves a
nonzero group on the lattice. Uniqueness can fail.

#### 1.26.8. Follow one cancellation

Return to real velocity fields. At the rate $12$ in
§1.25.20, the two diameters at $(4,0,0)$ have squared
distance $8$. Cross $p=(1,1,0)$ with the reflected partner
$s=(3,1,0)$. Their squared distance is $4$. Before projection
the sum of the two orders is $4i e_y$. Projecting gives
$$
 G_{(4,2,0),12}=T_{ps}=\frac{8i}{5}(-1,2,0).
$$
The second coordinates of the keys add to two here.
No other occupied unordered pair has this output. Thus the
same four velocities that gave zero at one output require
a nonzero value at another.

More generally, if an active pair has another occupied
diameter at its output and rate, some strictly closer pair
among the four endpoints and their negatives must be active.
Indeed §§1.26.3–6 used only quietness of shorter pairs
among these keys. If the new pair also has company, repeat.
The positive integer squared distance decreases strictly.

Consequently, at **any** given state,
$$
 \big(\forall k,\rho,\ G_{k,\rho}=0\big)
 \quad\Longleftrightarrow\quad
 \big(\forall p,q,\ T_{pq}=0\big).
$$
We may even restrict the right side to $|p-q|^2\le D$ if
we restrict the left side to $2\rho-|k|^2\le D$.
The descent compares identities at one state. It uses no
passage of time and gives no order in which the motion
must compute the terms.

The surviving pair could be very small. Also the vectors
at different rates can still cancel at a common output.
How many different rates at one output could a motion
afford to do without?

### 1.27. How many rates must act together?

#### 1.27.1. Keep the full vector at each output

Section 1.26 concerns exact zeros. A small surviving
contribution need give little control over the terms
that cancelled. We now allow cancellation both within and
between rates. We will show that missing a forced horizon
would require arbitrarily many distinct rates contributing
in a common direction at each of arbitrarily many outputs
**at once**.

Keep $a,g,s,H$ and any attained prefix $[s,b]$ of §1.25.1.
Write $W=W_0(u)$, $I=\int_s^b W^2$ and keep the bounds
$E\le M$, $\int_s^b Y\le M$. For a scalar function on
this prefix put
$$
 \mathcal N(f)=\left(\int_s^b f(t)^2\,dt\right)^{1/2}.
$$
At each nonzero output $k$ the actual nonlinear coefficient is
$$
 B_k=B(u,u)_k=\sum_\rho G_{k,\rho}.
$$
This regrouping of the absolutely convergent convolution
is valid by §1.1.4. The distinct product rates $\rho$ are
integers. For any finite set $F$ of nonzero outputs let
$$
 \Gamma_F=\sum_{k\in F}\frac{|B_k|}{|k|^2}.
$$
Only the **full vector** at each output enters this sum.
The weight uses the heat rate of the output, which can
differ from every contributing product rate.

**Claim.** The forced motion reaches $H$ exactly when
$\mathcal N(\Gamma_F)$ has a common finite bound over all
attained prefixes and all finite $F$.

At arrival $\Gamma_F\le W_{-1}(B)\le W^2/2$ by §1.1.4
and $|k|\ge1$. All prefixes agree with the attained arc,
on which $W$ is continuous. For the other direction we
will compare $\mathcal N(\Gamma_F)$ with $\sqrt I$.

#### 1.27.2. What overlapping heat integrals cost

Give each member $k$ of a finite set a positive number
$\mu_k$ and a continuous nonnegative function $h_k$. Put
$$
 y_k(t)=\int_s^t \mu_k e^{-\mu_k(t-v)}h_k(v)\,dv,\qquad
 Y_*=\sum_k y_k,\quad H_*=\sum_k h_k .
$$
Then
$$
 \mathcal N(Y_*)\le 2\mathcal N(H_*).                             \tag{19}
$$
The constant is independent of the number and spacing
of the rates. In particular there is no need to find
disjoint intervals for the different outputs.

Indeed $y_k'=\mu_k(h_k-y_k)$, with $y_k(s)=0$. Multiply
by $y_j$ and add the equation with the indices exchanged,
$$
 \frac{(y_k y_j)'}{\mu_k+\mu_j}+y_k y_j
   =\frac{\mu_k h_k y_j+\mu_j h_j y_k}{\mu_k+\mu_j}
   \le h_k y_j+h_j y_k .
$$
The integrated derivative on the left is nonnegative.
Integrate, then sum over all ordered pairs to get
$$
 \int_s^b Y_*^2\le 2\int_s^b Y_* H_*
    \le 2\mathcal N(Y_*)\mathcal N(H_*).
$$
This proves (19), including the case of a zero left side.

The normalization matters. A source $d_k$ entering an
equation $z'_k+\mu_k z_k=d_k$ contributes
$\int_s^t e^{-\mu_k(t-v)}d_k(v)\,dv$ to $z_k(t)$.
Its magnitude is bounded by $y_k$ with
$h_k=|d_k|/\mu_k$. This is how the weight in
§1.27.1 enters.

#### 1.27.3. How much must survive on one prefix?

Put $W_F=\sum_{k\in F}|u_k|$. The equation on each row gives
$$
 u_k(t)=e^{-|k|^2(t-s)}a_k+
     \int_s^t e^{-|k|^2(t-v)}\big(B_k(v)+g_k(v)\big)\,dv .
$$
Use (19) with $\mu_k=|k|^2$ and
$h_k=(|B_k|+|g_k|)/\mu_k$. Then
$$
 \begin{aligned}
 \mathcal N(W_F)&\le C_0+2\mathcal N(\Gamma_F),\\
 C_0&=\sqrt{H-s}\,W_0(a)
       +2\left(\int_s^H W_0(g(t))^2\,dt\right)^{1/2}.
 \end{aligned}                                                   \tag{20}
$$
Indeed the initial contribution to $W_F$ is at most $W_0(a)$,
and the force contributes at most $W_0(g)$ to the sum of
the $h_k$. Apply the triangle inequality in time. These
two allowances use only the given data.

On this prefix increase $F$ to all nonzero keys. Then
$\mathcal N(W_F)$ increases to $\sqrt I$. In particular
for every $\eta>0$ there is one finite $F$ on which
$$
 \sqrt I<C_0+2\mathcal N(\Gamma_F)+\eta .
$$
If the right side has a uniform bound for all prefixes,
§1.3.16 gives arrival. This proves the claim of §1.27.1.

The finite set was chosen by the mass of the velocity on
this prefix. We may now test the very same $F$ against
different accounts of which rates contributed to $B_k$.
How much could we lose by taking away the largest group
at each output?

#### 1.27.4. How large can one rate be?

At each date put
$$
 m_k=\sup_\rho |G_{k,\rho}|,\qquad
 h_k=\frac{1}{|k|}\sup_\rho
       \sum_{\substack{p+q=k\\|p|^2+|q|^2=\rho}} x_p x_q ,
 \qquad x_p=|u_p| .
$$
Transversality gives $q\cdot u_p=k\cdot u_p$. Thus
$m_k/|k|^2\le h_k$. Both suprema are continuous in time.
Indeed the change of any restricted convolution of the
products between states $u,v$ is at most
$(\|u\|_0+\|v\|_0)\|u-v\|_0$ by Cauchy–Schwarz. For the
vector convolution include the factor $|k|$. These estimates
are uniform in the restriction.

We claim, with a numerical constant,
$$
 \sum_{k\ne0} h_k \le C\sqrt{EY}.                                 \tag{21}
$$
Select one rate independently at each of finitely many
outputs. We bound the sum for these choices and then
take suprema. Work on the shells $P,Q$ of §1.25.10,
with $X_P$ the $\ell^2$ norm of $x$ on shell $P$.
Suppose $P\le Q$. If $P\le Q/4$ then $|k|>Q/2$, so
(14) divided by $Q/2$ costs at most
$C\sqrt{PQ}\,X_P X_Q$.

For $Q/2\le P\le Q$ also restrict $K\le |k|<2K$.
Partition both input shells on a common grid of half-open
cubes of side $2K$. A cube meets at most $27$ partner
cubes under $|p+q|<2K$, in either direction. Indeed each
pair of coordinate indices sums to $-2,-1$ or $0$.
Apply (13) on each cube pair and divide by $K$. Summing
by Cauchy–Schwarz with this bounded multiplicity costs
at most $C K X_P X_Q$. Summing dyadic $K\le2Q$ gives
again $C\sqrt{PQ}\,X_P X_Q$.

Finally $\sqrt{PQ}=Q\sqrt{P/Q}$. At fixed dyadic ratio,
$\sum X_P Q X_Q\le\sqrt{EY}$ by Cauchy–Schwarz. Sum
the geometric series and exchange the inputs for $P>Q$.
This proves (21).

#### 1.27.5. One bound against all the choices

Fix $0\le\alpha<1/2$, $A\ge0$ and an integer $L\ge0$.
On any attained prefix use the finite set $F$ of §1.27.3.
For any continuous $D$ we have
$$
 \begin{aligned}
 (\tfrac12-\alpha)\sqrt I
   <\mathcal N\big((\Gamma_F-\alpha W-D)_+\big)
        +\mathcal N(D)+(C_0+\eta)/2 .
 \end{aligned}
$$
Indeed $\Gamma_F\le(\Gamma_F-\alpha W-D)_++\alpha W+D$.
Use the triangle inequality. In particular take
$$
 D=A+L\sum_{k\in F}\frac{m_k}{|k|^2},\qquad
 \mathcal N(D)\le A\sqrt{H-s}+CLM ,
$$
by (21), $E\le M$ and $\int_s^b Y\le M$.

If $H$ is missed, the time size
$\mathcal N((\Gamma_F-\alpha W-D)_+)$ therefore exceeds
any prescribed bound on some prefix and finite set.
This requires a positive excess on a set of positive
duration. It cannot be supplied at an isolated date.

For each output now remove any $L$ or fewer whole rates
from $B_k$. Call the remaining vector $\widetilde B_k$.
At every date
$$
 |\widetilde B_k|\ge (|B_k|-L m_k)_+ .
$$
In fact for $B_k\ne0$ its real component along $B_k$ is
at least $|B_k|-L m_k$, by taking the real part of the
inner product with $B_k/|B_k|$. Thus even after all the
choices, the sum of $|\widetilde B_k|/|k|^2$ over $F$
exceeds $\alpha W+A$ by at least the original excess
wherever it was positive.

This gives another equivalent test for arrival. In
§1.27.1 allow such removals, changing freely at every
date and output. Require one bound, with some measurable
choice for each prefix and $F$. At arrival take empty
lists. For a miss use the preceding estimate with
$\alpha=A=0$.

#### 1.27.6. Many rates at many outputs at once

A miss would require more than the failure of a finite
budget. Give **any** integers $N,L\ge1$. On an attained
interval of positive length there would be at least $N$
distinct outputs, each with more than $L$ distinct product
rates having strictly positive component along the actual
nonlinear coefficient of that output. Even the outputs
and the witnessing rates can be held fixed on this interval.

Indeed take $A=NM+1$ in §1.27.5 and any date of positive
excess. Put
$$
 V=\{k\in F: |B_k|>L m_k\}.
$$
Then
$$
 \alpha W+A
   <\sum_{k\in V}\frac{|B_k|-L m_k}{|k|^2}
   \le M\sum_{k\in V}\frac1{|k|}\le M\,\#V .
$$
Here $|B_k|\le |k|\sum_{p+q=k} x_p x_q\le |k|E$.
Thus even $N$ outputs would be too few. We can exclude any
prescribed finite set of outputs by increasing $N$ by
its cardinality.

At each $k\in V$ we have
$$
 |B_k|^2=\sum_\rho\operatorname{Re}
                       \langle B_k,G_{k,\rho}\rangle .
$$
Each summand is at most $|B_k|m_k$. If at most $L$ were
positive, their sum would fall short. Select $L+1$ positive
ones for each of $N$ outputs. Their strict inequalities
persist on a common interval by continuity. The directions
$B_k$ themselves can change.

The conclusion can be required after any earlier attained
date strictly below $H$. Apply the argument starting with
the state there. Arrival from that state under the continuing
force would give arrival of the original motion by joining
the arcs.

#### 1.27.7. Let the vectors cancel over time too

In §1.27.5 we took lengths of the remaining vectors at each
date. We can first integrate their signed contributions.
On the attained prefix let
$$
 R_k(t)=\int_s^t e^{-|k|^2(t-v)}
   \left(B_k(v)-\sum_{\rho\in U_k(t,v)}G_{k,\rho}(v)\right)dv .
$$
Use measurable lists of at most $L$ rates. The list may
depend even on both dates. We have
$$
 \left|\mathcal N\left(\sum_{k\in F}|R_k|\right)
                 -\mathcal N(W_F)\right|\le C_0+2CLM .
$$

Indeed the removed source at $v$ has length at most
$L|k|^2 h_k(v)$ with $h_k$ from §1.27.4. This bound is
independent of $t$. Apply (19) to $L h_k$ and then (21).
The removed integrals cost at most $2CLM$ in the time
size of the sum of their lengths. The initial and force
terms in the row formula cost at most $C_0$ just as in
§1.27.3. The two triangle inequalities give the claim.

Thus at arrival the responses have a common bound for all
the choices. For a miss there would be prefixes and finite
sets on which their time size is arbitrarily large for
**every** such choice. Use the same $F$ approximating
$\sqrt I$ as in §1.27.3.

The two conclusions answer different questions about
simultaneous cancellation. At one state a second occupied
diameter demands a shorter active pair if the first pair
is active. On a motion missing a horizon even the vectors
left after summation over rates and integration against
heat would have to supply unbounded time size. Neither
argument has given a general bound on this last quantity.

Can the same coefficients meet the simultaneous requirements
of §1.27.6 while supplying this much of the motion over
their overlapping heat intervals?

### 1.28. How many derivatives can vanish together?

#### 1.28.1. A cancellation at every output

At a single output we could add up all its rates and get
zero. Could that happen at **every** output of one state
with an active pair? Could the same cancellations hold
after weighting the rates by *any polynomial*?

Write $X=(x,y)$ and $JX=(-y,x)$. Choose a smooth, nonnegative,
nonzero $\psi(X)=\phi(|X|^2)$ supported strictly inside the
unit disc. Extend periodically, independently of the third
coordinate. Take
$$
                 a=(J\nabla\psi,0).
$$
This is a smooth real velocity of mean zero and divergence
zero. Every $\Delta^j a$ has the form $(f(|X|^2)JX,0)$
on the disc and vanishes near its rim. Indeed the Laplacian
commutes with $J\nabla$ and preserves radial symmetry.

For two such fields $v,w$ with factors $f,h$, respectively,
$$
             (v\cdot\nabla)w=(-fhX,0).
$$
The derivative along $JX$ kills $h$ and takes $JX$ to
$-X$. The result is a gradient, with potential
$-\tfrac12\int_0^{|X|^2} f(s)h(s)\,ds$ constant outside
the disc. Projection kills it. Thus even the ordered
terms $B(\Delta^i a,\Delta^j a)$ vanish for every $i,j$.

Expand $\rho^m=(|p|^2+|q|^2)^m$ at each output. This gives
$$
 \sum_\rho \rho^m G_{k,\rho}(a)
 =(-1)^m\sum_{j=0}^m \binom{m}{j}
     B(\Delta^j a,\Delta^{m-j}a)_k=0.                         \tag{22}
$$
Smoothness gives absolute convergence for each $m$. We
still have to find an active pair.

#### 1.28.2. The coefficient at rate three

Take $p=(1,0,0)$, $q=(1,1,0)$ and $k=p+q=(2,1,0)$.
Write $A=\widehat\psi_p$ and $D=\widehat\psi_q$. Both
are real by symmetry and strictly positive. On the support
both phases have absolute value at most $\sqrt2<\pi/2$,
so both cosines are positive. Thus
$$
          a_p=iA(0,1,0),\qquad a_q=iD(-1,1,0).
$$
The two orders give $-iAD(1,0,0)$ before projection.
The squared separation is one, so a second unordered
pair at the same output and rate would give a positive
integer less than one by §1.26.2. Consequently
$$
        G_{k,3}(a)=T_{pq}=-\frac{iAD}{5}(1,-2,0)\ne0 .
$$
In (22) the other rates must supply exactly $-3^m G_{k,3}$
for every $m$. Infinitely many must contribute. Otherwise a
polynomial equal to one at three and zero on the others
would contradict (22).

What if we let each input diffuse? Write $h(t)=e^{t\Delta}a$.
The row becomes
$$
          B_k(h(t))=\sum_{n\ge0}e^{-nt}G_{k,n}(a).             \tag{23}
$$
This cannot vanish throughout any open interval of positive
times. In the variable $z=e^{-t}$ the power series is analytic
on $|z|<1$. Vanishing on an interval would make its coefficient
at degree three zero. Yet every right derivative at $t=0$
vanishes by (22). That date corresponds to $z=1$.


#### 1.28.3. Which derivatives belong to the coast?

For any smooth initial state $v$ let $u$ be its unforced
motion and put $b(t)=B(u(t),u(t))$. Suppose all derivatives
of $b$ of orders less than $m$ vanish at zero, **at all
outputs together**. Then
$$
 u^{(j)}(0)=\Delta^j v\quad(0\le j\le m),\qquad
 b_k^{(m)}(0)=(-1)^m\sum_n n^m G_{k,n}(v).                    \tag{24}
$$
The first assertion follows successively from $u'=\Delta u+b$.
For the second differentiate the two factors and use the
binomial expansion in (22). This includes $m=0$. By induction
the first order to survive anywhere is the same for these
derivatives and for the moments. The first order may be
infinite. Vanishing at just one output would give no such
control on its inputs.

**Through the initial date.** Fix $H>0$ and a jointly smooth projected force
$g$ on $[0,H]$. For paths of states from $v$,
**arrival is equivalent to existence of a smooth periodic pair**
solving the equation with this force and zero pressure mean.
Equation (24) still concerns the unforced coast.

Write $R_j(a)=\sup_{t,k}|k|^j|a_k(t)|$, taking $0^0=1$.
Reading mode $k$ after translation by $x$ gives $e^{ik\cdot x}a_k$.
Differentiate this identity under the normalized integral on a period
cube. Spatial derivatives bring down the components of $ik$. Time
derivatives act on the field. Compactness gives finite $R_j$ for $v$,
$g$ and every time derivative of $g$, including at the ends.

Suppose an arc arrives. Put $M=\sup_t W_0(u(t))$, finite by
§1.1.4. Thus $R_0(u)\le M$. If $R_j(u)\le A$, use
$|k|^j\le2^j(|p|^j+|k-p|^j)$ in the convolution. Incompressibility
lets us charge the gradient to $k$, giving
$$
 |k|^j|B_k(u,u)|\le 2^{j+1}|k|AM,\qquad
 R_{j+1}(u)\le R_{j+1}(v)+2^{j+1}AM+R_j(g).
$$
Indeed each nonzero row damps at rate $|k|^2$. Multiply by
$e^{|k|^2t}$ and use §1.1.5 with the indicated bound on the input. Integration pays $|k|^{-2}$ against one power of $|k|$ from convection.
This gains one order at a time, uniformly through $H$.

Four spare powers give a summable majorant by §1.1.4.
Hence convolution is continuous on smooth fields in these bounds.
The continuous row equations integrate through $H$, giving
$u'=\Delta u+B(u,u)+g$ one-sided at the ends. Iterate by the
product rule. Each derivative retains every spatial order, so
all mixed derivative series converge uniformly.

Put $N=(u\cdot\nabla)u$. Take $p_0=0$ and
$p_k=i k\cdot N_k/|k|^2$ for $k\ne0$. This gives a real periodic
pressure with $\nabla p=-(I-\Pi)N$, so $u'+N=\Delta u-\nabla p+g$.
This multiplier gains one space order and commutes with time derivatives.
Both fields are jointly smooth through zero. The forward argument assumes
arrival at $H$. Conversely, extracting coefficients from this equation
recovers the row law. The same bounds give $H^3$ continuity.
Thus the constant-one test of §1.3.18 detects exactly this existence.

**Why specify the datum?** Take the global shear
$$
 u(t,\xi)=e_y\sum_{n\ge1}\frac{e^{-n^2t}\cos(nx)}{8n^6}.
$$
Transport vanishes. At zero each pair contributes $1/(128n^2)$
to the squared norm of order five but $1/128$ at order six.
Thus the datum lies in $H^5$ and fails to lie in $H^6$.
Yet $W_{-1}=\sum n^{-7}/8<1/3$ (§1.1.7).
Every row is entire in time. The sum fails to be smooth
at launch. At $x=0$ the third time
derivative of the second component is $-\sum e^{-n^2t}/8$
for $t>0$, unbounded towards zero. Restart at any positive
date and the Gaussian factor controls every mixed derivative.

#### 1.28.4. A row with every derivative zero at release

Release $\epsilon a$ for the circular field of §1.28.1.
For all sufficiently small $\epsilon>0$ the coast $u$ is
global by §1.1.7. By (22) and (24) **every** derivative
of $B(u,u)$ at release is zero, including its value.

Still take $k=(2,1,0)$. Fix $t_*>0$ with $B_k(h(t_*))\ne0$
by §1.28.2. We claim that for all sufficiently small positive
$\epsilon$ the same row on the actual coast is nonzero at
$t_*$. Write $w=u/\epsilon$ and $z=w-h$. Then
$$
 w'=\Delta w+\epsilon B(w,w),\qquad
 \tfrac12(\|z\|_0^2)'+\|z\|_1^2
 =-\epsilon\Re\langle h,B(w,w)\rangle .
$$
Indeed the pairing with $w$ has zero real part by total
work cancellation. Also $\|w\|_0\le\|a\|_0$, and at any
output $j$ we have $|B_j(w)|\le |j|\|a\|_0^2$. Thus
$$
 \|z(t_*)\|_0^2\le 2\epsilon t_* W_1(a)\|a\|_0^2 .
$$
By §1.27.4, at that date
$$
 \big|\epsilon^{-2}B_k(u)-B_k(h)\big|
 \le 2|k|\|a\|_0\|z\|_0\longrightarrow 0 .
$$
This proves the claim.

On positive dates $B_k(u)=u'_k+|k|^2u_k$ is real analytic
by §1.20.15. Hence it is nonzero somewhere in **every**
open interval of positive dates, however close to zero.
There is no first nonzero Taylor coefficient at release.

#### 1.28.5. Give the release a smooth past

Could this difference occur at an interior date of a smooth
forced motion? We can arrange for all the nonlinear rows to
vanish throughout the past and for the prescribed force to
vanish to every order at the joining date.

Use the shrinking cutoffs in a proof of Borel's lemma (§4.4).
Take a smooth cutoff $\chi$ supported inside $(-1,1)$ and
equal to one near zero. On $[-1,0]$ put
$$
 v(t)=\epsilon a+
 \epsilon\sum_{j\ge1}\chi(t/\delta_j)\frac{t^j}{j!}\Delta^j a .
$$
Choose decreasing $0<\delta_j\le2^{-j}$ so the $j$th summand
and its time derivatives through order $j-1$ have $H^j$ norm
at most $2^{-j}$. This is possible since a derivative of
order $r<j$ costs a constant times $\delta_j^{j-r}$.

In any fixed space and time orders the tails now converge
uniformly. At zero $v^{(j)}(0)=\epsilon\Delta^j a$ for all
$j$. At each negative date only finitely many terms occur.
They still give a circular field, so $B(v,v)=0$ there.

Prescribe $g=v'-\Delta v$ on this past. Every derivative of
$g$ at zero vanishes. Extend $g$ by zero and join $v$ to
the actual coast of §1.28.4. All velocity derivatives match
by (24). Shifting the parameter by one gives a smooth forced
arc with the joining date in its interior.

Thus the entire prior record of the nonlinear rows is zero.
Even their derivatives of all orders at the join agree with
that record. Yet two coefficients of the state there already
give the nonzero rate in §1.28.2, scaled by $\epsilon^2$.
The continued motion is unique for the prescribed input.


#### 1.28.6. A finite test from one surviving rate

What extra information about a state would rule out the
example? Suppose a state $v$ has, for some $s>0$,
$$
        \sum_p e^{s|p|}|v_p|\le A .
$$
Assume one pair is active. Take a shortest one. By §1.26.2
we have its output $k$, its positive integer rate $r$ and
the exact length $g=|G_{k,r}(v)|=|T_{pq}|>0$. Set
$c_n=G_{k,n}(v)$ and $M=|k|A^2$. Since
$\sqrt{|p|^2+|q|^2}\le |p|+|q|$, we have
$$
      \sum_{n\ge0} e^{s\sqrt n}|c_n|\le M .
$$
Indeed each ordered contribution costs at most
$|k||v_p||v_q|$ before weighting.

Use the square roots of the rates in the auxiliary function
$$
              F(z)=\sum_{n\ge0} c_n\cos(\sqrt n\,z).
$$
The variable $z$ is free. This series is holomorphic and
bounded by $M$ on $|\Im z|<s$. Its odd derivatives at zero
vanish, and $F^{(2j)}(0)=(-1)^j\sum_n n^j c_n$.

If the first $m$ moments vanish, the zero has order at
least $2m$. Map the strip onto the unit disc by
$w=\tanh(\pi z/(4s))$. Divide every scalar projection of
norm one by $w^{2m}$ in that disc. The maximum principle
on circles of radii tending to one gives, for $R>0$,
$$
 \sup_{|x|\le R,\ x\in\mathbb R}|F(x)|
 \le M\tanh\!\left(\frac{\pi R}{4s}\right)^{2m}.                \tag{25}
$$
How small could the left side be with $c_r$ fixed?

#### 1.28.7. Recover one coefficient to half its length

Put $\gamma=\sqrt{r+1}-\sqrt r$. Among the frequencies
$\pm\sqrt n$ every one different from $\sqrt r$ misses
it by at least $\gamma$. Indeed the gaps between successive
nonnegative square roots decrease.

Average over $N$ variables in $[-D,D]$, using normalized
length in each. Write $x$ for their sum. Twice the average
of $F(x)\cos(\sqrt r\,x)$ is
$$
 \begin{aligned}
 S&=\sum_n w_n c_n,\\
 w_n&=\operatorname{sinc}\big(D(\sqrt n-\sqrt r)\big)^N
       +\operatorname{sinc}\big(D(\sqrt n+\sqrt r)\big)^N .
 \end{aligned}
$$
Here $\operatorname{sinc}(y)=\sin(y)/y$ with value one at
zero. This follows by expanding the product of cosines
and averaging $e^{i\xi x}$ in each variable. Absolute
convergence justifies the exchange.

At $n=r$ the first term of $w_n$ is one. Every other term
has absolute value at most $(D\gamma)^{-N}$. Thus
$$
                |S-c_r|\le 2M(D\gamma)^{-N}.
$$
Choose
$$
 C=4M/g,\quad N=\lceil\log C\rceil,\quad D=e/\gamma,\quad R=ND .
$$
The error is at most $g/2$. Since $|x|\le R$, we get
$$
        g/4\le\sup_{|x|\le R,\ x\in\mathbb R}|F(x)|.
$$
These integrations estimate a coefficient already fixed by
two rows. No part of the motion has to perform them.

#### 1.28.8. How long can the list of zeros be?

Combining (25) with §1.28.7 gives a finite upper bound
on the number $m$ of consecutive zero moments starting
with order zero at the chosen output,
$$
 m\le \frac{\log C}{-2\log\tanh(\pi R/(4s))}
    \le \frac{\log C}{4}\exp\!\left(\frac{\pi R}{2s}\right).  \tag{26}
$$
Use $\log((1+y)/(1-y))\ge2y$ at $y=e^{-\pi R/(2s)}$.
Since $R=e\lceil\log C\rceil/\gamma$, the bound grows at
most polynomially in $C$ for fixed $s\gamma$.

By (24) this also bounds the first order at which **some**
nonlinear output on the actual coast is nonzero. Another
output may change the inputs before we get to that order
at $k$. The estimate makes no prediction of which output
comes first.

For example, occupy only $\pm p,\pm q$ from §1.28.2 with
the velocities given there and their conjugates. No pair
sums to $2p+q$. Every heat moment there is zero. Yet the
first derivative of the actual nonlinear row there is
nonzero. In differentiating, the only contributing split
is $p+(p+q)$. The split $q+2p$ gives zero since the
diagonal gives zero, and neither negative key has a partner
produced by two occupied keys. The new input at $p+q$ is
the vector computed in §1.28.2. Paired with $p$ it has
unequal key lengths and nonzero transporting factors, so
§1.26.3 gives the assertion.

Conversely the circular example cannot satisfy the
exponential bound of §1.28.6 for any $s>0$. It has
$g>0$ and meets every one of the moment cancellations.


#### 1.28.9. Where the coast supplies the bound

At any positive attained date $t$ of a coast we get the
weight in §1.28.6 from the earlier motion. Use the envelope
$A_k$ of §1.20.11 through $t$, with $m_0=\sum_k A_k$. Restart
at $t-T$, where $0<T\le t$ is so small that
$$
       \eta=\sqrt{2eT},\qquad \eta e^{1/4}m_0\le1/8 .
$$
On the real interval of elapsed times $0\le x\le T$ apply
the iteration of §1.20.12 with weight $e^{\sqrt x|k|}$
on row $k$. The initial term costs at most $e^{1/4}A_k$
since $z-z^2\le1/4$ for $z=\sqrt x|k|$.

At the integration point $0\le y\le x$ split the weight
$e^{\sqrt y|k|}$ between the two inputs by the triangle
inequality. For $h=x-y$ the remaining multiplier satisfies
$$
 e^{(\sqrt x-\sqrt y)|k|-h|k|^2}
 \le \sqrt e\,e^{-h|k|^2/2}.
$$
Indeed $\sqrt x-\sqrt y\le\sqrt h$. After integration the
factor including the derivative is at most
$\sqrt e\min(x|k|,2/|k|)\le\eta$ for $k\ne0$.

Apply §1.20.13 with initial envelope $e^{1/4}A_k$.
One summable list $M_k$ bounds the weighted iterates for
every $x$, with $\sum_k M_k\le 2e^{1/4}m_0$. It also bounds
the unweighted iterates and the given motion since $M_k\ge A_k$.
Compare them **without** weights as in §1.20.15.
Take the supremum over $x,k$ of the norm of the difference
between an iterate and the motion. Each step multiplies
this error by at most $2\eta\sum_k M_k\le1/2$.
At each fixed $x,k$ pass the weighted bound to the limit.

**Which sum did we need?** Put $b_k(x)=e^{\sqrt x|k|}|u_k(t-T+x)|$.
We have proved
$$
 \sup_{0\le x\le T}\sum_k b_k(x)
 \le\sum_k\sup_{0\le x\le T} b_k(x)\le 2e^{1/4}m_0.
$$
For §1.28.6 we need only the sum at $x=T$, with $s=\sqrt T$.
A finite bound on the left suffices. We could take one from
Biswas, Jolly, Martinez and Titi (§4.4). The middle sum lets
**each row** choose a different date.

Does this freedom cost anything? On $[0,1]$ try the continuous rows
$$
 c_j(x)=\frac{\min(2^{j+1}x,1)-\min(2^j x,1)}{j+1},
 \qquad j=0,1,\ldots
$$
From $j=N$ on, the sum is at most $1/(N+1)$ by telescoping
the nonnegative numerators. Even the tails are uniformly small.
Yet $c_j(2^{-j-1})=1/(2j+2)$. The separate maxima have
infinite sum. This is a test of the inequality alone.

Return to the coast. Its endpoint bound excludes the circular
state of §1.28.1 by §1.28.8. No positive length of unforced
history can end there. Section 1.28.5 supplied a smooth forced history.

#### 1.28.10. What survives truncation?

Take a real or imaginary component $b$ of a nonlinear row on a coast,
with $b(0)=0$ and nonzero values arbitrarily near zero. Look
at actual functions on small right intervals, identifying
two that agree on some such interval. The space
$$
               V_d=\operatorname{span}\{1,b,\ldots,b^d\}
$$
has dimension $d+1$ since the values of $b$ contain a
nontrivial interval. For $j\ge1$ let $K_j$ consist of the
functions in $V_d$ whose derivatives of orders less than
$j$ vanish at zero. Count the mean order up to a cutoff $n$
by
$$
                \frac1{d+1}\sum_{j=1}^n\dim K_j .
$$

If $b$ first survives at order $m<\infty$, its powers
have distinct orders $0,m,\ldots,dm$. Thus the mean is
$$
        \frac1{d+1}\sum_{i=0}^d\min(n,im)\le md/2.
$$
At a state as in §1.28.6 with all nonlinear outputs zero,
choose a real or imaginary component of the first surviving
derivative. Equation (26) bounds the mean by a multiple of
$d$ independent of the cutoff.

For §1.28.4 take a real or imaginary component nonzero at
$t_*$. All positive powers vanish to every order. The mean
is $nd/(d+1)$. Replacing the functions by their Taylor
series before counting would have reduced the space to
constants and lost the difference.

**Can the cancellation itself occur inside a coast?**
Take an open interval of unforced motion with an active
pair somewhere. There must be an active pair at every
date in the interval. Otherwise from a date with every
pair quiet, heat alone would solve the equations for the
rest of the interval. Each $T_{pq}$ would simply acquire
a common factor $e^{-\rho t}$ for its two orders, with
$t$ measured from that date. Uniqueness and analyticity
of each pair by §1.20.15 would give quietness throughout.

On any compact subinterval (26) now gives a uniform bound.
Use one short restart length in §1.28.9. At each date
choose a surviving rate. Its length stays above half its
value nearby by continuity. A finite cover suffices, since
(25)–(26) work with any such rate.

We have bounded how many orders can vanish together.
Can even order zero vanish at all outputs at one of these
dates? The smooth forced past of §1.28.5 leaves this open.
Here is a smaller question. Suppose only finitely many
rows are occupied at that date and a pair is active.
If all nonlinear outputs vanish, can their first
derivatives vanish at every **empty** key?

To rule that out, look for an empty $k$ at which
just two **ordered** terms survive, $X$ and $-X$, at
different product rates $\rho$ and $\sigma$. Since all
nonlinear outputs vanish, (24) with $m=1$ gives
$$
        u_k=u'_k=0,\qquad u''_k=B'_k=(\sigma-\rho)X\ne0 .
$$
Every other term contributes zero to this derivative,
even if it becomes active immediately afterwards. The two
orders of one pair would have the same rate. Where can we
find two different ones? The following family supplies
such a key. Can a coast lead to the field at which we
found it?

#### 1.28.11. Can this be the middle of a coast?

At launch the two terms of §1.28.10 can occur. A row
starting quadratically could have approached zero
quadratically as well. Follow **all** the rows on an edge
and the answer changes.

Take a plane through zero with unit normal $n$ and put
$Jx=n\times x$. Let $\psi$ be a real trigonometric polynomial
whose keys span this plane and have one length $\lambda>0$.
For a real polynomial $F$ of degree $d\ge2$ set
$$
 u(0)=J\nabla\psi+W(0)n,\qquad
 W(0)=F(\psi)-\langle F(\psi)\rangle .
$$
Brackets denote the mean. Try $\psi=\cos x+\cos y$,
$n=(0,0,1)$ and $F(z)=z^2$.

Every nonlinear output vanishes. Indeed $W(0)n$
transports nothing and $J\nabla\psi$ transports $W(0)$
at rate zero. The field $v=J\nabla\psi$ has curl
$-\lambda^2\psi n$. Hence $(v\cdot\nabla)v$ is the gradient
of $(|v|^2+\lambda^2\psi^2)/2$ and projection kills it.

**Claim.** No unforced motion of positive duration
can end at this field. Suppose we have such a past.
Continue from zero by local existence.

**What does the past have to share?** Two coasts meeting
at an interior date agree on their common interval. They
agree just afterwards by uniqueness, hence throughout by
§1.20.15 at each row and continuity at launch. For any
real $h$ translate our coast by $hn$. Translation commutes
with the equation and fixes the field at zero. Thus it
fixes the whole coast. Only keys perpendicular to $n$
can occur at any date.

Its component in the plane solves the unforced equation
alone. Indeed $Wn$ transports nothing, and at planar keys
projection leaves the normal component alone. The planar
component agrees at zero with the coast
$\theta(t)J\nabla\psi$, $\theta(t)=e^{-\lambda^2t}$.
The planar nonlinearity still vanishes by scaling.
Thus the two agree on both sides. The normal component obeys
$$
 W'=\Delta W+\theta(t)MW,\qquad M=-J\nabla\psi\cdot\nabla .
$$
We know $MW(0)=0$. The polynomial relation was
given only at zero. Differentiating that relation in
time would assume the very agreement we are testing.

#### 1.28.12. Which rows can appear first?

Draw the polygon of the frequencies of $\psi$. Take any
edge $p,q$ and a linear functional $\ell$ equal to one
there and at most one on the polygon. This normalization
works since antipodal symmetry puts zero in the interior.
Only $p,q$ on the frequency circle attain one. Put
$$
 P=\psi_p e^{ip\cdot\xi},\qquad Q=\psi_q e^{iq\cdot\xi},
 \qquad S=P+Q,\qquad c=Jp\cdot q\ne0 .
$$
The endpoints are independent. Thus different monomials
in $P,Q$ have different keys. The level of $P^a Q^b$,
meaning $\ell(ap+bq)$, is $a+b$.

On polynomials in $P,Q$ the part of $M$ raising the level
by one is
$$
             A=cPQ(\partial_Q-\partial_P).
$$
Indeed the shift by $p$ multiplies the monomial by $bcP$,
and the shift by $q$ multiplies it by $-acQ$. In particular
$AS=0$. On homogeneous polynomials of degree $N$,
$$
 \Delta=-\lambda^2 N^2+|p-q|^2 PQ\,\partial_P\partial_Q ,
$$
by expanding $|ap+bq|^2$.

Write $F_d$ for the leading coefficient of $F$. The highest
level of $W(0)$ is $d$ with part $F_d S^d$. The first
derivative is $\Delta W(0)$ since $MW(0)=0$. Thus the
first derivative still reaches only $d$.

For $j\ge1$ every derivative through order $j$ vanishes
at level $d+j$. At order $j+1$ the part at that level is
$$
          K S^{d-2} A^j(PQ),\qquad K=d(d-1)|p-q|^2 F_d\ne0 .
$$
Indeed each further differentiation can raise the level
by at most one. Only $M W^{(j)}(0)$ can reach $d+j$,
since a derivative on $\theta$ leaves fewer on $W$
and $MW(0)=0$. So apply $A$ to the level $d$ part of
$\Delta W(0)$ successively. The first application kills the
multiple of $S^d$ and the rest follows from $AS=0$. This induction
uses only finite sums at each order, since $\psi$ has
finite support and the initial list is finite.

#### 1.28.13. Why follow the whole edge?

Try just the keys $(d+j-1)p+q$. In $A^j(PQ)$ the term
with one $Q$ has coefficient $c^j$. At each step only
$cPQ\partial_Q$ can keep exactly one $Q$. At $j=1$ this
recovers the empty row of §1.28.10. Only $p,q$ can
transport to level $d+1$ at launch. At $dp+q$ the
shift by $p$ acts on $dF_d P^{d-1}Q$ and that by $q$
on $F_d P^d$. The two terms are $cdF_d P^dQ$ and its
negative. For the cosine example $p=(1,0,0)$ and
$q=(0,1,0)$ give $W''_{2p+q}(0)=1/2$.

But in a Taylor coefficient we divide by $(j+1)!$.
Does that factorial occur anywhere upstairs?

Keep every term. In the formal polynomials put $P=1$,
$Q=X$, and write $H_j(X)$ for $A^j(PQ)$ so evaluated.
The homogeneous degree before evaluation is $j+2$.
Thus $P\partial_P+Q\partial_Q$ multiplies it by $j+2$ and
$$
 H_0=X,\qquad H_{j+1}
 =cX\big((1+X)H_j'-(j+2)H_j\big).
$$
Try $X=-1$. The derivative drops out. We get
$$
                  H_j(-1)=-c^j(j+1)! .
$$
These substitutions read coefficients. They need not
come from a point $\xi$ on the torus.

**What about the factor that vanishes there?** Put
$m=d-2$, $N=d+j$ and
$$
        L(X)=(1+X)^m H_j(X)=\sum_{i=0}^N L_i X^i .
$$
Read the coefficient of $z^m$ in $L(z-1)$. It is
$H_j(-1)$, so
$$
 |c|^j(j+1)!
 \le\sum_{i=m}^N\binom{i}{m}|L_i|
 \le 2^N\sum_{i=0}^N |L_i| .
$$

Restore the Fourier coefficients. At $k_i=(N-i)p+iq$
we have $W^{(j+1)}_{k_i}(0)=K L_i\psi_p^{N-i}\psi_q^i$.
With $\mu=\min(|\psi_p|,|\psi_q|)>0$ this gives
$$
 \sum_{i=0}^{N}\frac{|W^{(j+1)}_{k_i}(0)|}{(j+1)!}
       \ \ge\ |K|\, |c|^j(\mu/2)^{d+j}.
$$
The $j$th root of this lower bound stays away from zero.
We have used the edge of the polygon only at the one
date under consideration.

#### 1.28.14. What a past would cost

Here is where we use both sides of zero. By §§1.20.13–15
the rows $W_k$ are holomorphic on a common time disc
about zero and uniformly bounded by some $U$ on a
smaller closed disc $|z|\le R$. We also have
$$
 W_k'(z)+|k|^2W_k(z)=
   \theta(z)\sum_{p'}(k\cdot Jp')\psi_{p'} W_{k-p'}(z).
$$
Indeed the sum has only the finitely many shifts of
$\psi$. The real equation extends by the identity theorem.
Each shift costs at most one level.

Take $j=2h$ for a positive integer $h$. Use $h+1$ discs,
$$
 R_i=R/2+iR/(2h),\qquad
 U_i=\sup\{|W_k(z)|: |z|\le R_i,\ \ell(k)\ge d+2h-i\},
 \quad 0\le i\le h.
$$
We have $U_h\le U$. At every row and date in the test for
$U_i$, $i<h$, Cauchy's estimate on a circle of radius
$R/(2h)$ bounds the derivative by $2h U_{i+1}/R$.
All the shifted rows also have length at most $U_{i+1}$.
Consequently
$$
 |k|^2|W_k(z)|\le(2h/R+C|k|)U_{i+1},
 \qquad C=e^{\lambda^2 R}\sum_{p'}|p'||\psi_{p'}|.
$$
Write $H=\|\ell\|$. Since $|k|\ge h/H$, we obtain
$$
 U_i\le \frac{L}{h}U_{i+1},\qquad
 L=2H^2/R+CH,\qquad U_0\le U(L/h)^h .
$$

At the centre apply Cauchy's estimate again, now at
order $2h+1$ on the disc of radius $R/2$. The sum in
§1.28.13 is at most
$$
         (d+2h+1)(2/R)^{2h+1} U(L/h)^h .
$$
Its $2h$th root tends to zero. This contradicts the lower
bound. The launch of §1.28.11 has no unforced past of
positive length.

If instead $F$ has degree at most one, every occupied
key has the same heat rate. The entire field can be
multiplied by $e^{-\lambda^2t}$ even for negative $t$.
With an extra classification, §4.3 gives a consequence
for **all** finite supports.

Can every nonlinear output vanish at an interior date
with an active pair and **infinite** support? We would
then have no highest level from which to begin.

**Try $F(z)=e^z$.** The same normal equation would
hold. Its upper bound used only the finite shifts of
$\psi$. In fact take any unit vector $v$ and repeat the
disc estimate with $\ell(k)=v\cdot k/\lambda$, using
$2h-i$ in place of $d+2h-i$. The shifts still cost at
most one and $H=1/\lambda$. Take $v=k/|k|$ and
$h=\lfloor|k|/(2\lambda)\rfloor$ for large keys. The
bound $U(L/h)^h$ forces $\sum_k e^{s|k|}|W_k(0)|<\infty$
for every $s>0$.

The example passes. The weighted absolute sum is
submultiplicative by the triangle inequality on keys.
Apply the exponential series to the finite sum for $\psi$.
With $\psi=\cos x+\cos y$ every multiple of $p=(1,0,0)$
except zero occurs since the series adds nonnegative
coefficients. The key $q=(0,1,0)$ transports the normal
row at $2p$, which cannot transport back. This pair
is active. Can this particular launch have a past?

### 1.29. Can a product return without its inputs?

#### 1.29.1. Hold the output fixed

Follow a Fourier factor $e^{ip\cdot X}$ round the first
period of the torus. It acquires the multiplier $e^{2\pi i p_1}$.
If $p+q=k$ is an integer key, the two multipliers multiply
to one. Each can differ from one. Such a pair is absent
from the ordinary Fourier series on this torus. Can we say
which cancellations its absence costs us?

Take the circular field of §1.28.1. Suppress the unused
third coordinate. Write $X_a$ for the Fourier coefficient
of the stream function at squared length $a$. Its integral
over the disc defines the same radial function of frequency
even between lattice points. At $k=p+q\ne0$ put
$$
 a=|p|^2,\quad b=|q|^2,\qquad
 C(p,q)=\frac{\det(p,q)(b-a)}{|k|^2}.
$$
The two transport orders together give
$$
                  T_{pq}=iJk\,C(p,q)X_a X_b .                  \tag{27}
$$
Indeed the first gives $i\det(p,q)Jq\,X_a X_b$ before
projection. Exchange $p,q$ for the other. The component
of $J(q-p)$ along $Jk$ gives the factor $(b-a)/|k|^2$.

Reflect in the line through $k$. The two lengths stay fixed
and the determinant changes sign. So if the reflected
inputs are allowed, the same radial data give exactly
the negative of (27). Both terms have the same rate $a+b$.

Is there any other way to supply that negative while
keeping **both** lengths?

#### 1.29.2. The only other split

Knowing $k,a,b$ gives
$$
  2k\cdot p=|k|^2+a-b,\qquad
  \det(k,p)^2=|k|^2a-(k\cdot p)^2 .
$$
Thus there are at most two choices. The other is
$$
             p'=\frac{2k\cdot p}{|k|^2}k-p,\qquad q'=k-p'.
$$
If the determinant vanishes or the lengths agree, (27)
already vanishes. Otherwise the reflection gives a distinct
unordered pair. We call the reflection missing when $p'$
is not integral. Then $q'$ is not integral either.

For §1.28.2 we get
$$
 \begin{array}{c|c|c|c}
 p&q&(a,b)&C(p,q)\\ \hline
 (1,0)&(1,1)&(1,2)&1/5\\
 (3/5,4/5)&(7/5,1/5)&(1,2)&-1/5 .
 \end{array}
$$
A first-coordinate turn gives the two lower inputs
multipliers $e^{2\pi i\,3/5}$ and $e^{2\pi i\,7/5}$. The
product returns. Neither input does. On the square torus
only the first row contributes.

The same obstruction occurs at every output away from
the axes and diagonals. By signed permutations take
$k=(A,B)$ with $A>B>0$. Choose $p=(1,0)$ and $q=k-p$.
The two lengths differ and $\det(p,q)=B$. The first
coordinate of $p'$ is $(A^2-B^2)/(A^2+B^2)$, strictly
between zero and one. On an axis or diagonal, reflection
itself is a signed permutation and all splits are paired
or contribute zero.

#### 1.29.3. How many sheets?

Let $d=|k|^2$ and $w=2(k\cdot p)k$. Both reflected
inputs return on the period $2\pi v$, $v\in\mathbb Z^2$,
exactly when
$$
                         d\mid w\cdot v .
$$
Indeed $p'=w/d-p$ and $q'=k-p'$. In particular the
periods through $k$ and $Jk$ work. Set
$$
        g=\gcd(d,w_1,w_2),\qquad e=d/g .
$$
The smallest positive integer making $ep'$ integral is
$e$, the same as for $q'$. To see this ask when both
coordinates of $nw$ are divisible by $d$. Bézout's
identity makes this equivalent to $d\mid ng$.

Joining only the periods that work gives a torus covering
the original one $e$ times. Indeed $v\mapsto w\cdot v$
modulo $d$ takes exactly the multiples of $g$, again by
Bézout. Its kernel is the allowed period lattice. Keeping
any further period would lose both reflected inputs.

How large can $e$ be at one $k$ off the axes and diagonals?
Write the reflection of §1.29.2 in lowest terms as
$$
 R=\frac1c\begin{pmatrix}r&s\\s&-r\end{pmatrix},\qquad
 \left(\frac rc,\frac sc\right)=
 \frac1d(k_1^2-k_2^2,2k_1k_2),\qquad c>0 .
$$
Then $r^2+s^2=c^2$, $rs\ne0$ and $\gcd(r,s,c)=1$.
Every $e$ divides $c$, and $p=(1,0)$ attains $c$ since
$Rp=(r,s)/c$.
Conversely any primitive triple with positive legs gives this
reflection at $k=(c+r,s)$, as $Rk=k$. Thus the possible
maxima are the [primitive hypotenuses, A008846](https://oeis.org/A008846),
starting $5,13,17,25,29,37$.

For the pair of §1.29.2, $d=5$, $w=(8,4)$ and $e=5$.
The period condition is $2v_1+v_2\equiv0\bmod 5$. Its
solutions are precisely
$$
     v=(2m-n,m+2n)=m k+nJk,\qquad m,n\in\mathbb Z .
$$
On this cover reflection through $k$ preserves the
entire lattice. We will put the circular profile there in
two different ways. First we need to find out what the
unpaired inputs must do on the original torus.

#### 1.29.4. Holding just the rate

At $k=(4,2)$ and rate $12$ the squared separation is
$2\cdot12-20=4$. There are two unordered pairs,
$$
 \begin{array}{c|c|c|r}
 p&q&(a,b)&\det(p,q)(b-a)\\ \hline
 (3,1)&(1,1)&(10,2)&-16\\
 (2,2)&(2,0)&(8,4)&16 .
 \end{array}
$$
Both reflections are missing. Equal nonzero stream
coefficients on these four circles would still give a
zero sum. This choice can be made on a finite Fourier
series. A count of missing reflections alone cannot give
the value of a rate.

Go back to **any** nonnegative circular profile $\psi$ of
§1.28.1. For $0<s\le1$ use the dilated stream function
$s^{-2}\psi(X/s)$ in its disc and extend periodically.
With the Fourier normalization of the square torus put
$$
 F(z)=(2\pi)^{-2}\int_{\mathbb R^2}
                 \psi(X)e^{-izX_1}\,dX ,
$$
using just the original disc in the integral. Rotation in
the integral gives $X_a=F(s\sqrt a)$.

**Claim.** Outside a countable set of dilations, at every
nonzero planar output and every rate simultaneously,
$$
 G_{k,\rho}\ne0
 \quad\Longleftrightarrow\quad
 \text{some split at }(k,\rho)\text{ has a missing reflection}.
                                                               \tag{28}
$$
One implication follows from (27). For the other we have
to separate the products with the same $a+b$.

#### 1.29.5. Separate the products by their growth

The function $F$ is entire by compact support. Let $R>0$
be the outer radius of the support. For $y>0$ we have
$$
       c_\delta e^{(R-\delta)y}\le F(iy)\le F(0)e^{Ry}
              \quad(0<\delta<R).
$$
Indeed the cap $X_1>R-\delta$ has positive mass $c_\delta$
in the normalized integral by radial symmetry and
nonnegativity. Hence $\log F(iy)/y\to R$.

At fixed $k,\rho$ keep the unordered splits with missing
reflections. Each unordered pair of squared lengths occurs
only once on this list by §1.29.2, and its coefficient
$C(p,q)$ is nonzero. The contribution in units of $iJk$
has the entire continuation
$$
           C(p,q) F(s\sqrt a) F(s\sqrt b) .
$$
On $s=iy$ its absolute value has logarithm divided by $y$
tending to $R(\sqrt a+\sqrt b)$. These limits are all
different. Knowing $\sqrt a+\sqrt b$ and $a+b$ determines
$ab$ and hence the unordered pair.

If the list is nonempty, divide its sum by the term with
the greatest limit. The ratio tends to one. This finite
sum cannot vanish identically. Its real zeros are isolated.
There are only countably many keys and rates, proving (28).
We can also avoid all zeros of the individual samples.

The complex arguments served to distinguish entire
functions. A single real dilation works for all the
cancellations on the square torus.

#### 1.29.6. What the missing reflections require

Fix an output off the axes and diagonals and write
$G_{k,n}=iJk\,c_n$, with $c_n$ real. Choose a dilation
as in §1.29.5. By (28) and §1.29.2 some $c_r$ is nonzero.
Yet (22) says
$$
                   \sum_{n\ge0}P(n)c_n=0
$$
for every polynomial $P$. All the cancellations supplied
by integral reflections have already taken place within
each $c_n$.

For any integer $N\ge r$ take
$$
               P(x)=\prod_{\substack{0\le j\le N\\j\ne r}}
                         (x-j)^2 .
$$
Multiply the sum by $c_r$. Its term at $r$ is positive.
The remaining terms through $N$ vanish. At some $n>N$
we must therefore have $c_r c_n<0$. Repeat from that $n$.

Thus **both signs occur arbitrarily far out in the rates**,
at every one of these outputs in the same state. Every
nonzero sum here is supplied entirely by splits with missing
reflections. No finite supply of other rates could even
account for one sign.

For any profile of §1.28.1, without choosing a dilation,
this argument still works at $(2,1)$ by the positive
coefficient at rate three. More generally the sign argument
uses only one surviving coefficient and the moment
identities. The identification of its suppliers used the
radial profile.

#### 1.29.7. One motion for all those outputs

Keep the single dilation from §1.29.5 and call its velocity
$v$. We can choose arbitrarily small $\epsilon>0$ so that
on the actual coast from $\epsilon v$, **every** nonlinear
planar row off the axes and diagonals is nonzero at once
outside a countable set of positive dates. At release
every row still vanishes to every order by (22) and (24).

First choose one $t_*\in(0,1)$. For each of these $k$,
(23) is a nontrivial analytic function of positive time by
§§1.29.2 and 1.29.5. Avoid the union of their countable
zero sets when choosing $t_*$.

Next use a common disc of complex amplitudes. On $[0,1]$
let $D(w,z)$ denote the integral of $B(w,z)$ against the
output heat kernel from zero. In the supremum of $W_0$
we have, more generally on $[0,T]$,
$$
      \|D(w,z)\|\le2\sqrt T\,\|w\|\|z\| .
$$
Indeed use transversality, convolution and
$\sup_k |k|e^{-h|k|^2}\le h^{-1/2}$. The integral preserves
continuity by this integrable bound. Use transverse arrays,
allowing the two opposite rows to vary independently.

For small $r>0$ the map $w\mapsto\epsilon e^{t\Delta}v+D(w,w)$
contracts the ball of radius $2rW_0(v)$ into itself for
$|\epsilon|\le r$. Iterates from zero are polynomials in
$\epsilon$ and converge uniformly. For small real amplitudes
the global coast of §1.1.7 agrees by the mild equation and
the same strict bound up to any first exit.

At $t_*$ each fixed $B_k$ is therefore analytic in
$\epsilon$. Its quadratic coefficient is exactly (23) for
$v$. Exclude the countably many zeros across the chosen
rows and then apply §1.20.15 in time to each actual row.
The same choice can include the sum over the splits with
missing reflections alone. Its quadratic coefficient agrees
by (27), and the majorant in §1.20.14 still proves analyticity
in positive time for this restricted sum. We have used the
radial symmetry at release. We made no assumption that the
motion retains it.

#### 1.29.8. Every represented rate loses a reflection

Take any output off the axes and diagonals. At one rate
$\rho$ let $D=2\rho-|k|^2>0$ and consider **all** ordered
splits. They correspond exactly to
$$
 \mathcal A=\{d\in\mathbb Z^2: |d|^2=D,\ d\equiv k\bmod 2\},
 \qquad p=(k+d)/2,\quad q=(k-d)/2 .
$$
Include zero inputs in this count. Let $R$ be reflection
through $k$ and $S$ reflection in the horizontal axis.
Then $S$ permutes $\mathcal A$. A split has its reflected
inputs precisely when $Rd\in\mathcal A$.

Consider $M=RS$, a rotation. Its trace in lowest terms is
$2(k_1^2-k_2^2)/|k|^2=A/B$. In the notation of §1.29.3
this is $2r/c$. The primitive triple has $c$ odd by reduction
modulo four, and any prime dividing $r,c$ would divide $s$.
Thus $B=c>1$, the largest sheet count at this output.

For $j\ge1$, the trace $t_j$ of $M^j$ has reduced
denominator $B^j$. Use $t_0=2$, $t_1=A/B$ and
$t_{j+2}=t_1t_{j+1}-t_j$. The numerators $B^jt_j$
are congruent to $A^j$ modulo $B$ for $j\ge1$.
If $d$ and $M^j d$ are in $\mathcal A$, then
$$
                   D t_j=2d\cdot M^j d\in\mathbb Z .
$$
Thus $B^j\mid D$. Put $v=\max\{j:B^j\mid D\}$. Successive
steps by $M$ within the set form disjoint chains of at most
$v+1$ points. At each last point $d$, $Sd$ lacks its
reflection. Hence at least $1/(v+1)$ of the splits lack it.

On the [square lattice, A004018](https://oeis.org/A004018),
let $r_2(D)$ count all points of squared length $D$.
As in §1.26.2, we still have to impose parity.
For $k=(2,1)$, $D=25$, we have $B=5$ and $v=2$.
Of the $r_2(25)=12$ points exactly half have the required
even first coordinate, by exchanging coordinates. This leaves
$(\pm4,\pm3)$ and $(0,\pm5)$.
Exactly $(4,3)$ and $(-4,-3)$ lose their reflections.
Here the bound is attained.

By (28) a single dilation gives a nonzero group at
**every** such nonempty $\mathcal A$ simultaneously.

#### 1.29.9. Can a circular profile evade one test?

Yes. Even smooth nonnegative circular profiles can give
the extra cancellation in §1.29.4. Normalize $F(0)=1$ and
write $m_j$ for the mean of $|X|^j$ under this mass. At
small real dilations $s$ the normalized sample is
$$
 F_a=F(s\sqrt a)=
 1-\frac{m_2 a}{4}s^2+\frac{m_4 a^2}{64}s^4+O_a(s^6).
$$
Expand the cosine inside the integral. The angular means
of $\cos^2$ and $\cos^4$ are $1/2$ and $3/8$. Subtracting
the two products at $(4,2)$ and rate twelve gives
$$
       F_{10}F_2-F_8F_4
       =\tfrac38(m_4-2m_2^2)s^4+O(s^6).
$$
For a thin smooth ring near a fixed radius inside the
unit disc the coefficient is negative. Indeed in the
limit $m_4=m_2^2>0$. Give that ring one quarter of the
mass and place the other three quarters in a small smooth
disc about zero. In the thin ring and small disc limit,
at ring radius $r$ we get
$$
             m_4-2m_2^2=r^4/4-2(r^2/4)^2>0 .
$$

Choose smooth profiles on these two sides and one small
positive $s$ preserving both signs and keeping all four
samples positive. Interpolate the profiles linearly at
this fixed dilation. The four samples stay positive. At
some intermediate profile the difference vanishes.

This distinguishes the two assertions. The lattice
requires a missing reflection. It still allows the two
different length splits to cancel exactly.


#### 1.29.10. Can the signs keep using the same inputs?

Still at one output $k$ off the axes and diagonals, put
$d=|k|^2$. Give an unordered split the integer
$$
 D_\perp=\det(k,p)^2=da-\tfrac14(d+a-b)^2 .
$$
This expression is symmetric in $a,b$. It is unchanged
by exchanging the inputs or by moving $p$ by a multiple
of $k$ and $q$ by the opposite multiple.

We can insist that the two signs in §1.29.6 come from
individual pairs avoiding **any finite list** $S$ of values
of $D_\perp$, at rates above any specified cutoff. Use the
nonnegative weight
$$
              Q(a,b)=\prod_{j\in S}(D_\perp-j)^2 .
$$
The ordered cancellations $B(\Delta^i v,\Delta^j v)=0$
of §1.28.1 allow every polynomial in the two lengths
squared. In particular the sums weighted by
$Q(a,b)(a+b)^m$ vanish for every $m$. Symmetry lets us
combine the two orders and cancel integral reflections.

Some missing reflection survives this weight. In the
coordinates $k=(A,B)$ of §1.29.2 take
$p=(1+nd,0)$ for large integers $n$. Its reflection has
the same fractional parts as that of $(1,0)$, and $D_\perp$
grows without bound. The proof of §1.29.5 applies unchanged
with the nonzero weights included. Choose the dilation
there to avoid the additional countable exceptions over
all finite $S$ as well.

Now apply §1.29.6 to the weighted sums. Each strict sign
requires at least one pair of that sign with $D_\perp\notin S$.
This assertion concerns the individual contributors. It
does not assign the sign of a weighted sum to the original
sum at the same rate.

#### 1.29.11. Put one disc on five sheets

Use the period lattice $2\pi(\mathbb Z k+\mathbb Z Jk)$
of §1.29.3 for $k=(2,1)$. Leave the unused third coordinate
unchanged. On this torus put a single copy of the stream
function of §1.28.1 at the origin. Write $v$ for its
velocity. Write $P$ for the average over the five translates
by $2\pi j(1,0)$, $0\le j<5$. These give one representative
of each sheet by the period test. Then
$$
                       v,\qquad Pv
$$
are two fields on the **same** torus. The latter consists
of five disjoint copies of the original velocity at one
fifth amplitude. It is the lift of a field on the original
torus. Their averages agree since $P^2=P$.

At the original integer keys the coefficients of both
fields agree. The average keeps precisely those keys.
Indeed the possible wave vectors are
$$
             \xi_m=(m_1 k+m_2 Jk)/5,\qquad m\in\mathbb Z^2 .
$$
Averaging the fifth roots of unity removes all with
nonintegral first coordinate. Here integrality of the
first coordinate implies integrality of the second.

For $v$ both pairs of §1.29.2 now occur. They are the
only ones at this output and rate. Indeed for an input
$\xi_m$ the rate equation is
$(2m_1-5)^2+4m_2^2=5$. For $Pv$ just the integer pair
remains. Thus averaging either before or after forming
the products can give different results even with the
output and rate both fixed.

#### 1.29.12. The term the average must supply

For any subgroup $H$ of Fourier keys let $P$ keep its
rows. Put $V=PU$, $Z=U-PU$. At any $k\in H$ the
two inputs of one split either both belong to $H$ or
both lie outside. Their classes modulo $H$ are opposites.
The absence of mixed terms here simplifies the filtered
stress in §4.4. It holds at each rate separately. Thus
$$
 G_{k,\rho}(U)-G_{k,\rho}(V)=G_{k,\rho}(Z).
$$
Sum and use the row equation of the actual motion with
prescribed input $f$. We get
$$
      V'=\Delta V+B(V,V)+Pf+P B(Z,Z).             \tag{29}
$$
This is an identity on the retained rows. It places no
order on the operations of the motion.

At the single disc of §1.29.11 the last term at $k=(2,1)$
and rate three is exactly the negative of the retained
pair. The same holds at **every** rate for this output,
since reflection through $k$ preserves the cover lattice
and the radial samples. Thus it also holds after heat
diffusion for any duration.

Does it persist on a coast? There is a reason to check
even when all the derivatives at release agree. Both
$v$ and $Pv$ are made of disjoint circular fields. Every
ordered cancellation of §1.28.1 still holds for each
field separately. From $\epsilon v$ and $\epsilon Pv$
the two coasts have identical averages to every order at
release by (24). An argument from those derivatives
cannot tell us what the last term of (29) will do.

#### 1.29.13. Which rows may we keep?

Did we need a subgroup for (29)? Take **any** set
$H=-H$ containing zero. Let $P$ keep those rows.
We want the two mixed terms to drop out at each retained
output for **every** state. This holds exactly when
$$
      H\text{ is a subgroup or is contained in a line through zero.}
$$

A subgroup works by §1.29.12. On a line the two labels
of a mixed pair at a retained output must both lie on
that line. For instance $H=\{0,\pm e_x\}$ admits
$-e_x+2e_x=e_x$. The labels mix, but transversality
kills each transport.

**Try a ball instead.** Keep $|k|\le1$. Launch
$u_{e_y}=e_x$ and $u_{e_x-e_y}=e_z$ with conjugates,
all other entries zero. At $e_x$ the mixed contribution
is $-i e_z$. Neither part alone supplies it.

In general take independent $p,k\in H$. If $q=k-p$
is omitted, put $n=p\times q$ and launch just
$$
             u_p=n\times p,\qquad u_q=n
$$
and their conjugates. Both entries are transverse.
The two orders at $k$ give
$$
 -i\Pi_k\big((q\cdot u_p)u_q+(p\cdot u_q)u_p\big)
                 =-i|n|^2 n\ne0 .
$$
Thus $H$ must contain every difference of independent
members. If it extends beyond one line, take distinct
nonzero parallel members $p,k$ and choose $r\in H$ off
their line. Now $p-r,k-r$ belong to $H$ and are
independent. Their difference $k-p$ must belong too.
This proves closure under all differences.

Requiring the identity at **all** product rates gives
the same classification. The ball above passes at rate
two but fails at rate three.
Even if we ask for (29) only at the initial right
derivative of every unforced coast, the two-wave launch
detects the missing term. Return now to the five sheets.
There the mixed terms vanish. What does $P B(Z,Z)$ do?

#### 1.29.14. Keep the next product in the actual equation

Let $Q$ be the rotation with columns $k/\sqrt5,Jk/\sqrt5$.
Set $X=\sqrt5 Qy$, $t=5\tau$. For a planar velocity $U$
the field
$$
             w(\tau,y)=\sqrt5\, Q^\top U(5\tau,\sqrt5 Qy)
$$
satisfies the same unforced equation on the ordinary
square torus, by substitution. Thus §1.1.7 gives global
coasts for both sufficiently small launches. Planarity
persists by invariance under vertical translations and
reflection in the horizontal plane, with uniqueness.

The stream function is simply composed with the change
of coordinates. Physical output $k$ becomes $K=(5,0)$.
Use the velocity basis $iJm$ at $m\ne0$ and call the
stream coefficients of the rescaled single disc $X_{|m|^2}$.
Here they use physical frequency of length $|m|/\sqrt5$
and the area of the cover for normalization.

Write $w(0)=\epsilon w_0$ for this launch and
$h=e^{\tau\Delta}w_0$. The fixed-interval iteration in
§1.29.7 gives, with $z=D(h,h)$,
$$
          w=\epsilon h+\epsilon^2 z+O_T(\epsilon^3).
$$
Indeed substitute twice in the mild equation using the
bound on $D$. At $K$, $B_K(h)=0$ throughout by reflection.
Since the bilinear map at a fixed output costs at most
$|K|$ in the two $W_0$ norms, the next term is
$$
 B_K(w)=\epsilon^3[B(h,z)+B(z,h)]_K+O_T(\epsilon^4).
$$
The remainder here is for $\epsilon\to0$ at fixed $T$.
We will first find a finite date at which the cubic
coefficient is nonzero.

#### 1.29.15. Six ways to contribute below thirteen

Use an unordered inner pair $a,b$ of rescaled keys, written
in lexicographic order $a<b$. The third key is
$c=K-a-b$. Abbreviate
$$
         d=|a|^2+|b|^2+|c|^2,\qquad e=|a+b|^2+|c|^2 .
$$
Apply (27) first at $a+b$, integrate that row against
heat and use (27) again with $c$. In units of $iJK$ the
contribution to the cubic coefficient is
$$
 C(a,b)C(a+b,c)\,X_{|a|^2}X_{|b|^2}X_{|c|^2}
              \frac{e^{-d\tau}-e^{-e\tau}}{e-d}.
$$
At $d=e$ the fraction means $\tau e^{-e\tau}$. A zero
input or zero intermediate row gives zero. The outer coefficient
includes both orders of the heat input and the integrated
one. The inner diagonal contributes zero.

Since $2e\ge25$, $e\ge13$. If $d<13$ each key $a$ obeys
$(3a_1-5)^2+6a_2^2\le22$, by $2|a|^2+|K-a|^2\le24$.
Thus $1\le a_1\le3$ and $|a_2|\le1$, likewise for $b$.
Checking this box leaves six nonzero weights, all at
$d=11$. The table lists one of each reflected pair.
$$
 \begin{array}{c|c|c|c|c}
 a&b&c&e&C(a,b)C(a+b,c)/(e-d)\\ \hline
 (1,0)&(2,1)&(2,-1)&15&1/10\\
 (1,1)&(2,0)&(2,-1)&15&-1/10\\
 (2,0)&(2,1)&(1,-1)&19&3/68
 \end{array}
$$
Here reflection changes the sign of **both** determinants.
The two copies of each weight add.

#### 1.29.16. A nonzero cubic coefficient

The coefficient from §1.29.14 in units of $iJK$ is
$$
 L e^{-11\tau}+O((1+\tau)e^{-13\tau}),\qquad
 L=\frac{X_5(34X_1X_5-19X_2X_4)}{170}.                       \tag{30}
$$
Indeed double the three entries of §1.29.15 with their
respective stream factors. Their faster exponentials
cost $O(e^{-13\tau})$. For $d,e\ge13$ the integral factor
is at most $\tau e^{-13\tau}$. The two interaction factors
grow at most polynomially since nonzero integer outputs
have length at least one. Rapid decay gives an absolutely
summable majorant for the remaining coefficients.

For $j=1,2,4,5$ we have
$$
            (1-j/20)X_0\le X_j\le X_0,\qquad X_0>0.
$$
Use $\cos r\ge1-r^2/2$ in the disc. Against the radial
profile, the average square of a coordinate is at most
$1/2$. The physical squared frequency is $j/5$. Hence
$34X_1X_5\ge34(19/20)(3/4)X_0^2>19X_2X_4$ and $L>0$.

For the five copies, the quadratic coefficient is
nonzero at all sufficiently late dates. Indeed the integer
pair in §1.29.2 now has rescaled rate $15$. It is the
unique slowest contributing pair at $K$, since all inputs
come from the original integer lattice and the squared
separation there is at least one. Its stream coefficients
are $X_5,X_{10}>0$ by §1.28.2. The other terms have a
strict rate gap and summable coefficients.

Thus at a **fixed** sufficiently late date the single
disc gives a nonzero cubic leading term, the five copies
a nonzero quadratic one. No joint limit of time and
amplitude was taken.

#### 1.29.17. The same average throughout a smooth past

Write $U,\widetilde U$ for the coasts on the cover from
$\epsilon v,\epsilon Pv$ respectively. Choose the common
date in §1.29.16, then any sufficiently small $\epsilon>0$.
Translation invariance and uniqueness give
$P\widetilde U=\widetilde U$ throughout. At this date the
two nonlinear coefficients differ at the retained key
$k$. Hence $(PU)_k$ and $\widetilde U_k$ cannot agree
identically, by their row equations.

Moreover $PU$ has the same linear term in $\epsilon$ as
$\widetilde U$, since heat commutes with $P$. Thus in
(29) the quadratic term of $B(PU,PU)_k$ is the nonzero
one for the five copies. The quadratic term of $B(U,U)_k$
is zero. The omitted rows must supply the entire negative
through $P B(Z,Z)_k$ to this order.

Both the difference of retained velocities at $k$ and
this last nonlinear row are analytic in positive time.
For the latter restrict the absolutely convergent sum of
§1.20.14 to omitted inputs. Both are therefore nonzero
simultaneously except at isolated positive dates.

Now attach the smooth past of §1.28.5 to the single disc. Attach
its translate average to the five copies. These pasts
consist of disjoint circular fields, so each has zero
nonlinear term. Differentiation and the Laplacian commute
with averaging. The two prescribed forces therefore have
identical averages, including after release when both are
zero. All derivatives match at the joins as in §1.28.5.

The averaged velocities agree throughout the past and to
every order at the join. They differ arbitrarily soon
afterwards. Both full motions are uniquely determined and
global to the right. They have different full states at
release. Equation (29) identifies exactly what is lost on
passing to the common average.

### 1.30. How many ways of returning are needed?

#### 1.30.1. Translations that fix one output

Return to arbitrary states on the three-dimensional torus.
Translation by $2\pi v$ multiplies row $q$ by $e^{2\pi i v\cdot q}$.
For rational $v$, averaging over one cycle keeps precisely
the subgroup $H_v$ on which $v\cdot q$ is integral. Write
$P_v$ for this average. Fix $k\ne0$ and require $k\in H_v$.
At $p+q=k$ the two multipliers are inverse to one another.

Which inputs have the same multiplier for **every** such
$v$? Their difference must lie in $\mathbb Z k$. We give
an explicit separation, including when $k$ is not primitive.

First take integer $n\ge1$ and put
$$
        v_n=\frac{k\times(1,n,n^2)}{n^3}.
$$
All keys parallel to $k$ are retained. Writing $r=k\times q$,
the test is $n^3\mid r_1+nr_2+n^2r_3$. If every $|r_i|<n$,
successive reductions modulo $n$ give $r=0$. Thus every
other retained key has $|k||q|\ge n$.

Now write $k=d h$ with $d>0$ and $h$ primitive. Choose
an integer vector $b$ with $b\cdot h=1$. Use instead
$$
                          w_n=b/d+v_n .
$$
This still fixes $k$. At $q=jh$ the multiplier is one
precisely when $d\mid j$. At any other fixed $q$ the
quantity $v_n\cdot q$ tends to zero and is eventually
nonzero. Adding it to $b\cdot q/d$ eventually gives a
noninteger. Apply this to differences of keys. On any
finite list the multipliers for one sufficiently large
$n$ distinguish all different classes modulo $\mathbb Z k$.

We use the class of $q$ as its label at $k$. The other
input carries its negative. The zero label can only give
zero transfer, by transversality.

#### 1.30.2. When does every average follow the same equation?

Let $S_t a$ be the unforced motion. The following are
equivalent for any state $a$.

* Every pair of $a$ is quiet.
* The coast from $a$ is heat alone.
* For each rational $v$ there is an initial interval of
  positive length on which $P_v S_t a=S_t(P_v a)$.

If every pair is quiet, heat preserves that property by
multiplying both orders by the same factor. The same is
true after deleting any collection of opposite rows.
Uniqueness gives the other two assertions. Conversely if
the coast follows heat even on an initial interval, (23)
and uniqueness of its power series give $G_{k,\rho}=0$
everywhere. Section 1.26.8 gives quietness.

Suppose now some pair is active. There must be an attained
$t_*>0$ and $k\ne0$ with
$$
              (S_{t_*}a)_k\ne e^{-t_*|k|^2}a_k .
$$
Keep only keys parallel to $k$ in $a$, obtaining $c$.
Those rows cannot transport one another. Thus $S_t c$
is heat and $G(c)>0$. By §1.30.1,
$$
 x_0=W_{-1}(P_{v_n}a-c)\le |k|W_0(a)/n.
$$
For $3x_0<G(c)$ the coasts from $P_{v_n}a$ are global
by §1.2.1. In (1) the reference discount is at least
$G(c)$ so first contact is impossible. The distance in
row $k$ from this reference is at most $|k|x_0/G(c)$
throughout.

Thus $(S_{t_*}P_{v_n}a)_k$ tends to $e^{-t_*|k|^2}a_k$,
whereas $(P_{v_n}S_{t_*}a)_k$ equals $(S_{t_*}a)_k$.
For every sufficiently large $n$
this one row differs except at isolated positive dates of
the original coast by §1.20.15. This proves the equivalence
without a smallness assumption on $a$.

#### 1.30.3. How much fits under one label?

Return to the forced question of §1.27. At any state
write $x_q=|u_q|$, $p=k-q$, $\rho_q=|p|^2+|q|^2$.
At one $k\ne0$ take a nonempty finite set of inputs $q$
with one label. Choose $a$ of least $\rho_a$ among them.
For $q=a+jk$,
$$
  2\rho_q\ge\rho_q+\rho_a
    = |q-a|^2+|q+a-k|^2+|k|^2\ge (1+j^2)|k|^2 .
$$
The integers $j$ are distinct. The contribution of $j=0$
to $\sum |k|^2/\rho_q$ is at most two. For $j\ge1$ use
$$
       \frac{4}{1+j^2}\le\frac6j-\frac6{j+1}
$$
for both signs together. Thus **one label costs at most
eight** in this sum, even for an infinite set by exhaustion.

Let $S$ be any parts of at most $L$ labels, counting
opposites separately. Cauchy–Schwarz now gives
$$
 \begin{aligned}
  \left(\sum_{q\in S}x_q x_{k-q}\right)^2
  &\le\sum_{q\in S}\frac{1}{\rho_q}
                    \sum_{q\in S}\rho_q x_q^2 x_{k-q}^2 \\
  &\le \frac{16L}{|k|^2}I_k,\qquad
       I_k=\sum_q |q|^2 x_q^2 x_{k-q}^2 .
 \end{aligned}                                                \tag{31}
$$
Exchange $q$ and $k-q$ in the full second sum. We have
$\sum_k I_k=EY$ by counting each ordered pair once.
Here $E=\|u\|_0^2$ and $Y=\|u\|_1^2$.

#### 1.30.4. Several outputs at the same date

An unordered pair has the two labels $\{\ell,-\ell\}$,
possibly equal. Count this as one choice from now on.
At each $k$ allow $L_k$ choices. Charge each discarded
ordered term by its length divided by $|k|^2$. Write
$c_k$ for their total charge. Transversality bounds one
term by $x_q x_{k-q}/|k|$. By (31),
$$
  c_k\le b_k=\frac{\sqrt{32L_k I_k}}{|k|^2},\qquad
  \sum_{k\in F} b_k
   \le\left(32 EY\sum_{k\in F}\frac{L_k}{|k|^4}\right)^{1/2}. \tag{32}
$$
The last step is Cauchy–Schwarz. Choices can differ at
each output and can include as little or as much of each
label as we wish. The bounds are continuous along an
attained arc for fixed $L_k$ since $I_k$ is a convolution
of two continuously varying $\ell^1$ sequences.

We may also discard $R_k$ whole rates or parts of them.
Even if the two selections overlap, counting each ordered
term removed once gives a charge at most
$$
                        b_k+R_k h_k
$$
with $h_k$ from §1.27.4. There the estimate (21) bounds
$\sum h_k$ by $C\sqrt{EY}$.

Uniformly bounded $L_k,R_k$ would therefore give a common
bound on the time size of the charges on all prefixes.
But (32) allows considerably more. Up to length $K\ge1$,
taking $L_k$ proportional to $|k|$ only introduces
$\sum_{0<|k|\le K}|k|^{-3}\le C(1+\log K)$ inside the
square root, by dyadic shells. Can the motion afford
even this logarithm?

#### 1.30.5. The logarithm supplied by the forced motion

On each attained prefix $[s,b]$ write
$$
 \Gamma=\sum_{k\ne0}|B_k|/|k|^2,\qquad
 A(t)=\int_s^t\Gamma^2,\qquad I(t)=\int_s^t W^2 .
$$
The sum is continuous by the absolutely summable products
and continuity in $W=W_0$. In §1.27.3 take increasing
finite sets. At every $t$ on the prefix,
$$
                \sqrt{I(t)}\le C_0+2\sqrt{A(t)} .
$$
The constant depends on the given data up to $H$.
In particular a miss requires unbounded $A(b)$.

Put $K(t)=\max(1,W(t)^2)$ and $z(t)=1+\log K(t)$.
We claim a bound with a constant $C\ge1$ independent
of the prefix,
$$
                     z(t)\le C(1+A(t)).                       \tag{33}
$$
Use the finite row estimate of §1.25.18 at $j=3$,
retaining the terminal term as in §1.28.3. With prescribed
input $g$, $U(t)=\|u(t)\|_3^2$ satisfies
$$
 U(t)\le U(s)+2\int_s^H\|g\|_2^2
                 +128\int_s^t W^2 U .
$$
Thus $U(t)\le C_1 e^{128 I(t)}$ by Grönwall. By §1.1.4,
$W^2\le25 U$. This proves (33).

The cutoff $K$ has a second use at this same date. Since
$|B_k|\le |k|\sum_{p+q=k}x_p x_q$, the part of $\Gamma$
above $K$ is at most $W^2/K\le1$. In particular we know
how far to sum in (32) to leave a bounded remainder.

#### 1.30.6. How much of the cost can we divide away?

Let $\Phi$ be continuous and nondecreasing on $[1,\infty)$,
with $\Phi\ge1$. Require
$$
                  \int_1^\infty\frac{dr}{\Phi(r)}=\infty .
$$
**The motion reaches $H$ exactly when**
$$
                   \int_s^b\frac{\Gamma(t)^2}{\Phi(z(t))}\,dt \tag{34}
$$
**has a common finite bound on the attained prefixes.**

Arrival gives the bound by §1.27.1. For the converse use
(33) and $A'=\Gamma^2$ to get
$$
 \int_C^{C(1+A(b))}\frac{dr}{\Phi(r)}
 =C\int_s^b\frac{\Gamma^2}{\Phi(C(1+A))}\,dt
 \le C\int_s^b\frac{\Gamma^2}{\Phi(z)}\,dt .
$$
By the divergence hypothesis a bound on the right bounds
$A(b)$, which suffices.

For instance take $\Phi(r)=r(1+\log r)$. Its reciprocal
has primitive $\log(1+\log r)$. Thus (34) can discount
the square of the output sum by a logarithm of $K$ and a
further logarithm of that logarithm, using ones to keep
both factors positive. The divergence condition is the
step used in this proof. We draw no converse about faster
growing functions.

The two uses of $K$ in §1.30.5 now meet. A charge of size
$C\sqrt{EY\Phi(z)}$ has bounded cost in (34), since $E$
is bounded and $\int_s^b Y$ has one bound on all prefixes.

#### 1.30.7. Allow whole lists of returns to be discarded

Assume in addition that $\Phi(r)/r$ is nondecreasing.
Write $r_k=1+\log |k|$ for $k\ne0$. Fix $D>0$. At
each output allow up to
$$
 R_k=\left\lfloor D\sqrt{\Phi(r_k)}\right\rfloor
 \quad\text{rates and}\quad
 L_k=\left\lfloor D|k|\frac{\Phi(r_k)}{r_k}\right\rfloor
 \quad\text{pairs of opposite labels}.                       \tag{35}
$$
For $\Phi(r)=r$ these numbers grow as the square root
of the logarithm and the length itself. For the example
of §1.30.6 the second also gains a factor $1+\log r_k$.

Up to the cutoff $K$ we have
$$
 \sum_{0<|k|\le K} L_k |k|^{-4}
 \le D\,\frac{\Phi(z)}{z}\sum_{0<|k|\le K}|k|^{-3}
 \le C D\Phi(z) .
$$
Therefore (32) and (21) give, with $d_k=b_k+R_k h_k$,
$$
                  \sum_{0<|k|\le K}d_k
                     \le C_D\sqrt{EY\Phi(z)} .              \tag{36}
$$

Let $\widetilde B_k$ be the vector left after any such
deletions from $B_k$. All choices may change measurably
with time. Write
$$
    Z=\sum_{k\ne0}\frac{|\widetilde B_k|}
                           {|k|^2\sqrt{\Phi(r_k)}} .
$$
Sum first up to $K$ and bound the original tail by one.
This gives
$$
          \Gamma\le1+\sqrt{\Phi(z)}(Z+C_D\sqrt{EY}) .
$$
Hence a common bound on $\int_s^b Z^2$ for **some**
choices on each prefix gives arrival by (34). At arrival
every choice has a common bound since even the sum of
the absolute ordered contributions with these weights
is at most $W^2$.

#### 1.30.8. What must act together on a missed horizon?

Fix (35), an integer $N\ge1$ and $0<\eta<1$. A miss
would require an interval of positive length with $N$
distinct outputs, fixed on that interval, at each of which
$$
                 d_k<\eta\,|B_k|/|k|^2 .                     \tag{37}
$$
Indeed if at most $N$ outputs ever met this strict test
at once, use $|B_k|/|k|^2\le E/|k|\le M$ on those.
Use (36) on the others up to $K$. Then
$$
           \Gamma\le1+NM+\eta^{-1}C_D\sqrt{EY\Phi(z)} .
$$
This gives a common bound in (34), a contradiction.
The strict tests persist on an interval by continuity.
As in §1.27.6 we can start after any earlier attained
date and avoid any prescribed finite list of outputs.

On each selected row, deleting **any** of the allowed
lists changes the vector by less than $\eta|B_k|$.
In particular its remaining component along $B_k$ exceeds
$(1-\eta)|B_k|$. This uses the direction at the date in
question, which may vary across the interval.

Choose one unordered pair with positive component along
$B_k$. Remove its entire rate and both its labels. Repeat
while these choices are allowed. This gives more than
$\min(R_k,L_k)$ pairs with positive components, all at
different rates and all with different labels up to sign.
Using just the label deletions gives more than $L_k$
distinct label pairs with positive net components. No
individual input of a contributing pair has the zero label.

All these tests concern the actual forced motion. A date
on which all the nonlinear outputs vanish, as in §1.29,
could not supply them.

#### 1.30.9. One finite cycle per output

There is a finite version of the last conclusion. Again
suppose a miss. For each of the $N$ outputs we can fix
one rational translation throughout a common interval.
It leaves the output unchanged. Yet all but an arbitrarily
small fraction of the output, in the following sense,
must be supplied by pairs whose individual inputs change
under this translation.

Start with (37) for $\eta/2$. Pass to a closed subinterval
of positive length with a positive lower bound on all
$N$ lengths $|B_k|$. At each selected output restrict to
a finite list of unordered splits leaving total absolute
error less than $\eta|B_k|/2$ throughout. This is possible
by uniform smallness of the $\ell^2$ tails of the velocities
and the convolution estimate of §1.27.4.

Use $w_n$ of §1.30.1 separately for each output. Include
zero and both inputs of every retained split in the test
of separation. A single sufficiently large $n$ works on
all the lists, though the translations depend on $k$.

Delete every split with multiplier one on its inputs.
Allow also any $L_k$ further pairs of inverse multipliers
and any $R_k$ rates. On the finite list, multiplier one
costs nothing since its inputs have the zero label. The
other deletions cost less than $\eta|B_k|/2$ by (37).
Even losing the entire tail keeps the change below
$\eta|B_k|$. Thus the same conclusion holds with actual
finite cycles in place of the abstract labels.

With $P$ the corresponding average and $Z=u-Pu$ as in
(29), the $k$ row of $P B(Z,Z)$ alone must approximate
$B_k$ to this relative error. How much of this simultaneous
requirement can be met using the same input rows at
different outputs?

### 1.31. Which cancellations last a whole coast?

#### 1.31.1. Keep any part of a row

Let $u$ be an unforced motion from $a$, with positive dates
$I$ up to its own lifetime. Fix an output $k\ne0$. For any
fixed set $S$ of keys put
$$
 M_S(t)=\sum_{q\in S}-i(k\cdot u_{k-q}(t))\,\Pi_k u_q(t).
$$
**Every such sum is continuous from release and analytic
throughout $I$.** The change in this sum between states
$u,v$ has length at most
$$
 |k|(\|u\|_0+\|v\|_0)\|u-v\|_0 .
$$
Expand the difference into two products and use
Cauchy–Schwarz. This proves continuity even at release.

For analyticity use the one complex disc of §§1.20.13–15
about any interior date. The iterates converge row by row
there to holomorphic functions $w_q$, with the **same**
summable bounds $M_q$ as for the iterates. Replace $u$ by
$w$ in the displayed sum. The summands have bounds
$|k|M_{k-q}M_q$, whose sum is finite. Thus the sum is
holomorphic on the disc and agrees with $M_S$ on its real
diameter. We placed the derivative on $k$ on the real
motion before extending the formula.

Consequently, if this part of the row vanishes on
**any** open stretch of the coast, it vanishes throughout
the coast, including release. Otherwise its interior
zeros are isolated. At each such zero a finite derivative
is nonzero, by the local power series. We assert no
common bound on the order, or such a test at release.

#### 1.31.2. Can an average start working later?

Take one rational translation and its average $P$ as in
§1.30.1. Denote its multiplier on input $q$ by $\chi(q)$.
Fix an output $k$ with $\chi(k)=1$. Partition the
nonidentity multipliers in the image of $\chi$ into sets
$j=\{\zeta,\zeta^{-1}\}$, including singletons. Call the
finite family $J$. Put
$$
 C_j=M_{\{q:\chi(q)\in j\}},\qquad
 D_S=\sum_{j\in J\setminus S} C_j\quad(S\subseteq J).
$$
Both orders of a split belong together. The discrepancy
in (29) at $k$ is $D_\varnothing$.

Suppose $Pu$ follows the unforced equation on some open
stretch. Then $D_\varnothing$ vanishes there at every
retained output. By §1.31.1 it vanishes everywhere at
each one. The equation is automatic on the other rows
since the retained keys form a subgroup. Thus $Pu$ follows
the unforced equation throughout. By uniqueness we can
start the comparison afresh at any date of $u$.

If the average fails, one fixed retained output witnesses
failure except at isolated interior dates. At an exceptional
date the averaged velocity may have exactly the right
derivative. It still cannot follow its own unforced
equation on any interval from there.

So in §1.30.2 we could let each cycle choose **its own
open stretch anywhere** on the coast. This conclusion
concerns the coast in question. A forced motion can pass
through the initial states of many different coasts.

#### 1.31.3. An integer that survives a restart

Keep the same $P,k$. Record all subsets $S$ for which
$D_S$ vanishes identically. The record includes $J$.
Define
$$
 r=\min\{|S|:D_S\equiv0\},\qquad
 r(t)=\min\{|S|:D_S(t)=0\}.
$$
Only the sum is edited. The motion supplying its terms
is the original one. A deletion need not itself be a
translation average.

By §1.31.1 restricting to any open subinterval preserves
the entire record. In particular **$r$ is unchanged by
restarting the coast**. At every attained date $r(t)\le r$.
There are only finitely many deletions. Exclude the
isolated zeros of every sum which does not vanish
identically. On each compact interior interval this
excludes only finitely many dates. At every remaining
date the instantaneous record is exactly the full one.

Consequently on every nonempty open subinterval $U$,
$$
                         r=\max_{t\in U}r(t).                 \tag{38}
$$
Even if we could choose a different deletion of size
at most $l$ at each date of $U$ to make the sum zero,
one fixed deletion of size at most $l$ would already
suffice throughout the coast.

All rational translations, all retained outputs and
their finite lists of deletions together give only
countably many tests. Outside a countable set of dates
all their answers are simultaneously exact. This time
the argument does not give local finiteness.

#### 1.31.4. What a forced run would have to pass through

Return to §1.30.9. At **every** date in the common
interval take the unforced coast from the actual state
at that date. For the same $N$ outputs and the same
translation at each output we have
$$
                         r_k>L_k
$$
on each of these coasts. Indeed at release $D_S$ differs
from $B_k$ by less than $\eta|B_k|$ for every
$|S|\le L_k$. None of those sums is zero. Apply (38).
This argument requires no common length for the coasts.
The relative error estimate belongs to their launches.

What has been counted? Even a hundred positive multiples
of one nonzero function would require a hundred deletions.
We could ask instead for linear independence through time.

There is a warning in Step 5 of *One Bit Is All You Need,
And You Ain't Got It*. The amplitude of harmonic $n=1,2,4,\ldots$
at age $\tau$ is $2^{-n}e^{-n^2\tau}$. Its negative
base-two logarithm is exactly
$$
                    n+\frac{\tau}{\log 2}\,n^2 .
$$
The signs can be chosen independently. A single age
accounts for the change in all these numbers. Each
harmonic continues by heat alone.

Can we have many linearly independent contributions to
one output even when the same shear supplies them at
many outputs, and the shear itself needs nothing back?

#### 1.31.5. Supply many outputs with the same rows

Use §1.14.2. Fix positive integers $m,N$ and $W\ge N+m$.
In this example $W$ denotes a band width. Write
$$
 J_m=\{j\in\mathbb Z:1\le |j|\le m\},\quad
 H_j=(0,j,0),\quad V_l=(1,l,0).
$$
Take the velocity $\epsilon e_x$ at $H_j$ for $j\in J_m$
and $\epsilon e_z$ at $V_l$ for $|l|\le W$. Include the
conjugates and nothing else. Take any real $\epsilon\ne0$.
The unforced future is global.

At every $V_n$ with $|n|\le N$ there are exactly $2m$
nonzero ordered contributions at launch,
$$
         H_j+V_{n-j}=V_n,\qquad -i\epsilon^2 e_z .
$$
The velocity at $V_{n-j}$ cannot advect the shear. Fix
$Q>2m$ integral and use the translation of §1.30.1 with
$v=(-n,1,0)/Q$. It fixes $V_n$. The two input phases
in turns are $j/Q$ and $-j/Q$. Thus we have $m$ distinct
pairs of nonidentity multipliers, each supplying exactly
two contributions. The rate
$$
                         j^2+1+(n-j)^2
$$
also occurs at most twice, by the quadratic in $j$.

Removing any $L$ pairs of multipliers and $R$ rates
loses at most $(L+R)/m$ of the length. For prescribed
$N$ choose $m$ so large that this is less than $\eta$
even with the allowances (35) at all these outputs.
The strict tests persist on a common short interval.
Indeed only finitely many nonzero terms occur at release,
and §1.31.1 bounds the change uniformly in the deletion.

The horizontal inputs are the very same $2m$ rows at
every output. Each of them decays by heat alone.

#### 1.31.6. Can the equal contributions be independent?

Widen the band to $W\ge N+m^2$. Write $g_l(t)$ for the
vertical coefficient at $V_l$. The equation is
$$
 g'_l=-(1+l^2)g_l-i\epsilon\sum_{h\in J_m}e^{-h^2t}g_{l-h}.
$$
At release, for $|l|\le W-dm$, the derivative of order $d$
is a single even polynomial $P_d(l)$ of degree $2d$, with
leading coefficient $\epsilon(-1)^d$. Indeed $P_0=\epsilon$.
Differentiating the equation as in §1.28.3 gives
$$
 P_{d+1}(l)=-(1+l^2)P_d(l)
 -i\epsilon\sum_{a=0}^d\binom{d}{a}
             \sum_{h\in J_m}(-h^2)^a P_{d-a}(l-h).
$$
The sum is even, by changing $h$ to $-h$, and has degree
at most $2d$. Giving up $m$ places at either edge allows
every shift used in the induction.

Fix $|n|\le N$. The $m$ nonempty phase pairs contribute
in direction $e_z$ with coefficients
$$
              C_j(t)=-i\epsilon e^{-j^2 t}
                           (g_{n-j}(t)+g_{n+j}(t)),\quad 1\le j\le m.
$$
For $0\le d<m$, $C_j^{(d)}(0)$ is a polynomial of degree
$d$ in $j^2$, with leading coefficient
$-2i\epsilon^2(-2)^d$. Indeed apply the product rule,
take the highest powers from $P_{d-a}(n\pm j)$ and sum
the binomial coefficients. Our width covers all evaluations.

These polynomials form a basis through degree $m-1$.
In the evaluation matrix at $1^2,\ldots,m^2$, divide each
derivative column by its leading coefficient. Subtracting
combinations of earlier columns lets us use
$\prod_{i=1}^d(x-i^2)$ in column $d$. The matrix is now
triangular with determinant $\prod_{1\le i<j\le m}(j^2-i^2)$.
This [Vandermonde determinant on squares, A202768](https://oeis.org/A202768)
starts $1,3,120,151200$ at $m=1$. In particular the original
matrix is invertible.

A complex linear relation on any open interval would
extend throughout positive time and hence to every right
derivative at release. This proves **independence on every
open interval**, separately at each output. We also have
$r=m$, since the other phase pairs stay empty.

#### 1.31.7. A sign change invisible to all the deletions

Keep $W\ge N+2m$. Set $s_j=1$ for multiples of three,
$s_j=-1$ otherwise. Start a second motion with horizontal
coefficients $\epsilon s_j$ and vertical coefficients
$\epsilon s_{-l}$, again completing by conjugation.
All initial row lengths agree.

Look at all the $V_n$ with $3\mid n$ and $|n|\le N$.
The recipient is unchanged. Since $s_{j-n}=s_j$, each
individual incoming product is unchanged. Thus **every
initial deletion gives the same answer** there.

Let $T_j$ be the scalar transfer from $H_j,V_{n-j}$.
After removing the known heat derivative at its rate
$\rho_j$, the second motion gives
$$
                T'_j(0)+\rho_j T_j(0)
                  =-\epsilon^3\sum_{h\in J_m}s_j s_h s_{j+h}.
$$
Indeed differentiate $-i\epsilon s_j e^{-j^2 t}g_{n-j}$
and use the vertical equation with horizontal signs.
The width allows every second shift.

The first motion has all the signs positive. No product
of three signs exceeds one and $j=h=1$ gives minus one.
Consequently even after summing over $j$ the derivatives
differ at each selected output. Alternating signs
$s_j=(-1)^j$ would have missed this test at even $n$,
since they satisfy $s_js_h=s_{j+h}$.

Thus the lengths, the individual products at the chosen
outputs and their heat rates still do not specify what
the inputs of those products receive. We can have as
many such outputs together as we wish.

#### 1.31.8. What the shear cannot supply

Even with one phase pair the first nonzero derivative
at release can be as late in the list as we wish. Fix
$d\ge0$. Take horizontal velocity $b\cos y$ and vertical
velocity $c\cos x\cos((d+1)y)$, with $bc\ne0$ and
$3(|b|+|c|)<1$. Use $V_0$ and $v=(0,1/Q,0)$ with
$Q>d+2$. Every transfer into $V_0$ uses one of
$H_1,H_{-1}$ and has rate three. Thus $B_{V_0}$ is the
discrepancy there.

In the vertical equation each differentiation can
advance at most one place towards zero. From either
initial place $\pm(d+1)$ there is only one shortest
route. Both start at $c/4$ and each step multiplies by
$-ib/2$. Thus the transfer first appears at derivative
order $d$, with vertical coefficient
$$
                       (-ib/2)^{d+1}c/2 .
$$
Indeed the velocity at zero first appears one order
later, and $B_{V_0}$ has coefficient $g'_0+g_0$.

Now take **any** of the launches of §1.14.2. At $V_n$ the
shear is subject to a size restriction, regardless of
the signs, delays or number of terms. By Cauchy–Schwarz,
$$
 |B_{V_n}|^2
 \le \left(\sum_{j\ne0}j^{-2}\right)
      \sum_{j\ne0}j^2 |a_j|^2 |g_{n-j}|^2
 \le 4 I_{V_n}.                                             \tag{39}
$$
Use telescoping for $|j|\ge2$. The second sum occurs in
$I_{V_n}$ of (31), with the shear as the weighted input.

In particular this example can withstand all the deletions
of §1.31.5 while failing the stronger sufficient test (37)
as soon as one label pair is allowed. That test requires
$|B_k|^2>32 L_k I_k/\eta^2$.

Can we use the stronger inequality **before** summing
over the outputs?

### 1.32. Who supplies both inputs?

#### 1.32.1. How to count a branching

Take the forced run of §1.25.1. Start at any attained
date $s$. How much of a row at $t>s$ must have come
from interactions since $s$? How much did **both** their
inputs have to receive in turn?

We will give a necessary condition for missing $H$.
Choose any finite depth $d$ and number $N$ of rows.
There must be an open interval and $N$ fixed rows with
the following property throughout it.

Start with a row and go to an earlier
contribution to it. Follow one of the two inputs back
through finitely many such steps until a branching,
where we follow both. We can require $d$ branchings
on every path to an end. Our argument gives no advance
bound on the number of intervening steps.

For example at depth two we follow both inputs at
a first branching. On each side we must reach another
branching, giving four ends. It will not suffice for
one side to supply the other three times.

At each step we shall have many choices at the same
output and earlier date. We can even require all
the input keys selected at branchings to be distinct
up to sign across a prescribed finite number of trees.
All these assertions concern one actual motion. We do
not run it again with rows removed.

Fix $0<\theta,\eta<1$ and $M>0$, however close $\theta$
is to one, however small $\eta$ and however large $M$.
At a row we follow, the positive contributions passing
our tests must together supply more than $\theta$ of
its length in its own direction, after heat decay. At
each contributing date we allow less than $\eta$ of
the tested component to be accounted for by ineligible
splits, even in absolute value.

The size requirement concerns the sum of the passing
contributions. A single chosen path may supply very little.

#### 1.32.2. An allowance at each output

Use $x_p=|u_p|$, $E,Y,W$ of §1.25.1. Put
$$
 I_k=\sum_q |q|^2 x_q^2 x_{k-q}^2,\qquad
 c_k=M\sqrt{|k| I_k}.
$$
Recall that $\sum_k I_k=EY$. Use the same norms as in
§1.1.1 for real exponents and also for scalar arrays
vanishing at zero. Before taking any sum of lengths we
have
$$
                 \|c\|_{-1/2}^2\le M^2 EY.                    \tag{40}
$$
The integral of the right side has one bound for all
attained prefixes. This is where we use the particular
power of $|k|$ in $c_k$.

Fix $k\ne0$, a unit vector $e$ in the complex coefficient
space and a collection of eligible unordered splits
$p+q=k$. Write $\beta=\operatorname{Re}\langle e,B_k\rangle$.
Let $U$ be the sum of the lengths of the **ordered**
contributions in the remaining splits. Our two tests are
$$
                         \beta>c_k,\qquad U<\eta\beta.         \tag{41}
$$
If they hold, the component along $e$ from eligible
splits exceeds $(1-\eta)\beta$. Even discarding any $L$
opposite pairs of labels of §1.30.1 leaves a strictly
positive component provided
$$
                      32L\le (1-\eta)^2 M^2 |k| .             \tag{42}
$$
Indeed the absolute loss is at most $\sqrt{32 L I_k}$
by (32). There are therefore more than $L$ eligible
unordered pairs with positive **combined** component,
at distinct labels up to sign. Otherwise delete the
labels of all such pairs. The rates may coincide.

#### 1.32.3. What a row receives from an earlier date

When $x_k(t)>0$ put $e=u_k(t)/x_k(t)$. Use this same $e$
at each $s<v<t$ in (41), testing $B_k(v)$ and the inputs
at $v$. The eligible splits will be specified below. Put
$$
 J_k(t)=\int_s^t e^{-|k|^2(t-v)}
              {\bf1}_{\{\beta>c_k,\ U<\eta\beta\}}\,\beta\,dv. \tag{43}
$$
The integrand is nonnegative. The test on the receiving
row is $J_k(t)>\theta x_k(t)$.

This comparison uses precisely the heat decay at the
output. For a single freely decaying pair the corresponding
multiplier would be $e^{-(|p|^2+|q|^2)(t-v)}$ by (23).
Here the product was taken at $v$. It is its contribution
to the row $k$ that has to reach $t$.

Project the row equation in §1.27.3 onto $e$. On the
dates rejected by (41), $\beta\le c_k+U/\eta$.
If the receiving row fails its test, we get
$$
 \begin{aligned}
 (1-\theta)x_k(t)
 &\le e^{-|k|^2(t-s)}x_k(s)\\
 &\quad+\int_s^t e^{-|k|^2(t-v)}
                  (|g_k|+c_k+U/\eta)(v)\,dv .
 \end{aligned}                                                \tag{44}
$$
The bound also holds for $x_k(t)=0$. A larger eligible
set only increases (43). For increasing sets we can take
their union. The excluded absolute sum decreases to its
value for the union by summability, and the strict test
in (43) passes at a finite stage whenever it passes for
the union. Use monotone convergence.

Negative components have been discarded in (43). A
large receipt alone cannot guarantee a large final row.

#### 1.32.4. A finite number of steps to a branching

Let $P_0(t)$ consist of all occupied keys. Suppose we have
defined $P_{d-1}$ at all dates, where $d\ge1$. Start with
$P_{d,0}(t)=\varnothing$. At date $v$ allow a split if
$$
 \begin{array}{ll}
        p,q\in P_{d-1}(v) & \text{or}\\
        p\in P_{d,n}(v)\ \text{or}\ q\in P_{d,n}(v).&
 \end{array}                                                 \tag{45}
$$
Use these eligible splits in (43). Put $k$ in
$P_{d,n+1}(t)$ if $x_k(t)>0$ and $J_k(t)>\theta x_k(t)$.
The two alternatives in (45) are the test for a tree
to have Horton–Strahler number at least $d$ (§4.4).
On a relay give the unused input a leaf. We require
the heat integral to pass its test as well.

The sets increase in $n$, by induction and §1.32.3.
Write $P_d(t)=\bigcup_n P_{d,n}(t)$.

For a member of $P_{d,n+1}(t)$ there is an earlier
$v\in(s,t)$ satisfying (41). Choose a positive eligible
pair there. Under the first alternative follow both
inputs at depth $d-1$. Each belongs at some finite stage
if $d-1>0$. Under the second follow one at depth $d$,
now at stage $n$. We call this a relay. A relay spends
one stage. A branching spends one depth on both paths.
At stage zero a relay cannot continue.

Thus every selected tree is finite, by induction first
on $d$, then on $n$. Its terminal rows at depth zero
are occupied. All dates decrease strictly on each path.
The two inputs of a split occur at the same date. The
subsequent choices on their paths can use different dates.

Membership is a condition on the already given motion.
In particular a velocity coefficient occurs just once
in $u$ however many of these tests it passes.

#### 1.32.5. How much can the same input do?

At a single output, ruling out an input key $p$ and its
negative costs at most **one** pair of labels. In every
split touching that key, both inputs lie in the classes of $p$ or $-p$
modulo $\mathbb Z k$. By (42) we can avoid any list
of at most $L$ forbidden names, where a name identifies
a key with its negative.

Suppose we want $N$ trees of depth $d$ and begin
with a list of $F$ forbidden names. Choose $M$ so that
$$
               (1-\eta)^2 M^2\ge32(F+N(2^{d+1}-1)).
$$
This makes (42) available at every nonzero output for
the entire list we shall use. Take $N$ starting rows of
different names outside the list and add their names.
We shall prove their availability on a miss.

At each step avoid the current list. At a branching
add both names and keep them on the list for all
subsequent choices in the forest. The two names are
different. Opposite inputs give zero output key and
equal inputs give zero transfer. At a relay we need
add nothing. A tree of depth $d$ adds exactly
$2^{d+1}-2$ names, since the count starts at zero
and each branching doubles the previous count and
adds two. The allowance therefore suffices.

The key count at branchings leaves open how many
independent parameters specify the velocity. Relay
paths may reuse a row.

#### 1.32.6. The inequality for rows left out

For fixed $k$ all the membership tests above give
relatively open sets of dates. To check the induction,
occupancy is open. So is eligibility of any fixed split
in (45) if the previous memberships are open. Each
excluded length is then upper semicontinuous. On a
compact prefix the tails of the sum of lengths are
uniformly small by §1.31.1 and compactness of the
velocity path in $\ell^2$. Thus $U$ is upper
semicontinuous. The strict tests (41) are open in
$(v,t)$ on the occupied domain. Extend the integrand
of (43) by zero outside $s<v<t$. It is nonnegative and
lower semicontinuous there and on the boundary. Fatou's
lemma gives lower semicontinuity of the integral at
occupied dates. This completes the induction.

Put $h_{d,k}=x_k{\bf1}_{\{k\notin P_d\}}$, so $h_0=0$.
Use (45) with $P_d$ itself in place of $P_{d,n}$.
By §1.32.3, failure at every finite stage gives (44)
for this union. In an excluded split both inputs are
outside $P_d$ and at least one is outside $P_{d-1}$.
Consequently
$$
 U\le2|k|(h_{d-1}*h_d)_k,\qquad
 (a*b)_k=\sum_{p+q=k}a_p b_q .
$$
The two possible orientations account for the factor
two. This estimate uses the **same** two arrays at
every output at that date.

Write $\mathcal H(a,f)$ for the rowwise heat evolution
from $a$ at $s$ with source $f$. We have
$$
 \begin{aligned}
 h_d&\le w=(1-\theta)^{-1}\mathcal H(x(s),f),\\
 f_k&=|g_k|+c_k+(2/\eta)|k|(h_{d-1}*h_d)_k.
 \end{aligned}                                                \tag{46}
$$
All entries are nonnegative. Where the test succeeds
the left side is zero. No derivative of a membership
indicator was taken.

#### 1.32.7. Charge the shorter input

For scalar arrays $a,b$ vanishing at zero we have
$$
          \sum_{k\ne0}|k|\,|(a*b)_k|^2
              \le312\|a\|_1^2\|b\|_1^2.                     \tag{47}
$$
Take $K=|k|\ge1$, $N=\lfloor K\rfloor$. We first bound
$$
              \sum_{p+q=k,\ p,q\ne0}
                    \frac{1}{|p|^2|q|^2}\le\frac{312}{K}.
$$
Suppose $|p|\le |q|$, so $|q|\ge K/2$. In the cube
$\|p\|_\infty\le N$ use $4/(K^2|p|^2)$, outside it
$1/|p|^4$. There are $24r^2+2\le26r^2$ points with
$\|p\|_\infty=r\ge1$. The first sum therefore costs
at most $104N/K^2\le104/K$. The second costs at most
$26/N\le52/K$ by comparison with an integral. Exchange
$p,q$ to cover the other half.

Cauchy–Schwarz now gives
$$
 |(a*b)_k|^2\le\frac{312}{|k|}\sum_{p+q=k}
                         |p|^2 |a_p|^2 |q|^2 |b_q|^2 .
$$
Multiply by $|k|$ and count each ordered pair once.
This proves (47), first on finite sets and then by
exhaustion using absolute values. In particular it
controls the squared $H^{-1/2}$ norm of the last source
in (46). No independence of the different products
is assumed.

#### 1.32.8. The cost outside every fixed depth

For every fixed $d$ we claim a common bound on
$$
 \sup_{s\le t\le b}\|h_d(t)\|_{1/2}^2+
 \int_s^b\left(\|h_d\|_{3/2}^2+\|h_d\|_1^4\right)             \tag{48}
$$
over all attained prefixes. The bound may depend on
$s,d,\theta,\eta,M$ and the data.

Use induction from $h_0=0$. On each compact prefix,
(40), (47) and $0\le h_j\le x$ give
$f\in L^2 H^{-1/2}$ in (46). For the heat solution $w$
write $A=\|w\|_{1/2}^2$, $G=\|w\|_{3/2}^2$. Multiply each
scalar equation by $2|k|w_k$ and use
$2ab\le a^2+b^2$. This gives
$$
 A(t)+\int_s^t G\le A(s)+(1-\theta)^{-2}
                                   \int_s^t\|f\|_{-1/2}^2 .
$$
Apply first on finite sets. Applied to tails the same
bound gives continuity in $H^{1/2}$. Exhaustion gives
the displayed inequality.

The data, force and (40) have a common allowance on
every prefix. For the last source use (47) and $h_d\le w$
to bound its cost in the integrand by
$$
 C\|h_{d-1}\|_1^2\|w\|_1^2
 \le C\|h_{d-1}\|_1^2\sqrt{AG}
 \le G/2+C'\|h_{d-1}\|_1^4 A .
$$
Absorb $G/2$. The coefficient of $A$ is integrable
with one bound by induction. Grönwall bounds $A$
and then $\int G$. Finally $\|h_d\|_1^4\le AG$, proving
(48). This is the use of the relay in (45). Without it
the second factor in the first line could be the entire
velocity, for which this argument has no such bound.

#### 1.32.9. The cost of the rows that remain

We return to the logarithm. Put $I(t)=\int_s^t W^2$ and
$R=2+\|u(t)\|_3^2$. Section 1.30.5 gives
$1+\log R\le C(1+I(t))$. For any $0\le h\le x$ split its
sum of lengths $W(h)$ at frequency $R$. Cauchy–Schwarz
gives
$$
 W(h)\le C\sqrt{1+\log R}\,\|h\|_{3/2}
                         +C R^{-3/2}\|u\|_3 .
$$
Indeed the two sums of weights are $\sum_{0<|k|\le R}|k|^{-3}$
and $\sum_{|k|>R}|k|^{-6}$. Use dyadic shells. The
last term in the display is bounded. For this logarithmic
split and the critical order see §4.4. Thus
$$
           \int_s^b\frac{W(h)^2}{1+I}
                 \le C\left(1+\int_s^b\|h\|_{3/2}^2\right).   \tag{49}
$$
For $h=h_d$ the right side is bounded uniformly by (48).
For $h=x$ the left side is exactly $\log(1+I(b))$.
It must be unbounded on a miss by §1.3.16.

Consequently the left side for $x-h_d$, the rows in
$P_d$, is unbounded on a miss. The same holds for the
intersection of any finite number of such tests, even
with different parameters. The omitted sum is bounded
by the sum of their omitted lengths. Even removing any
fixed number $n$ of further rows at each date costs at
most $\sqrt{nE}$ in $W$, by Cauchy–Schwarz.

In particular arbitrarily many selected rows must be
present together on some interval, by openness. We can
exclude any fixed list and choose different names. And
we could have begun at any later attained date.

#### 1.32.10. Require both inputs at the first step

We can insist on more at the starting rows. Fix $d$.
At the current date take only $k\in P_d$ and put
$e=u_k/x_k$. Apply (41) **at this date**, now making a
split eligible only if **both** inputs belong to $P_d$.
Call the passing rows $R_d$. Set
$$
 X=\|u\|_{1/2}^2,\qquad Z=\|u\|_{3/2}^2,\qquad
 F=\sum_{k\in R_d}|k|\operatorname{Re}\langle u_k,B_k\rangle .
$$
Here $F$ is positive whenever $R_d$ is nonempty. On a
miss we claim unbounded values of
$$
                  \int_s^b\frac{(F-Z/2)_+}{1+X}.             \tag{50}
$$

Test the row equation against $|k|u_k$ and sum real
parts. This gives $X'/2+Z$ on the left. All terms
converge on each compact prefix by $H^3$ continuity,
or integrate first on finite sets. We estimate the
contributions outside $F$. Write $h=h_d$.

Outputs outside $P_d$ contribute in absolute value at most
$$
 \|h\|_{3/2}\|B\|_{-1/2}
       \le C\|h\|_{3/2}\|u\|_1^2
       \le C\|h\|_{3/2}\sqrt{XZ}.
$$
Here (47) applies to $x*x$ since
$|B_k|\le |k|(x*x)_k$. The force at all outputs costs
at most $\|g\|_{-1/2}\sqrt Z$.

We still have to estimate the rows in $P_d$ that fail
one of the two tests. This time even one input outside
$P_d$ makes a split ineligible.

#### 1.32.11. Two different uses of a mixed product

On the remaining rows, $\beta\le c_k+U/\eta$. Now
$U\le2|k|(h*x)_k$, since an ineligible split has at
least one input outside $P_d$. Thus their total
contribution is bounded above by
$$
 \sqrt Z\big(M\sqrt{EY}+C_\eta\|h\|_1\|u\|_1\big)
 \le M\sqrt{ZEY}+C_\eta\|h\|_1 X^{1/4} Z^{3/4}
$$
by (40), (47) and interpolation. The entire velocity
has reappeared, just where §1.32.8 warned against it.
But now we are estimating **its own** differential
inequality. We have the $Z$ on the left.

Use Young's inequality on this bound and those of
§1.32.10, spending in all at most $Z/4$. With a constant
depending on the parameters this gives
$$
 \begin{aligned}
 X'/2+3Z/4 &\le F+A+DX,\\
 A&=C(\|g\|_{-1/2}^2+EY),\\
 D&=C(\|h\|_{3/2}^2+\|h\|_1^4).
 \end{aligned}
$$
Both $A$ and $D$ have bounded integrals by §1.25.1 and
(48). Subtract $Z/2$ on both sides, divide by $1+X$
and integrate. A uniform bound on (50) would bound
$\log(1+X)$ and $\int Z/(1+X)$, hence also $\int Z$.
By (49) with $h=x$ this gives arrival. Conversely at
arrival (50) is bounded by continuity of the full
absolute majorants. This proves the claim.

At each of the contributing outputs the receiving row
and **both** inputs of every eligible pair have reached
depth $d$. No alignment with a future velocity was
assumed here.

#### 1.32.12. How many at once?

By incompressibility and Cauchy–Schwarz,
$|B_k|\le\sum_{p+q=k} x_p |q| x_q\le\sqrt{EY}$.
For any finite set $R$ of nonzero keys we therefore have
$$
 \left(\sum_{k\in R}|k|\operatorname{Re}\langle u_k,B_k\rangle
       \right)^2\le 4 Z E Y\sum_{k\in R}\frac1{|k|}.           \tag{51}
$$
Use $|k|^{3/2}x_k$ in the first factor of Cauchy–Schwarz.
The direct estimate even gives one in place of four.

Fix $D_0>0$. On a miss there must be a common open
interval and one finite set $R\subset R_d$ there with
$$
 \begin{aligned}
 \sum_{k\in R}|k|\operatorname{Re}\langle u_k,B_k\rangle
      &> Z/2,\\
                    \sum_{k\in R}|k|^{-1}&>D_0(1+X).
 \end{aligned}                                                \tag{52}
$$
Indeed otherwise at any date with $F>Z/2$ exhaust
$R_d$ by finite sets. Once the first test holds the
second would have to fail, since both tests and the
memberships are open. By (51) and $2ab\le a^2+b^2$,
$(F-Z/2)_+\le 2 D_0 EY(1+X)$. This contradicts (50).
Strictness supplies the interval.

This improves a count. The farther out the outputs,
the more of them are required. Each costs at most one
in the second sum and opposite keys cost at most two.
Take $D_0$ large enough to choose all the starting
rows in §1.32.5 outside any prescribed finite list.
We may repeat the whole argument from any later
attained date.

#### 1.32.13. A consequence at switch-off

On the interval of (52) take any one of the selected
outputs and an integer $L$ satisfying (42). The component
from its eligible splits stays positive after any $L$
deletions. In fact even the **full** output projected
onto its current direction $e=u_k/x_k$ keeps a positive
component after discarding any $L$ pairs of labels.
Use $\beta>c_k$ and (32) directly.

On a closed subinterval of positive length the lower
bound $\beta-\sqrt{32 L I_k}$ has a positive minimum.
Truncate the splits with absolute tail smaller than
half this minimum. Use §1.30.1 to fix one finite cycle
separating the labels on this list, including zero and
both inputs. The zero label contributes nothing. Even
discarding the entire tail as well as the chosen labels
leaves positive component. More precisely, compare with
the full output, charging just the selected splits on
the list and then at most the whole tail in absolute
value. This covers every possible collision with the
tail in the finite cycle.

Do this for the finite set $R$ on the same subinterval.
Turn off the force at **any** date there. On the resulting
coast the integer of (38) exceeds $L$ at each selected
output for its chosen cycle. This concerns the full
velocity. We never had to assume that membership in
$P_d$ would persist on switching off.

Thus the histories just proved necessary on the forced
side also require exact distinctions on the unforced
side, however long that coast lasts. The shear of
§1.31 shows the danger in reversing the implication.

The number of relays is finite in each selected tree.
Our bounds depend on depth. We have neither a single
infinite tree nor a bound on how long the intervening
paths can be. How much can those paths share?

### 1.33. Can every relay use fresh inputs?

#### 1.33.1. A list with infinitely many names

One choice at each branching in §1.32 gave us distinct
input names. What if every route to a branching has
to use the same few rows along the way?

Give a name $\{p,-p\}$ weight $1/|p|$. A list of weight
one can contain all the keys $(2^j,0,0)$, $j\ge1$, up to
sign. Its first thousand names already cost almost as
much as the whole list. We will allow **any** list of
bounded weight.

Suppose the forced run misses $H$. Start at any attained
$s$. Fix a depth $d\ge1$, a number $N\ge1$ of trees and
a finite allowance $A\ge0$ for forbidden names. On some
open interval there is a **finite family of forests**
in this one motion. Throughout the interval, for every
list of weight at most $A$, one of the forests avoids
the entire list. The same family works for all the lists,
even infinite ones.

Each forest has $N$ roots with histories of depth $d$.
At each root we can also take a split at the current
date and give both its inputs histories of depth $d$.
Count the roots and both inputs of every split, including
the input we leave behind at a relay. All those names
are different within the forest. Following an input
uses its history without counting its name a second time.

Starting at row $k$, we reach the next branching in at most
$$
             m(k)=1+\lfloor\log_8 |k|\rfloor                 \tag{53}
$$
steps, counting the branching itself. The bound applies
again at every intervening row. A move to a small key can
shorten the allowance. A move to a large one cannot extend it.
For example a row of length $64$ allows three steps.
If the first is a relay to a row of length seven, the
next step must already branch.

We shall keep the two tests of §1.32.1 with any prescribed
$\theta,\eta,M$. We will also give a requirement on the
current contributions at the roots. It matters how much is
left when we avoid the list.

#### 1.33.2. Stop each row separately

Use the same forced motion and $x_k=|u_k|$ as in §1.25.1.
First fix any parameters in (41) and (43). At depth zero
take all occupied keys as $Q_0$. At depth $d\ge1$ begin
with $Q_{d,0}=\varnothing$. For $j<m(k)$ use (45)
with $Q_{d-1},Q_{d,j}$ as the two sets. Thus an eligible
split at $v$ has
$$
 p,q\in Q_{d-1}(v)
 \quad\text{or}\quad
 p\in Q_{d,j}(v)\ \text{or}\ q\in Q_{d,j}(v).
$$
Put $k$ in $Q_{d,j+1}(t)$ when occupied and passing (43).
Once $j=m(k)$, keep that answer for $k$ at every further
stage. Thus $k\in Q_d(t)$ exactly when $k\in Q_{d,m(k)}(t)$.

The sets increase with stage. Starting with the empty set,
each inclusion enlarges the next set of allowed splits,
and the rows stopped earlier keep their answers. All
memberships are open in date as in §1.32.6.
A row used at stage $j$ can always be taken at rank
$\min(j,m(k))$. Following a relay from rank $j+1$ therefore
leaves rank at most $j$. At a branching each input starts
its own count at the preceding depth.

Fix the depth for the moment. Write
$$
 a_k=x_k{\bf1}_{k\notin Q_{d-1}},\qquad
 h_{j,k}=x_k{\bf1}_{k\notin Q_{d,j}},\qquad
 h_{*,k}=h_{m(k),k}.
$$
All arrays are zero at zero. With $\mathcal H$ of (46) put
$$
 \begin{aligned}
 f&=(1-\theta)^{-1}\mathcal H(x(s),|g|+c),\\
 \mathcal K y&=\frac{2}{\eta(1-\theta)}
             \mathcal H\big(0,(|k|(a*y)_k)_k\big).
 \end{aligned}
$$
Equation (44) and the two orientations in §1.32.6 give
$$
 h_0=x,\qquad h_{j+1,k}\le f_k+(\mathcal K h_j)_k
                           \quad(j<m(k)).                      \tag{54}
$$
After the stop, a fresh application of (54) could ask for
a step we have refused to take.

#### 1.33.3. Subtract at the same stage

Start a second calculation at exactly the same values.
Use just the part of (54) that passes a previous array on,
and keep going at every key,
$$
 z_0=x,\qquad z_{j+1}=\mathcal K z_j.
$$
Put
$$
 r_k=z_{m(k),k},\qquad
 P_k=\max_{0\le j\le m(k)}(h_{j,k}-z_{j,k})_+ .
$$
In particular $0\le P\le x$. We claim
$$
           h_*\le P+r,\qquad P\le f+\mathcal K(P+r).           \tag{55}
$$

The first inequality uses the last term in the maximum.
For the second we need an estimate at **every input** of a
convolution at stage $j$. At a key still in the comparison
we have $h_{j,k}\le P_k+z_{j,k}$. At one already stopped
we have $h_{j,k}=h_{*,k}\le P_k+r_k$. Thus
$$
                    h_j\le P+r+z_j
$$
on the whole lattice. Whenever $j<m(k)$, positivity gives
$$
 \begin{aligned}
 h_{j+1,k}-z_{j+1,k}
 &\le f_k+(\mathcal K(P+r))_k
              +(\mathcal K z_j)_k-z_{j+1,k}\\
 &= f_k+(\mathcal K(P+r))_k .
 \end{aligned}
$$
At stage zero the difference is zero. Taking the positive
part and maximum proves (55).

The two terms that cancel here use all the same earlier
rows at all the same dates. Stopping the second calculation
at its inputs as well could change the difference. The one
term still to pay for is $r$. Each row asks for it at a
different stage.

Can we omit $r$ in the estimate for $P$? Test (54) alone
on three entries, with $x=(1,1,1)$, $f=0$, caps $(1,1,3)$
and $\mathcal K(a,b,c)=(0,a,b)$. Use equality until each
stop. Then $h_j=(0,1,1)$ for every $j\ge1$, whereas
$z_1=(0,1,1)$, $z_2=(0,0,1)$ and $z_3=0$. Thus
$P=(0,0,1)$ and $\mathcal K P=0$. The missing unit comes
from $r=(0,1,0)$ through $\mathcal K r$.

#### 1.33.4. Run the product estimate the other way

We will prove (48) for $h_*$ by induction over depth.
At depth zero nothing is left out. Thus for $a$, the
array left out at the preceding depth, we may use in
particular a common bound on $\int_s^b\|a\|_1^4$.

The first iterate starts from $x$, for which we do not
have that bound. Use (47) to obtain instead
$$
              \|a*y\|_{-1}^2\le312\|a\|_1^2\|y\|_{-1/2}^2 .  \tag{56}
$$
As usual omit the zero output and take both inputs zero
at zero. For finitely supported real arrays and any test
$c$ vanishing at zero, put $\check a_p=a_{-p}$. Then
$$
 \begin{aligned}
 \left|\sum_k c_k(a*y)_k\right|
 &=\left|\sum_q y_q(c*\check a)_q\right|\\
 &\le \|y\|_{-1/2}\|c*\check a\|_{1/2}\\
 &\le \sqrt{312}\,\|y\|_{-1/2}\|c\|_1\|a\|_1 .
 \end{aligned}
$$
Use $c_k=(a*y)_k/|k|^2$ away from zero. The sum on the
left and $\|c\|_1^2$ both give $\|a*y\|_{-1}^2$.
Cancel its square root if positive.

For general inputs apply the finite result to increasing
truncations of the absolute values. Monotone convergence
gives (56) for the absolute majorant, hence absolute
convergence at every nonzero output and the same bound
for the signed convolution.

Multiplication of that convolution by $|k|$ gives a source
in $H^{-2}$. Heat will then control one fewer derivative
than it would for a source in $H^{-1}$. How can this help
with the three halves of a derivative in (48)?

#### 1.33.5. A common estimate for two heat calculations

For $w=\mathcal H(w(s),l)$ and any real $\sigma$, put
$U=\|w\|_\sigma^2$, $G=\|w\|_{\sigma+1}^2$. We have
$$
 U(t)+\int_s^t G\le U(s)+\int_s^t\|l\|_{\sigma-1}^2 .
$$
Indeed multiply each row equation by $2|k|^{2\sigma}w_k$
and use $2ab\le a^2+b^2$. Take finite sums first. If
the right side is finite through $b$, applying this
estimate on tails gives continuity in $H^\sigma$ and
exhaustion gives the inequality on $[s,b]$.

Suppose the source cost at a date is at most
$$
             L+C(J+V),\qquad V^2\le UG ,
$$
where $L,C,J,V$ are nonnegative functions of date and
$U(s)+\int_s^b (L+C^2+J^2)$ has a common bound. Then
$$
 CJ\le (C^2+J^2)/2,\qquad
 CV\le G/2+C^2U/2 .
$$
Absorb $G/2$ and apply Grönwall to $U$ with coefficient
$C^2/2$. This bounds $\sup U$ and then $\int G$ uniformly.
We will use also
$$
                \|w\|_{\sigma+1/2}^4\le UG
$$
by Cauchy–Schwarz. The same interpolation works for
any array bounded entrywise in absolute value by $|w|$.

In both applications we check finiteness on each attained
prefix first. A bound which uses the entire output
norm to control the source need not hold with just the
output rows of a finite sum.

#### 1.33.6. Pay at a different stage in each row

Use only finite sums
$$
 V_m=\sum_{j=1}^m32^j z_j,\qquad V_0=0,\qquad
 V_{m+1}=32\mathcal K(x+V_m).
$$
The sums increase entrywise since $a,x\ge0$. Apply
§1.33.5 to $w=V_{m+1}$ with $\sigma=-1$ and zero initial
data. By (56) its squared source norm in $H^{-2}$ is at most
$$
 C_0\|a\|_1^2\big(\|x\|_{-1/2}^2+\|V_m\|_{-1/2}^2\big).
$$
Here $C_0$ includes the factor $32^2$. The first term in
parentheses is at most $E$. The second is at most
$\|V_{m+1}\|_{-1}\|V_{m+1}\|_0$ by monotonicity and
interpolation. To justify finiteness first use induction
from $V_0=0$. At each step the preceding sum has integrable
fourth power of its $H^{-1/2}$ norm by §1.33.5. This pays
for the displayed product by Cauchy–Schwarz.

Now use the uniform estimate of §1.33.5 with
$C=C_0\|a\|_1^2$, $J=E$ and $L=0$. By induction on depth
and §1.25.1 we have the two square integrals. Thus
$$
       \sup_{s\le t\le b}\|V_m\|_{-1}^2+\int_s^b\|V_m\|_0^2
$$
has one bound independent of **both** $m$ and $b$.

On any finite set of outputs take $m$ at least the largest
$m(k)$ there. At each such key
$$
 |k|^3 r_k^2\le 32^{2m(k)}z_{m(k),k}^2\le V_{m,k}^2 ,
$$
since $|k|<8^{m(k)}$ and $8^3\le32^2$. Sum and integrate,
or first divide by $|k|^2$ and take the supremum after
summing. Exhaustion gives (48) for $r$, including the
fourth power by interpolation. No last stage common to
the whole lattice has been used.

#### 1.33.7. Close the estimate after stopping

Use (55) with
$$
                 w=f+\mathcal K(P+r),\qquad 0\le P\le w.
$$
By (47) the squared source norm in $H^{-1/2}$ is bounded
by
$$
 C_1\big(\|g\|_{-1/2}^2+M^2EY\big)
          +C_1\|a\|_1^2\big(\|r\|_1^2+\|P\|_1^2\big).
$$
Indeed (40) pays for $c$ in $f$. The arrays involved
are measurable row by row, using §1.32.6 and the finite
maximum in §1.33.3. On a compact prefix $P\le x$, and
§1.33.6 bounds $\int\|r\|_1^4$, so the displayed bound
is integrable there.

Apply §1.33.5 with $\sigma=1/2$. The initial value
$x(s)/(1-\theta)$ is fixed. The first term has bounded
integral by §1.25.1. For the second use
$$
 C=C_1\|a\|_1^2,\qquad J=\|r\|_1^2,\qquad
 V=\|P\|_1^2\le\|w\|_{1/2}\|w\|_{3/2}.
$$
This proves (48) for $w$ and hence for $h_*\le w+r$.
The induction on depth is complete.

We can now use §§1.32.9–13 with $Q_d$ in place of $P_d$.
Indeed only the bound on the omitted array and openness
of membership were needed there. In particular (50) still
uses the current direction at the root and requires **both**
inputs to be in $Q_d$ at the current date.

We have bounded the number of relays starting at any
particular key. The bound can be large compared with
the number of choices at a later step in the construction.

#### 1.33.8. Which outputs can we afford to lose?

At a date let $R_d$ be the rows passing the current
test in §1.32.10 with $Q_d$. Use $X,Z,F$ there, and write
$F_R$ for the contribution from a subset $R$ of those rows.
For any $0<\gamma<1$ and $D>0$, on a miss we can take a
**fixed finite** $R\subset R_d$ on an open interval with
$$
 F_R>\gamma Z+L,\qquad L=2\sqrt{ZEYD(1+X)} .                 \tag{57}
$$
Consequently throughout that interval
$$
     F_{R\setminus S}>\gamma Z
     \quad\text{whenever}\quad
     S\subseteq R,\quad \sum_{k\in S}|k|^{-1}\le D(1+X).
$$
This follows immediately from (51). Opposite keys count
separately in this sum. The subset can change at every date.

To prove (57) choose $\gamma<\lambda<1$. In §1.32.11
spend $(1-\lambda)Z/2$ in Young's inequalities. This
changes the constants on the integrable terms. Subtract
$\lambda Z$, leaving $(1-\lambda)Z/2$ on the left.
The same proof gives unbounded integrals in (50) with
$\lambda Z$ in place of $Z/2$. But
$$
 \begin{aligned}
 L&\le(\lambda-\gamma)Z+
                \frac{DEY(1+X)}{\lambda-\gamma},\\
 \frac{(F-\lambda Z)_+}{1+X}
 &\le\frac{(F-\gamma Z-L)_+}{1+X}+\frac{DEY}{\lambda-\gamma}.
 \end{aligned}
$$
The last term has bounded integral. At some date, therefore,
$F>\gamma Z+L$. Take a finite sum preserving strictness,
then a common interval by continuity of the finite sum,
$X,Z,E,Y$ and openness of the tests.

The weight of the **outputs** in (57) is now useful in
a second way. We will charge that same weight for each
**input** we wish to exclude, even at other outputs.

#### 1.33.9. Pay for the keys we have already used

Fix a nonzero output $k$, put $K=|k|$ and charge a signed
input key $a\ne0$ at this output by
$$
                   w_k(a)=\min(1,K/|a|).
$$
An ordered term with $p+q=k$ has length at most
$\min(K,|q|)x_p x_q$ by incompressibility. For **either**
endpoint $a=p,q$ its square is at most
$$
               w_k(a)(|p|^2+|q|^2)x_p^2 x_q^2 .
$$
Indeed when $|a|\le K$ use $|q|^2$. Otherwise
$K^2\le (K/|a|)|a|^2$. Zero inputs vanish.

Let $S$ be a set of signed keys. Discard every split
touching $S$. Assign each discarded order to one of its
endpoints in $S$. Each endpoint can be charged at most
twice, once in each position. The second factors in the
display sum to at most $2I_k$ by exchanging the two
inputs. Thus by Cauchy–Schwarz the square of the sum
of discarded lengths is at most
$$
                        4 I_k\sum_{a\in S}w_k(a).
$$
This holds first for any finite part of the discard,
then for all of it by exhaustion.

Use a list of names of weight at most $B$, taking both
signs. Their charge is at most $2KB$. At rank $n+1\le m(k)$
also exclude the cube $|a|_\infty\le2^n$. Even at unit
charge this adds at most
$$
                 (2\cdot 2^n+1)^3\le27\cdot8^n\le27K .
$$
Consequently the total discarded length $T$ satisfies
$$
                        T^2\le (8B+108)K I_k.                 \tag{58}
$$

We discarded individual keys with their partners. We
have made no claim that an entire label modulo $\mathbb Z k$
can be discarded at this price.

#### 1.33.10. Keep the contribution as well as the choice

Choose any $0<\alpha<1$. In addition to the histories of
§1.33.1 we want the current contributions left at the
available roots to exceed $\alpha Z$. Fix for now any
finite $B\ge A$. Use stricter parameters
$\theta',\eta',M'$ in (41), (43) and §1.33.2. Choose
$\delta>0$ and $1/2<\gamma<1$ so that
$$
 \begin{gathered}
 c_*=1-\eta'-\delta,\qquad
 \eta'+\delta<\eta,\qquad c_*\theta'>\theta,\qquad
 c_*\gamma>\alpha,\\
              M'\ge M,\qquad (\delta M')^2\ge8B+108 .
 \end{gathered}
$$
First take $\eta',\delta$ small, then $\theta',\gamma$
close to one and finally $M'$ large. All earlier estimates
apply with these fixed choices.

At **each** passing date for a row of rank $n+1$, (58)
gives $T<\delta\beta$. Even counting these discards as
ineligible, the excluded length is less than $\eta\beta$.
The remaining eligible splits together have component
greater than $c_*\beta$. The two orders of a split were
kept or discarded together. Some remaining pair therefore
has positive combined component. Both its names are new
relative to the list and each costs at most $2^{-n}$.

Keep the list fixed while looking back from $t$.
Integrating on just the original passing dates in (43)
gives more than $c_*\theta' x_k(t)>\theta x_k(t)$ from
the remaining eligible splits in the direction at $t$.
All sums used here are measurable, by absolute convergence
and the open tests. The comparison always uses the same
original row $u_k(t)$.

At a root in (57) the current test requires both inputs
in $Q_d$. Use (58) with $n=0$ there. After removing from
$R$ the rows whose names are forbidden by the original
list of weight at most $A$, the weight removed is at most
$2A$. Take $D\ge2A$ in (57). The remaining eligible
contributions, tested with $|k|u_k$ and summed over the
remaining roots, exceed $c_*\gamma Z>\alpha Z$.
Here we use all remaining roots in $R$. We have yet to
choose the $N$ roots of any forest.

#### 1.33.11. Put both new names on the list

How large must $B$ have been? Between starting a row
and the next branching, include the split at that
branching. At rank $n+1$ the two new names together
cost at most $2\cdot 2^{-n}$. At a relay the next rank
is strictly smaller. Thus the total charge up to and
including the branching is less than
$$
                        \sum_{n\ge0}2\cdot2^{-n}=4 .
$$
On the two sides start again. A history of depth $d$
therefore adds weight at most
$$
                 b_d=4(2^d-1),\qquad b_0=0,\quad
                 b_{d+1}=4+2b_d .
$$
This estimate counts both inputs even when only one
is followed. The two names of a positive combined pair
are different by §1.32.5.

Take
$$
                 D=2(A+N),\qquad B=A+N(3+3b_d).
$$
Fix a date in the interval of (57). We can choose $N$
different root names outside the original list. Indeed,
even after removing the list and fewer than $N$ further
names, the remaining sum exceeds $\gamma Z$.

Put all the chosen roots on the list. Give each its
history of depth $d$. Also choose for each root one
**current** positive combined pair from §1.33.10 and
give both those inputs histories of depth $d$.
For each root we have allowed one root name, two
current input names and three histories.

At every split apply §1.33.10 with the list so far.
For an earlier split choose a passing date strictly
between $s$ and the receiving date, possible by (43).
Add both input names immediately and keep them through
all subsequent choices, across the whole forest.
At a branching reserve $b_{d-1}$ for each side if $d$
levels remain. At a relay only the smaller ranks can
still be charged before the next branching. These
reservations keep every partial list within $B$.

Thus the same construction works for any one prescribed
list. How can we choose a finite collection of forests
before we know which names to avoid?

#### 1.33.12. One finite family for every list

Keep the order, ranks and dates of one successful
construction. Replace the original list by **any** list
of weight at most $A$ disjoint from the forest's names.
The same choices still work. At each split the enlarged
list still weighs at most $B$. The chosen pair still
avoids it and the small cube. The original tests use
the full motion, so §1.33.10 still pays for the remaining
contributions on the same passing dates.

Still at the fixed date, suppose no finite family works.
Enumerate the different finite name sets of successful
forests. There are at most countably many, even though
the dates in their histories can vary. If there are only
finitely many, take one forest for each set and apply
§1.33.11. Otherwise, for each $j$ there is a list of
weight at most $A$ meeting each of the first $j$ sets.

Pass to a subsequence along which the first name is
always present or always absent. Repeat for each name
and take the diagonal subsequence. Membership of each
name is eventually constant. The limiting list still
has weight at most $A$, since every finite part does.
It meets every enumerated set, since each such set is
finite. This contradicts §1.33.11. This is where we
needed to allow infinite lists.

Take a finite family that works. Move the root date
slightly, moving the current splits with it. Keep all
strictly earlier dates fixed. The inequalities at the
first earlier splits remain strict by the continuity
of the receiving directions, the open tests of §1.32.6
and positivity of the chosen combined components.
Memberships at the moving date are open as well. There
are finitely many requirements, so one open interval
works for the whole family. Its name sets have stayed
the same. This proves §1.33.1.

In particular every list meeting all these forests has
weight greater than $A$. The large contributions of
§1.33.10 belong to sums of available choices. We have
no lower bound on the fraction carried by the pairs
selected in the finite family.

Take a closed subinterval of positive length. The full
current tests hold throughout it, so §1.32.13 supplies
fixed cycles with allowance (42) for the selected outputs
at every release there.
The histories are on the forced side. Their existence
requires no assertion about how long the coast lasts.

We have made the names distinct throughout a history.
How much of the contribution can be carried by histories
that stay distinct **from one another**?

#### 1.33.13. Can the distinct choices carry the sum?

Allow as many positive pairs as we like at each current
output. If an input may be used only once in the whole
sum, we can require that **every** such choice carry less
than $\varepsilon Z$, for any $\varepsilon>0$. This is on
the very interval where the available pairs together
contribute more than $\alpha Z$, for any $0<\alpha<1$.

An edge $e$ is one current unordered split $p+q=k$ with
positive combined component. Its contribution $c_e$
includes the test against $|k|u_k$ in §1.32.10. Use
$$
                l_e=\max(|k|,|p|,|q|).
$$
Give each signed key two places, one as output and one as
input. The edge meets three places, the output $k$ and the
two different inputs $p,q$. Count the edge once however
many histories use it.

We will prove more. Prescribe $L>0$ and $A\ge0$. On a miss
there is a **fixed finite** set of edges on an open interval
such that the following holds throughout. Delete all edges
touching any list of names of weight at most $A(1+X)$.
For the remaining set $G$ we have
$$
 \begin{aligned}
                 \sum_{e\in G} c_e&>\alpha Z,\\
         L(1+X)l_e c_e&<P_v(G)
          :=\sum_{\substack{f\in G\\f\text{ meets }v}}c_f
       \quad(e\in G,\ v\text{ on }e).
 \end{aligned}                                                \tag{59}
$$
Thus each place still used meets more than $L(1+X)|v|$
edges. At an input each use is at a different output.
For example take $L=100$, $\alpha=0.99$ and $\varepsilon=0.01$.
More than $0.99Z$ remains, yet every edge carries less than
one hundredth of the remaining sum at **each** of its three
places. Using each input once gives less than $0.01Z$ in all.

We may keep the interval inside the one in §1.33.1. Each
edge in (59) has its output and both its inputs in $Q_d$.
The list of weight $A(1+X)$ may change with the date. Its
avoidance concerns just the three current keys. For earlier
histories §1.33.1 still uses the fixed allowance $A$.

#### 1.33.14. The two other keys determine the third

For a finite set $S$ of edges put
$$
       J_v^2=\sum_{\substack{e\in S\\e\text{ meets }v}}
                  l_e c_e^2,\qquad J_v\ge0 .
$$
At every attained date we have
$$
                    \sum_v J_v\le 6\sqrt{ZEY}.                \tag{60}
$$
We prove this even with $c_e$ replaced by $|k|y_k d_e$,
where $d_e$ is the sum of the lengths of the two ordered
terms and $y$ is any nonnegative array. Use
$Z(y)=\sum |k|^3 y_k^2$ in place of $Z$. No positivity
test on the split is then needed. Omit zero terms.

Put $z_k=|k|^3 y_k^2$, $a_p=x_p^2$ and $b_q=|q|^2x_q^2$.
By §1.33.9 one order has length at most
$\min(|k|,|q|)x_p x_q$. Since $l_e\le |k|+|q|$,
$$
                 l_e\min(|k|,|q|)^2\le 2|k||q|^2.
$$
Square the sum of the two bounds using
$(a+b)^2\le2(a^2+b^2)$. Thus
$$
             l_e (|k|y_k d_e)^2
                  \le 4 z_k(a_p b_q+b_p a_q).
$$
Sum over the two orders of each edge, once each.
This gives
$$
 \begin{aligned}
 A_k&=\sum_{p+q=k} a_p b_q,&
 J_{\rm out,k}&\le 2\sqrt{z_k A_k},\\
 B_p&=\sum_{k-q=p} z_k b_q,&
 J_{\rm in,p}&\le 2\sqrt{a_p B_p}+2\sqrt{b_p C_p},\\
 C_q&=\sum_{k-p=q} z_k a_p .
 \end{aligned}
$$
In each sum the two varying keys specify the order
uniquely. Extending to all pairs of those keys gives
$$
        \sum A_k\le EY,\qquad
        \sum B_p\le Z(y)Y,\qquad
        \sum C_q\le Z(y)E.
$$
Cauchy–Schwarz bounds the three resulting sums by
$2\sqrt{Z(y)EY}$ each. Take $y=x$ for (60).
Listing an order again with another history would
destroy the step where two keys determined the third.

#### 1.33.15. Paying at just one of the three places

Assign each edge of a selection to any one of its three
places. Suppose the edges assigned to each $v$ satisfy
$\sum 1/l_e\le U$. By Cauchy–Schwarz their contributions
sum to at most $\sqrt U J_v$. Thus by (60) the entire
selection contributes at most
$$
                         6\sqrt{UZEY}.                        \tag{61}
$$
This holds also for infinite selections by taking finite
parts. We can take $U=1$ if each input is used at most
once, even with no restriction on outputs.

How small is that on the interval of (57)? By (47) and
§1.32.10,
$$
      2\sqrt{ZEYD(1+X)}< F_R\le \sqrt{312}\sqrt Z\,Y .
$$
All of $E,Y,Z$ are positive there. Thus
$$
        ED(1+X)<78Y,\qquad
        \frac{EY}{Z}\le\frac{EX}{Y}<\frac{78}{D}.
$$
Given any fixed $U$ we can choose $D$ large enough to make
(61) less than $\varepsilon Z$. The estimate covers even
selections using outputs outside $R$.

Now consider an edge that accounts for too much of the
sum at **any** of its places. Erase it and charge it there.
As the sum left at a place decreases, another edge may
account for too much of what remains. A charge limit
imposed just at the start could be useless after many
erasures. We need a bound for all the erasures together.

#### 1.33.16. What one edge can account for

Fix a date and a finite set $S$ of edges. Put $T>0$.
While the current set $G$ has an edge $e$ meeting a place
$v$ with
$$
                         P_v(G)\le T l_e c_e ,
$$
erase $e$ and charge it to one such $v$. Start with $G=S$.

Let $b_v$ be the total contribution charged to $v$. Count
the charges there **backwards**. When we include $c_e$,
write $b$ for the amount already counted. All those later
charges were still present when we erased $e$. Thus
$$
 \begin{aligned}
       (b+c_e)^2-b^2&\le 2(b+c_e)c_e\\
                     &\le 2P_v(G)c_e\le 2T l_e c_e^2 ,
 \end{aligned}
$$
where $G$ is the set just before that erasure. It follows
that $b_v^2\le2T J_v^2$. By (60) **all** erasures together
cost at most
$$
                     \sum_v b_v\le6\sqrt{2TZEY}.              \tag{62}
$$
Every remaining edge satisfies the strict reverse inequality
at all three places. The order of erasure was arbitrary.

This also explains why a count of edges would miss part
of the conclusion. If one edge were carrying half the
sum at an input, we could erase it there with $T=2$,
however many other edges used that input.

#### 1.33.17. One set of pairs before any deletions

Choose $\alpha<\alpha_1<1$. Take $K$ so large that
$$
                K-4A>L,\qquad (1-4A/K)\alpha_1>\alpha.
$$
In §1.33.10 take $(1-\eta')\gamma>\alpha_1$. Increase $D$
in (57) to meet §1.33.15 and to have
$2(1-\eta')\sqrt D>6\sqrt{2K}$. We may do so before taking
the interval and the family of §1.33.12.

At a date there, positive eligible pairs at the outputs
of $R$ together contribute more than $(1-\eta')F_R$.
With $T=K(1+X)$, (57) therefore gives a finite set
contributing more than
$$
                     \alpha_1 Z+6\sqrt{2TZEY}.
$$
Use (62). The remaining set contributes more than
$\alpha_1 Z$ and each of its edges satisfies $T l_e c_e<P_v$
at each place it meets. These are finitely many strict
inequalities. Keep this same set on a smaller open interval
using continuity and openness of membership in $Q_d$.

Now take any allowed list. At a surviving place $v$ each
deleted incident edge has a forbidden key at another place.
For each forbidden name there are at most two signs and two
other places. Specifying these determines the edge. Since
$1/l_e$ is at most the reciprocal length of that key, the
sum of $1/l_e$ lost here is at most $4A(1+X)$. Thus we lose
at most $4A/K$ of $P_v$ and the second inequality of (59)
follows.

For the total, charge edges with a forbidden input to
their output, even if forbidden too. At each output they
cost at most $2A/K$ of its sum, since the partner is fixed
by one input. Count the rest at both inputs. At each input
the forbidden outputs likewise cost at most $2A/K$ of its
sum. Both the loss here and the sum before deletion count
each such edge twice. Thus the total loss is at most
$4A/K$ of the starting contribution, proving (59).

What if we follow (43) back from many rows at once?
How much of their heat-weighted receipts can we keep if
each input may serve just one output at a time, even
allowing that output to change with the date?

#### 1.33.18. Change the assignments at every date

Fix a receiving date $t$. At each $s<r<t$ select any
unordered splits and assign each to one of its three
places. At each place require
$$
                     \sum_{\text{assigned }e}1/l_e\le U(r).
$$
Make the selections measurable in date. The assignment
may change with the date. For example allow each input
to serve only one output at a time. Then we can take
$U=1$, since that input and its output fix its partner.

Let $d_k(r)$ sum the lengths $d_e$ of §1.33.14 for all
selected splits at $k$. Include both orders, even those
pointing the wrong way. At this date (61) with the
arbitrary array $y$ gives
$$
              \sum_k |k| y_k d_k
                       \le 6\sqrt{U Z(y) E Y}.
$$
First take finite selections. Use $y_k=d_k/|k|^2$ away
from zero, so that the left side equals $Z(y)$. Cancel
its square root if positive and exhaust the selection.
Thus
$$
                     \|d\|_{-1/2}^2\le 36 U E Y .
$$
Put $w=\mathcal H(0,d)$, beginning at $s$. This uses
exactly the heat factor in (43). Section 1.33.5 with
$\sigma=1/2$ gives
$$
                     \|w(t)\|_{1/2}^2
                           \le 36\int_s^t U E Y.              \tag{63}
$$
We assume the right side finite, with $U$ nonnegative
and measurable. This estimate permits a new choice of
the whole selection for each receiving date.

Can all the rows we need have such small receipts that
even the allowance in (63) would suffice?

#### 1.33.19. What the inputs themselves had to receive

Take the set $G$ remaining in (59) at $t$. Let $I$ be
its signed input keys, counted once each. Write
$x_I=x{\bf1}_I$, $X_I=\sum_{k\in I}|k|x_k^2$. Then
$$
     \alpha Z<\sum_{e\in G}c_e
        \le \sqrt Z\|x_I*x_I\|_{1/2}
        \le \sqrt{312}\sqrt Z\,\|x_I\|_1^2
        \le \sqrt{312 X_I}\,Z.
$$
Indeed at each output the selected lengths sum to at
most $|k|(x_I*x_I)_k$. Use Cauchy–Schwarz, (47), then
interpolation. Hence $X_I>\alpha^2/312$.

Every $k\in I$ passed (43) at $t$ in its test for $Q_d$.
Write $J_k(t)$ for that receipt. How much can the
selections of §1.33.18 supply to these rows together?
Even their absolute lengths at **all** dates give only
$$
 \frac{\sum_{k\in I}|k|x_k(t)w_k(t)}
      {\sum_{k\in I}|k|x_k(t)J_k(t)}
 \le \frac{\sqrt{X_I}\,\|w(t)\|_{1/2}}{\theta X_I}
 \le \frac{6\sqrt{312}}{\theta\alpha}
               \left(\int_s^t U E Y\right)^{1/2}.              \tag{64}
$$
Here $J_k(t)>\theta x_k(t)$. In particular we have allowed
a choice of different splits for the same input at every
earlier date, with no information carried between choices.

On a miss fix any $U$ with finite integral against $EY$
on the whole attained interval. This includes every
constant by §1.25.1. Start sufficiently late at an attained
$s$ to make the right side arbitrarily small for all
subsequent $t$. Now obtain (59) starting at this $s$.
Throughout its interval the same bound works after **any**
allowed deletion there.

We needed repeated use even to supply the inputs to the
current splits. Can we keep a large share of their receipts
while requiring each earlier split, at its own date, to
pass the local comparison in (59) at all three places?

### 1.34. How far to mark a return?

#### 1.34.1. Two inputs and two outputs

Draw a line for each split in (59). Join its shorter
signed input $p$ to its signed output $k$. On a tie
use the input recorded with $k$ in a fixed representative. Keep the
two roles separate even when the names agree. The ends
determine the other input $q=k-p$. No two lines have
the same ends.

How far must we go to come back by a different route?
Four edges suffice for the shortest possible circuit
in such a graph. Whether we have even one is another
question.

Take two distinct rows $p_1,p_2$ and two distinct columns
$k_1,k_2$. If all four edges occur, call them a **square**.
The partners $q_{ij}=k_j-p_i$ satisfy
$$
                 q_{11}+q_{22}=q_{12}+q_{21}.
$$
For any four entries put $[b]=b_{11}+b_{22}-b_{12}-b_{21}$.
Thus $[q]=0$. Now compare the rates of the products in
§1.24.5. The square has the even integer **mark**
$$
 d_\square=[|p|^2+|q|^2]=[|q|^2]=-2(p_1-p_2)\cdot(k_1-k_2).
$$
Indeed any term depending on just the row or just the
column cancels. Expand the square of the difference.

For example take
$$
 p_1=(0,1,0),\quad p_2=(0,2,0),\quad
 k_1=(5,0,0),\quad k_2=(5,1,0).
$$
The partners have squared lengths $26,25,29,26$ in row
order. The mark is $-2$. Here $q_{11}=q_{22}$ although
all four edges are distinct. We will realize these four
positive splits on three different unforced motions.

#### 1.34.2. Almost the whole sum in fours

Suppose the forced run misses the horizon. Fix the depth
and earlier start of §1.33.13. Prescribe $0<\alpha<1$,
$A\ge0$, an integer $D\ge0$ and $0<\varepsilon<1$.

Take $L$ sufficiently large in (59). Throughout its open
interval, after any allowed deletion, there are squares
sharing no edges, each with $|d_\square|>D$, whose union $C$
satisfies
$$
   \sum_{e\in C}c_e>(1-\varepsilon)S,\qquad
   S=\sum_{e\in G}c_e>\alpha Z.                              \tag{65}
$$
The fraction refers to the selected positive sum. For a
fixed list, wherever allowed on this interval, one choice
of squares works. If the list varies with the date, apply
the assertion at each date. We may start arbitrarily late
before the first miss. Increasing $D$ can change both the
interval and the graph.

To prove this remove four edges at a time, any square with
$|d_\square|>D$, until none remains. The rule uses only the labels.
Let $F=G\setminus C$. It suffices to prove
$$
  \sum_{e\in F}c_e
       \le C_D\big(L^{-1/2}+\alpha^{-1}L^{-1/4}\big)S
       \qquad (L\ge1).
$$
Here and below $C_D$ may change from line to line and
depends only on $D$. In estimating $F$ we keep the sums
$P_v(G)$ of (59) intact.

The four edges describe simultaneous uses of the rows.
There is no elapsed time around a square.

#### 1.34.3. How many outputs can two inputs share?

Use powers of two $1\le P\le r$. Restrict $F$ to any
subset with $|p|<2P$ and $|k|<2r$. Write $M$ for its
zero-one matrix, rows $p$ and columns $k$. We claim
$$
                  \|M\|_{2\to2}\le C_D(r^{3/2}+Pr).           \tag{66}
$$
Take two different rows $p,p'$ with a common column $k_0$.
Every common column $k$ satisfies
$$
                 |2(p-p')\cdot(k-k_0)|\le D.
$$
This is the mark bound for $k\ne k_0$ and holds also at
$k_0$. Write $p-p'=t n$ with $t$ a positive integer and
$n$ primitive. Thus $n\cdot k$ takes at most $2D+1$ integer
values. Put $m=\max_i|n_i|\le4P$. Permute coordinates so
$|n_3|=m$.

In a plane $n\cdot k=b$ the first two coordinates satisfy
one congruence modulo $m$. Since $\gcd(n_1,n_2,m)=1$,
the map $(a,c)\mapsto n_1a+n_2c$ is onto modulo $m$.
Each residue has $m$ preimages among the $m^2$ pairs.
The last coordinate is determined. Covering the first
two coordinates by squares of side $m$ gives at most
$$
                 C m(1+r/m)^2\le C' r^2/m
$$
columns in the plane, since $m\le4r$.

The divisor here belongs to the primitive direction.
For the two plane counts see §4.4.
Multiplying $n$ by a hundred would leave the plane through
zero unchanged.

#### 1.34.4. Add the common columns

For a fixed $p$ and primitive $n$ there are at most
$4P/m$ choices of $t$. Thus the off-diagonal entries
in a row of $MM^{\mathsf T}$ sum to at most
$$
 C_D r^2 P\sum_{0<|n|_\infty\le4P}|n|_\infty^{-2}
              \le C'_D r^2 P^2.
$$
Indeed the cube shell at $m$ has $(2m+1)^3-(2m-1)^3$
points, counting even the nonprimitive directions.
The diagonal costs at most $(4r+1)^3$. A symmetric
nonnegative matrix has quadratic form bounded above
by its maximum row sum times the squared norm. Use
$2a_i a_j\le a_i^2+a_j^2$ in the form. This proves (66).

Take the edges of $F$ with $r\le l_e<2r$. Here we can
use $P=r$ in (66). At each input and output place use
the square root of its sum $P_v(G)$ as a test vector.
The two squared norms are at most $2S$ and $S$ since each
split in $G$ has two inputs and one output. By (59)
$$
 L(1+X)r c_e\le \sqrt{P_{p}(G)}\sqrt{P_{k}(G)}
$$
with the respective roles understood. Sum by (66) to
get at most $C_D r^2 S$ on the right. Dividing and
summing the powers of two $r\le R$ now gives
$$
      \sum_{e\in F,\ l_e<2r_*}c_e
      \le C_D \frac{R S}{L(1+X)},                            \tag{67}
$$
where $r_*$ is the last power of two at most $R\ge1$.

#### 1.34.5. Keep the largest partners

For $r>R$ still use $r\le l_e<2r$. Put $x_j=|u_j|$,
$y_j=\sqrt{|j|}x_j$, $w_j=|j|^{3/2}x_j$. Their last
two squared norms are $X,Z$. Group the shorter inputs
by $P\le|p|<2P$ for powers of two $P\le r$. Write $a_P$
for the norm of $y$ on these rows. By §1.1.4
$$
 c_e\le |k|^2 x_k x_p x_q
     \le \frac{4}{r\sqrt P}\, y_p w_k w_q ,
$$
since $|p|\le|q|$, $|k|<2r$ and $|q|\ge r/2$.

If $P<\sqrt r$, sum $w_k w_q$ at fixed $p$. Each key
occurs at most once in either role, giving at most $Z$
by Cauchy–Schwarz. There are at most $(4P+1)^3$ rows.
Thus the contribution costs at most $C Z a_P P/r$.
Summing geometrically gives at most $C Z\sqrt{X/r}$.

For $P\ge\sqrt r$ put $T_P=Pr$. Among the finitely many
partners in this shell choose a set $H_P$ of at most
$T_P$ with largest sum $V_P=\sum_{q\in H_P}w_q$.
Every omitted partner has $w_q\le V_P/T_P$, by insertion
or replacement.

For each kept partner sum $y_p w_k$ at fixed $q$ to get
at most $a_P\sqrt Z$. For the omitted partners use
(66), now at most $C_D T_P$, on $y,w$. Either way the
sum of $y_p w_k w_q$ costs at most $C_D a_P\sqrt Z V_P$.

#### 1.34.6. Why there is no logarithm

Dividing the last estimate by $r\sqrt P=\sqrt r\sqrt{T_P}$
leaves us to bound
$$
  \sum_P a_P\frac{V_P}{\sqrt{T_P}}
    =\sum_q w_q\sum_{P:\,q\in H_P}\frac{a_P}{\sqrt{T_P}}.
$$
Taking Cauchy–Schwarz in $q$ costs $\sqrt Z$ times the
norm of the inner sum. In the square of that norm the
coefficient of the ordered product $a_P a_{P'}$ is
$$
  \frac{\#(H_P\cap H_{P'})}{\sqrt{T_P T_{P'}}}
  \le\sqrt{\frac{\min(P,P')}{\max(P,P')}}.
$$
For $P=2^i$, $P'=2^j$ this is $2^{-|i-j|/2}$. The row
sums are bounded by an absolute constant. As in §1.34.4
the squared norm is at most $C\sum_P a_P^2\le C X$.
There was no need to choose the sets nested.

Thus all shorter inputs at this $r$ cost at most
$C_D Z\sqrt{X/r}$. Summing over powers of two $r>R$
gives at most $C_D Z\sqrt{X/R}$. Choose
$$
                    R=\sqrt L(1+X).
$$
Together with (67) and $\alpha Z<S$ this gives
$C_D(L^{-1/2}+\alpha^{-1}L^{-1/4})S$ as required.
Choose $L$ to make the multiplier less than
$\varepsilon$. This proves (65) for every such packing.

We chose the cutoff at the date of the estimate. No
cutoff entered the choice of squares.

#### 1.34.7. Which rows have changed?

Take the shorter inputs to the squares of (65). Write $I$
for these signed keys, counted once each. This is a
subset of the inputs of §1.33.19. These keys
already carry a definite amount in the comparison of
§1.1.5. Indeed
$$
 c_e\le |k|^2 x_k x_p x_q
       \le \sqrt 2\,\frac{x_p}{|p|}w_k w_q
$$
since $|p|\le|q|$ and $|k|\le2|q|$. Sum again at fixed $p$.
By (65)
$$
       \sum_{p\in I}\frac{x_p}{|p|}
             > \frac{\alpha(1-\varepsilon)}{\sqrt 2}.
$$
Here $Z>0$ since there is a positive contribution.

Fix any earlier attained $s$ and $\delta>0$. Choose
a finite list of names leaving less than $\delta$ of
$W_{-1}(u(s))$ outside it. Choose $A$ large enough to
allow that list and start (59) later than $s$. Delete
the list. At every date $t$ on the resulting interval,
on the same shorter inputs,
$$
 \sum_{p\in I}\frac{|u_p(t)-u_p(s)|}{|p|}
       >\frac{\alpha(1-\varepsilon)}{\sqrt 2}-\delta .
$$
This follows by the reverse triangle inequality. We
can require the large marks and locate this much of
the change on their rows at the same time.

The rows can change when we ask for a later interval.
Nothing here requires one fixed row to keep changing by
a definite amount.

#### 1.34.8. What does the motion do with the mark?

Choose a date strictly before the end of an attained
arc. For four positive contributions as in §1.34.1,
form the ratio
$$
                   R_c=\frac{c_{11}c_{22}}{c_{12}c_{21}} .
$$
Each $c$ is real trilinear in the three coefficients
$u_p,u_q,u_k$. In each of the three places in turn
replace $u_j$ by $D_j=B_j(u,u)+g_j$ and add the three
results. Call the sum $J$. The row equations give
$$
        c'=-(|p|^2+|q|^2+|k|^2)c+J .
$$
Divide each equation by its own $c$. Subtract the
two diagonals. All terms indexed by the output alone
cancel and so do those indexed by the shorter input
alone. We obtain
$$
               (\log R_c)'=-d_\square+[J/c].                         \tag{68}
$$
Take right derivatives throughout. Positivity at the
date suffices by continuity. Each $J$ uses the full
motion, even when the four splits came from a deletion.
Interchanging the rows reverses the mark and inverts
the ratio. The test for stationarity stays the same.

If the ratio is stationary then the remaining terms must
supply exactly the integer $d_\square$. Does the fact that the
partners return to the same sum require this?

Keep the four labels of §1.34.1. We will keep even the
four initial contributions fixed and make the ratio
rise, have zero derivative or fall at the start.

#### 1.34.9. Three coasts through the same four readings

Prepare
$$
 u_{(0,1,0)}=u_{(0,2,0)}=i a\,e_x,\qquad
 u_{(5,j,0)}=b\,e_z\quad(-2\le j\le1)
$$
with $a,b>0$. Include the conjugate partners and no
other keys. The velocity has the form $(U(y),0,w(x,y))$.
Only $U\partial_x w$ survives in the advection and the
pressure is constant in space. Thus $U_t=U_{yy}$ and
$w_t+U\partial_x w=\Delta w$. By §1.7.2 each preparation
has a global unforced coast.

At preparation each of the four splits has
$c_{ij}/|k_j|=5ab^2$. Only the shear transports.
For the vertical row $(5,n,0)$ put $v_n=b$ on the four
indices and zero elsewhere. Its nonlinear term is vertical
with coefficient
$$
    s_n=5a(v_{n-1}+v_{n-2}-v_{n+1}-v_{n+2}).
$$
The shear receives zero. For input $(0,m,0)$ and
output $(5,n,0)$ we therefore get $J/c=(s_n+s_{n-m})/b$.
The output terms cancel. In order $-2,-1,0,1$ the values
$s_n/b$ are $-10a,-5a,5a,10a$. Thus $[J/c]=-5a$ and
(68) gives $2-5a$.

$$
\begin{array}{cc|ccc}
 a & b & c_{ij}/|k_j|\ \text{(each)} & d_\square & (\log R_c)'(0+) \\ \hline
 1/10 & 2 & 2 & -2 & 3/2 \\
 2/5 & 1 & 2 & -2 & 0 \\
 8/5 & 1/2 & 2 & -2 & -6
\end{array}
$$

The unscaled contributions are $10$ at $k_1$ and
$2\sqrt{26}$ at $k_2$ in all three preparations.
The middle reading asserts a zero derivative only
at preparation. With $5ab^2=2$ these rates fill exactly $(-\infty,2)$.
We changed the coefficients that produce the four
readings. Can we keep those too?

#### 1.34.10. Keep even the participating coefficients

In the middle preparation keep $a=2/5$ and $b=1$. Keep
both shear coefficients, both outputs and every partner
in §1.34.1. We can prescribe **any real** value of the
right derivative of $\log R_c$ at zero.

Add just
$$
          u_{(5,-3,0)}=\lambda e_z,\qquad
          u_{(-5,3,0)}=\lambda e_z,\qquad \lambda\in\mathbb R.
$$
The vertical addition still gives a global coast by
§1.7.2. The four contributions stay exactly as they
were. What has changed in the three partner equations?

Set $v_{-3}=\lambda$ in the formula for $s_n$.
Both $s_{-1}$ and $s_{-2}$ gain $5a\lambda$, while
$s_0$ is unchanged. The partner at $-1$ occurs **twice**
on the first diagonal. The other two occur once each
on the second. Hence
$$
        [J/c]=2s_{-1}-s_0-s_{-2}=-2+2\lambda,
         \qquad(\log R_c)'(0+)=2\lambda .                     \tag{69}
$$
Choose $\lambda$ to be half the desired rate. Reversing
its sign reverses the derivative while preserving the
length of **every** Fourier coefficient in the field.

A single square can therefore leave its rate entirely
undetermined even with all its own coefficients supplied.
The freedom here was in a different row of the same
equation. How many marks in (65) can the same rows
offset at once?


### 1.35. What can the remainder still change?

#### 1.35.1. Supply the rows in two instalments

In (69) we left the row at $(5,-3,0)$ out of the
question and found it in the answer. Include it. How far
could we have to go before we know even the sign?

At a date keep the part $h$ of the field through radius
$R$, including every key of a finite collection of positive
squares. Write $w$ for the remainder. Keep the force fixed.
For an array $d$ replace each of the three rows of $c_e$
in turn by its row of $d$, as in §1.34.8. Add the three
results, divide by $c_e$ and subtract diagonals. Do this
for every square. Call the resulting real linear map $L$.
All its coefficients are known from $h$.

How much do the right log rates change from their values
with $w$ set to zero? By (68) the answer is
$$
 \Psi_h(w)=L\big(B(h,w)+B(w,h)+B(w,w)\big).                 \tag{70}
$$
Heat acts on the rows already supplied. The same $w$
enters every component of (70).

Now give the next band $a$ and use $w$ for what is
still to come. The map $L$ stays the same. Expand to get
$$
             \Psi_h(a+w)=\Psi_h(a)+\Psi_{h+a}(w).
$$
The terms $B(a,w)$ and $B(w,a)$ have moved into the
second operation. Even if giving $a$ changes none of
the rates calculated so far, it may change what the
remaining rows can do. We will try this with just one
shear pair and one vertical pair in §1.35.5.

#### 1.35.2. How much room is left?

Take any two states $u,v$ agreeing through $R\ge1$ with
$Z(u),Z(v)\le D$, where $Z(u)=\sum |j|^3|u_j|^2$.
A completion throughout this argument is a state. We
have yet to ask which completions have a given past.

For $|j|<R$,
$$
 |B_j(u,u)-B_j(v,v)|\le
        \frac{2|j|D}{(R-|j|)^3}.                             \tag{71}
$$
In every term that can differ, one input exceeds $R$ in
length. Both therefore exceed $R-|j|$. For either state
the ordered term has length at most $|j|\,|u_p||u_{j-p}|$
by §1.33.9. Insert the weight $|p|^{3/2}$ on each factor
at its own key and apply Cauchy–Schwarz. Add the two
bounds. Hence for any fixed positive square the diameter
of the possible right log rates is $O(R^{-3})$. Apply $L$
to the difference on just its finitely many rows. The
constant here can depend on the very contributions we
divided by.

How close are the two states themselves? To compare
their unforced futures in §1.36.3 we will use
$$
                 W_{-1}(u-v)\le 18\sqrt D/R .                \tag{72}
$$
Put $n=\lfloor R\rfloor$. Beyond $R$ sum $|j|^{-5}$
inside and outside the cube $|j|_\infty\le n$. By
§1.13.7, keeping two inverse powers inside and four
outside gives
$$
 \sum_{|j|>R}|j|^{-5}\le 26n/R^3+26/(nR)\le78/R^2.
$$
Use Cauchy–Schwarz once for each state.

As the interval of possible answers shrinks, can the
question of the sign keep falling inside it?


#### 1.35.3. Can we do this away from the start?

Choose any date $T>0$. At $H_m=(0,m,0)$ put the
horizontal coefficient $i A_m e_x$ at time zero. Take a
rapidly decreasing real odd sequence with $A_1,A_2>0$
and infinitely many nonzero terms. For instance take a
positive multiple of $m2^{-m}$ for $m>0$. This shear coasts
by heat, with $A_m$ replaced by $a_m(t)=A_m e^{-m^2 t}$.

Add any vertical $H^5$ field on lines of keys
$K_j=(N,j,0)$, $N>2$ integral, and their negatives.
Use real vertical coefficients $v_j$ on a line. The
conjugacy condition determines the opposite line. It
imposes no relation between $v_j$ and $v_{-j}$ on this one.

By §1.7.2 the whole field has a global unforced motion.
Only the shear transports. Projection leaves the vertical
terms unchanged. On each line
$$
 \begin{aligned}
 v'_j&=-(N^2+j^2)v_j+D_j,\\
 D_j&=N\sum_{m>0}a_m(t)(v_{j-m}-v_{j+m}).
 \end{aligned}                                               \tag{73}
$$
The plus sign on the first term comes from $-iN$ times $i$.

On $[0,T]$ all rows are bounded by continuity in
$\|\cdot\|_3$. Thus the sum converges uniformly. At this
fixed $N$ the total of the absolute multipliers is bounded by
$$
  2N\sum_{m>0}|a_m(t)|\le B_*=2N\sum_{m>0}|A_m|<\infty .
$$
Use $\sigma(t)=B_*t$ in §1.7.6 on the difference of
two solutions starting together. This gives uniqueness
on the line even with infinitely many neighbours.
In particular real rows stay real and their evolution
is linear, whatever we put on the other lines.

#### 1.35.4. Specify a band at the far end

Start with $v_j(0)=0$ for $|j|>n$. We may take $n$ so
large that $d=n+\tfrac12>B_*$. As in §1.22.6 put the
exponent halfway between the last heat rate kept and
the first one left out. Set
$$
 y_j(t)=e^{(N^2+n^2+d)(t-T)}v_j(t),\qquad
 M=\sup_{j,\,0\le t\le T}|y_j(t)|,\quad
 U=\max_{|j|\le n}|v_j(T)|.
$$
The drive in the weighted equation is bounded by $B_*M$.
The coefficient of $y_j$ is at least $d$ in the band
and at most $-d$ outside. Integrate **backwards** from
$T$ inside and **forwards** from zero outside. Thus
$$
 |y_j(t)|\le
 \begin{cases}
 e^{-d(T-t)}U+(1-e^{-d(T-t)})B_*M/d & (|j|\le n),\\
 (1-e^{-dt})B_*M/d & (|j|>n).
 \end{cases}
$$
Hence $M\le\max(U,B_*M/d)$, so $M\le U$.

If the final band vanishes the entire launch was zero.
The linear map from the initial band to the final one is
square, hence onto. Match any prescribed values there.
The remaining rows at $T$ are bounded by $B_*U/d$.

Now take a sequence tending to zero at both ends. Match
its values on increasing bands. The bound just proved
and the vanishing tail give uniform approximation. The
initial polynomials may get very expensive. We have
bounded them only after multiplying by a weight that
at launch can be very small.


#### 1.35.5. The reading outside every band

Use $H_1,H_2$ and $K_0,K_g$ for any integer $g\ge1$.
At $T$ make the two outputs and all four partners have
the same vertical coefficient $b>0$. Before substituting
these values the contribution is
$$
             c_{m,j}=|K_j|N a_m v_j v_{j-m}.
$$
The shear and output factors cancel from the ratio.
By (68) and (73),
$$
 \begin{aligned}
 (\log R_c)'(T)&=2g+F(v)/b,\\
 F(v)&=D_{-1}+D_{g-2}-D_{g-1}-D_{-2}.
 \end{aligned}                                               \tag{74}
$$
Heat contributes $2g$, the negative of the mark $-2g$.
The term $F(v)/b$ comes from the shear transporting the
partners. When $g=1$ the row at $-1$ is counted twice.

Can $F$ be read from some finite band? Suppress the
date on $a$. In $F/N$ the coefficient of $v_{-2-m}$,
for $m>0$, is
$$
                 (a_{m+1}-a_m)-(a_{m+g+1}-a_{m+g}).
$$
Try the two instalments of §1.35.1. For this calculation
compare states at one date without asking for a past.
Keep only the pairs participating in the square. Choose
$m>g+2$ beyond every key length kept. Supply a shear pair
with $a_m\ne0$. The vertical indices lie between $-2$ and
$g$. A shift by $m$ misses them all, so this changes no
$D$ in (74). Yet the coefficient of $v_{-2-m}$ in $F/N$
goes from zero to $-a_m$.

Supply the still more distant vertical pair at $K_{-2-m}$.
By itself it too would leave the rate alone. Together the
two additions put $Na_m v_{-2-m}$ into $D_{-2}$ and change
the rate by $-Na_m v_{-2-m}/b$.

Restore the full shear at $T$. If these coefficients
eventually vanished, the first
differences of $a$ would eventually repeat with period
$g$. They tend to zero. They would therefore vanish on
a tail, and so would $a$ itself. Every nonzero shear
row survives to $T$. We chose infinitely many.

We can thus prescribe **any finite band and $F$ exactly**.
Indeed match the band. Choose an index outside it with
nonzero weight in $F$. Approximate the unit sequence
there by §1.35.4, keeping exact zeros throughout the
band. Since the weights are summable, some such launch
has nonzero reading. Add a multiple to correct $F$.

#### 1.35.6. Ask the next question inside the interval

Prescribe positive tolerances $\varepsilon_n$ tending to
zero as fast as we like and positive integers $g_n$. We
will give a family of global coasts indexed by **every**
sequence $\sigma_n\in[-1,1]$, $n\ge1$. Use one date
$T>0$ throughout.

Choose the shear and $\delta>0$ so that its $\|\cdot\|_5$
plus $2\delta$ is at most $1/30$. Reserve two vertical
launches at each stage, each of norm at most
$\delta 2^{-n}$ including its conjugates. Then every
resulting initial state has $G\ge1/2$ by §§1.1.3 and
1.1.4. By §1.1.2 we can take
$D=(2^{32}/30)^2$ as a common bound on $Z$ at all dates.

Use a new $N_n$ larger than two and all previous radii.
By §1.35.5 take a vertical launch $P$ giving ones on the
participating vertical rows and $F=-2g_n$. Scale by
$b_n>0$ to fit its allowance. The square now has rate zero.

Choose $R_n$ containing its keys and, on each earlier
line, a band as in §1.35.4 wide enough to contain both
of that line's launch polynomials. Increase it until
(71) and (70) give diameter less than $\varepsilon_n$
for the rate among **all** states agreeing through $R_n$
with $Z\le D$, under zero force. We can do this before
knowing the other coefficients. In (70) the map $L$ turns
changes in $B$ at the participating rows into a change
of rate. Those rows already fix every coefficient of $L$.

Now choose a second vertical launch $Q$ on this line
giving zeros through $R_n$ at $T$ and $F=1$. Take $h_n>0$
small enough for its allowance. Use
$$
                  b_n P+\sigma_n h_n Q .
$$
By (74) the rate is exactly $\sigma_n h_n/b_n$.

#### 1.35.7. Which choices have we made?

Keep $R_n$ fixed. On each earlier line its band at $T$
determines the launch by §1.35.4. This recovers the
earlier parameter since that line's $Q$ was nonzero.
The present $Q$ gives zero
through $R_n$. All later lines lie entirely outside.
So two members of the family agree through $R_n$ at
$T$ **if and only if** they agree on the first $n-1$
parameters. Within this family the rows through $R_n$
therefore fix the first $n-1$ rates and leave the $n$th
free to be negative, zero or positive.

The vertical launches sum in $H^5$. Add them to the
shear once, at zero. Apply §1.7.2 once to that state,
then uniqueness in (73) on each line. This gives the
whole sequence of answers on a single motion, without
any new choice at $T$.

Hold the earlier choices fixed and take $\sigma_n=1$
and $-1$. The two states at $T$ agree through $R_n$ and
both satisfy $Z\le D$. By the diameter bound in §1.35.6
their rates differ by $2h_n/b_n<\varepsilon_n$. We may
arrange $g_n\to\infty$. Thus the shear can offset the
heat term $2g_n$ in (74) to either side of equality in
an arbitrarily small interval. Each new question uses a
new square. For any fixed square with a nonzero rate,
(71) eventually settles its sign.

On a miss, (59) requires positive splits contributing
more than $\alpha Z$. Can our increasingly distant squares
carry that much at this one date?
Put $x_j=|u_j|$ and $w_j=|j|^{3/2}x_j$. For any positive
split with $|p|\le|q|$,
$$
 l_e c_e\le l_e |k|^2 x_p x_q x_k
            \le 2\sqrt2\, x_p w_q w_k.                     \tag{75}
$$
Use §1.1.4 and $l_e\le 2|q|$. Sum at fixed $p$ by
Cauchy–Schwarz. Even counting all distinct positive
splits with $l_e>N$ gives at most
$2\sqrt2\,W_0 Z/N$. Every split of square $n$ has
$l_e\ge N_n$, and $N_n\to\infty$. At this date the share
of $Z$ carried by all the remaining squares therefore
tends to zero. The next sign can escape every proposed radius.
Can the question of continuation do that too?


### 1.36. What can a finite part settle?

#### 1.36.1. Keep the damping in the comparison

For the same force and dates as in §1.3.18 we claim
$$
 |J(a)^{1/4}-J(b)^{1/4}|\le 2W_{-1}(a-b),\qquad
 J=T^f_{s,H}1,\ T^f_{s,H}G\ \text{or}\ G .                  \tag{76}
$$
Near a zero this gives a fourth power of the distance
as a bound on the other reading.

First take two attained arcs $V,U$ with the same force.
Reset the clock. Use $x,y,z,a$ as in §1.1.5, so
$a=W_0(V)$. Write $p,q$ for the fourth roots of the
discounts of $V,U$ from zero. Suppose throughout that
$x\le\eta<1$ with $\eta>0$. By §1.21.2 with initial
separation retained and $r=0$,
$$
 pxe^{-x/2}\le x(0)e^{-x(0)/2},\qquad px\le K:=e^{\eta/2}x(0).
$$
Set $P=p-q+px/2$. When $P\ge 2K/(1-\eta)$ we have
$p\ge q$. Put $b=W_0(U)$. As $b\le a+y$,
$$
 (p-q)'=-a^2(p-q)/4+(b^2-a^2)q/4
       \le -a^2(p-q)/4+(2ay+y^2)p/4.
$$
Retain the first term. Using §1.1.5 for $x$ gives
$$
 D^+P\le -a^2P/4+p(ay+y^2/2-z/2)
       \le -a^2P/4+a^2px/(2(1-\eta))\le0.
$$
For the middle step use $y^2\le xz\le\eta z$ and
$2(1-\eta)ay\le a^2 x+(1-\eta)^2z$.

#### 1.36.2. Where must the larger reading be positive?

We start below or at $2K/(1-\eta)$. On any interval
above it $P$ cannot increase by §1.1.5. Thus $p-q$
stays below or at this bound. Exchange the arcs to get
$$
              |p-q|\le\frac{2 e^{\eta/2}}{1-\eta}\,x(0).
$$

Take $J$ to be the attainment test or the discount for
attainment followed by a prescribed finite unforced
duration. Both are continuous by §§1.2.5 and 1.3.19.
Wherever positive they are discounts of actual arcs
with a common prescription. For the second test join
the unforced arc at $H$. Its equation gives the right
derivative there. The common force cancels even at the join.

On the segment from $b$ to $a$ write $j(t)$ for the
fourth root of the test, $0\le t\le1$, and put
$D=W_{-1}(a-b)$. Suppose $j(1)-j(0)>2D$. Choose a slope
$m$ strictly between $2D$ and this increase. Take $\eta$
so small that $2e^{\eta/2}D/(1-\eta)<m$.

Maximize $j(t)-mt$. At a maximum $t>0$ and $j(t)>0$.
Choose $r<t$ sufficiently close. Both arcs exist by
continuity of the test. The initial separation is
$(t-r)D$. Require $3(t-r)D<j(t)^4$ and
$(t-r)D\le\eta j(t)^4$. Use the arc at $t$
as reference. Its discount on every prefix is at least
$j(t)^4$. A first contact at $x=1/3$ would give
$j(t)^4\le 3(t-r)D$ by (1). Hence (1) applies throughout and
$x\le (t-r)D/j(t)^4\le\eta$. Consequently
$$
             m(t-r)\le j(t)-j(r)<m(t-r),
$$
a contradiction. Reverse the segment. We needed a pair
of attained arcs only next to the maximum.

#### 1.36.3. One radius for the whole coast

Take the infimum over the finite unforced durations in
§1.36.2. For the appended piece this gives $T^f_{s,H}G$
by §1.1.2, including zero if the forced endpoint is absent.
For an unforced run alone it gives $G$. Taking fourth
roots commutes with these infima. The common Lipschitz
bound passes to the infimum by applying each one-sided
inequality before taking it. This proves (76).

Now suppose the unforced coast from $a$ lasts forever.
Throughout it $G(S_t a)\ge G(a)>0$ and
$$
 Z(S_t a)\le\|S_t a\|_3^2\le
                  \|a\|_3^2/G(a)^{64}
$$
by §1.1.2. Take any common bound $D$ for $Z$ along it.
Choose $R\ge1$ so that
$$
                         R>36\sqrt D/G(a)^{1/4}.
$$
At **every** date, every state $v$ agreeing through
$R$ with $Z(v)\le D$ has
$$
             G(v)^{1/4}\ge G(a)^{1/4}-36\sqrt D/R>0
$$
by (72) and (76). No past was required of $v$. One radius settles the question for
all these states. Finding that radius from just the
rows inside it is a different matter.

What if the forced run from a state misses $H$? Let $v$
agree through $R$, with both third moments at most $D$.
If the run from $v$ reaches $H$ under the same force,
its discount is at most $(36\sqrt D/R)^4$. Only the
attainment test was used. We can ask how much action
this costs **before** asking what happens at switch-off.


### 1.37. How far away can the answer be?

#### 1.37.1. Keep almost the whole sum

Suppose the forced run misses $H$. Use the notation
of (59) and (65). We can keep both conclusions with
the following additions.

Fix $0<\alpha<1$ and a tolerance $\tau>0$. There is a
constant $T\ge2$ depending only on these and the data
of the run. **After** fixing $T$ we can prescribe any
minimum length $N\ge0$, starting prefix, depth, deletion
allowance and mark threshold as in §1.34.2. As there,
take $L$ sufficiently large for the desired share in (65).

Throughout the resulting open interval use any allowed
deletion. Write $G$ for the surviving graph and $S$ for
its current sum. For each of its squares put
$$
                 l=\max_{e\text{ in the square}}l_e,\qquad R=T l^2 .
$$
Every retained edge has $l_e>N$. The rows through $R$
contain **every key of the whole graph**, even before
the deletion. Complete them by any state $v$ satisfying
$$
                 \alpha Z(v)\le\sum_{e\in G}c_e(v)=S .        \tag{77}
$$
With the same force at this date the square's right log
rate differs from the actual one by less than $4\tau$.
Comparing any two such completions directly gives
diameter at most $4\tau$.

There is also a price for replacing the rest of the
motion. If the run from $v$ reaches $H$ under the
prescribed force then its action from here to $H$ is
at least $\log l$. The same assertions hold for a single
edge with $l=l_e$ and tolerance $\tau$ for its own log
rate. We require no previous history of $v$.

#### 1.37.2. Which lengths carry the sum?

Take $\alpha<\beta<\alpha_0<1$ and $0<\delta<7/10$ so small
that $\beta\le(1-10\delta/7)\alpha_0$. Start with (59)
for $\alpha_0$, empty deletion and local constant $10K$,
where $K$ can be as large as we need. At one interior
date call the graph $G_0$ and its sum $S_0>\alpha_0 Z$.
Bound $E=\sum x_j^2$ by $M$ uniformly from the data
as in §1.25.1. Recall $x_j,w_j$ from §1.35.7.

Allow four cuts, each costing at most $\delta S_0/4$.

First remove $l_e\le N$. At output $k$, (59) bounds
each $c_e$ by the original incident sum divided by
$10K l_e$. Sum $1/|p|$ over $0<|p|\le N$. This costs at
most $26N^2$ by §1.13.7. Sum over outputs. Take $K$ large.

Next remove $l_e\le a S_0^{2/7}$. For $l_e\le r$, sum
$r^2 x_p x_q x_k$ at fixed $p$ by Cauchy–Schwarz. This
costs at most $r^2 x_p E$. Also
$$
 \sum_{0<|p|\le r}x_p\le\sqrt{26r}\,r\sqrt E .
$$
Use §1.13.7 with $\lfloor r\rfloor$, or the empty sum
if $r<1$. Thus the second cut costs at most
$\sqrt{26}\,a^{7/2} M^{3/2}S_0$. Choose $a>0$ small.

For the third remove $l_e\ge b S_0^{4/7}$. Why twice
the exponent? The square of **any** surviving length
will then suffice, up to a fixed factor, to include
**all** the surviving keys.

#### 1.37.3. Leave an eighth on the shorter input

Write $r=b S_0^{4/7}$. For every edge of the third cut
we have $l_e\ge r$ and $l_e\ge |p|$ with $p$ the shorter
input. Use both in (75),
$$
 r^{7/8} c_e\le 2\sqrt2\,\frac{x_p}{|p|^{1/8}} w_q w_k .
$$
Sum first for fixed $p$. Neither $q$ nor $k$ can repeat
so the sum of $w_q w_k$ is at most $Z$. The remaining
sum is at most
$$
 \sum_p\frac{x_p}{|p|^{1/8}}
 \le \sqrt Z\left(\sum_{p\ne0}|p|^{-13/4}\right)^{1/2}
 \le \sqrt{Z C},\qquad C=26\sum_{m\ge1}m^{-5/4}.
$$
Count the cube shells as in §1.13.7. With no eighth to
spare this argument would ask us to sum $1/m$.

Since $r^{7/8}=b^{7/8}\sqrt{S_0}$ and $\alpha_0 Z<S_0$,
the third cut costs at most
$$
                    \frac{2\sqrt{2C}}{b^{7/8}\alpha_0^{3/2}}S_0 .
$$
Choose $b$ large. Thus far neither $a$ nor $b$ has
depended on the requested minimum length $N$.

Every remaining length is now between $a S_0^{2/7}$
and $b S_0^{4/7}$. Take $T\ge2$ with $T a^2\ge b$.
Any one edge's radius $T l_e^2$ reaches all remaining
keys. Can a tiny positive $c_e$ defeat the rate estimate
by the division in (68)?

#### 1.37.4. Pay for all the divisions together

Set
$$
 B_e=\frac{x_p x_q+x_p x_k+x_q x_k}{l_e^3}.
$$
For two states agreeing through $T l_e^2$ with
$Z\le 2S_0/\alpha$, (71) bounds the change in each of the
three nonlinear rows by $32 S_0/(\alpha T^3 l_e^5)$.
Indeed $T l_e^2-|j|\ge T l_e^2/2$ on these rows. In
each replacement in $J$ the output weight and the
derivative together cost at most $l_e^2$. Count both
orders. Thus
$$
                |\Delta J_e|\le \frac{64 S_0}{\alpha T^3} B_e .
$$
Remove every edge on which this upper bound is at least
$\tau c_e$. This is our fourth cut.

For **any** set of distinct splits,
$$
                         \sum_e B_e\le234 E.                 \tag{78}
$$
To see this fix two roles. Their keys $i,j$ determine
the edge. For $\lambda=|i|,\mu=|j|$ nonzero put
$$
 C_{ij}=\frac{\lambda}{\mu\max(\lambda,\mu)^3},\qquad
 \frac{2 x_i x_j}{l_e^3}\le x_i^2 C_{ij}+x_j^2 C_{ji}.
$$
At fixed $i$ sum over $j$ inside the cube of radius
$n=\lfloor\lambda\rfloor$ using $1/(\lambda\mu^2)$,
and outside using $\lambda/\mu^4$. By §1.13.7 the cost is
at most $26n/\lambda+26\lambda/n\le78$. Each pair of
roles costs $78 E$ in all. There are three.

The fourth cut therefore costs at most
$64\cdot234\, M S_0/(\alpha T^3\tau)$. Increase $T$
to bring this below its allowance.

#### 1.37.5. Put the comparison back in order

We lost at most $\delta S_0$. But the cuts may have
removed nearly every edge at some place $v$, leaving
one edge to collect almost all of what remains there.

Whenever a place still in use has at most a tenth of
its original sum $P_v(G_0)$, remove all the edges
still there. Stop when there is no such place. Each
place used for this purpose is used once. Write $U$
for the sum just after the four cuts and $V$ for the
sum when we stop. Every original edge incident at a
place used for removal is now missing. It can have
been counted in at most three original sums. Hence
$$
 10(U-V)\le3(S_0-V),\qquad S_0-V\le\tfrac{10}{7}\delta S_0 .
$$
We retain more than $\beta Z$. At every remaining
place more than a tenth of the original sum survives.
So the local comparison with $10K$ now gives the one
with $K$.

Choose $K$ large enough for the first cut and also for
$K-4A>L$ and $(1-4A/K)\beta>\alpha$. All choices can be
made before selecting the original interval. Keep the
repaired graph fixed. On a smaller open interval its
membership, positivity, local comparisons and total
bound persist as in §1.33.17. Keep its sum below
$2S_0$ and the strict tests of §1.37.4 in force, with
$S_0$ frozen and $B_e,c_e$ varying. These too are
finitely many strict conditions on continuous functions.

Only now allow the list to vary. Apply §1.33.17 and
then §1.34.2. This proves (59) and (65) with the
additional cuts, for every allowed list throughout
the interval.

#### 1.37.6. What has to be paid on the way out?

Take a date $t$ on this interval. At a surviving
edge use $l=l_e$. At a square use the largest of
its four lengths. Keep the coefficients through $T l^2$.
This fixes all the retained contributions. For the
actual motion and every completion satisfying (77),
$$
                         Z\le S/\alpha<2S_0/\alpha.
$$
Thus the fourth cut guarantees $|\Delta J_e|<\tau c_e$
at each edge under consideration. Both states in this
comparison may be completions,
since they use exactly the same $B_e$ and $c_e$ here.
The three heat rates in §1.34.8 are unchanged. Divide by
$c_e$ and for a square use (68).

The forced motion from $u(t)$ still misses $H$. An
arrival would join to the given prefix. For any
completion $v$ as above the fourth root of its
attainment test is therefore at most
$$
 2W_{-1}(u(t)-v)
 \le\frac{36\sqrt{2S_0/\alpha}}{T l^2}
 \le\frac{36\sqrt{2/\alpha}}{T a^{7/4}}\,l^{-1/4}.
$$
Use (76), (72) and $l\ge a S_0^{2/7}$. Enlarge $T$ in
advance so that the coefficient is at most one. If
$v$ reaches $H$ its discount is at most $1/l$.
Taking the negative logarithm gives the promised
price. No value of the missing velocity has entered.

In particular, **set every unsupplied row to zero**.
The resulting trigonometric polynomial passes (77),
since $Z$ can only decrease. So does any completion
in which no coefficient has grown in length. Even this finite
preparation must either miss $H$ or spend at least
$\log l$ in reaching it. We may require $l$ as large
as we please. The preparation and the date can change
when we do.


#### 1.37.7. A change of sign at a distance

Try another completion. Change the sign of **every**
coefficient beyond $r$. Which pairs can tell?

For any positive square, let $l$ bound all its key
lengths and take $r\ge l$. Denote the change of its
right log rate under this reversal by $d(r)$. All
coefficient lengths stay fixed. The contribution of an
ordered pair to $B_j$ at $|j|\le l$ changes sign exactly
when just one of its two inputs lies beyond $r$, unless
the term is zero. If the lengths are $m\le n$, then
$$
                 n-m\le |j|\le l.
$$
The two keys may point nearly opposite ways. Their
lengths have to be close. Only pairs with
$$
                    r-l<m\le r<n\le r+l
$$
enter $d(r)$. It is determined by the participating
rows and this finite band. In particular a gap of
width $l$ just beyond $r$ with no occupied row
makes $d(r)$ zero.

For example in (69) take $l=\sqrt{29}$, the length of
$(5,-2,0)$. For $l\le r<\sqrt{34}$ the only occupied pair
of opposite keys beyond $r$ is the one added at
$(5,-3,0)$ and its negative. We replace $\lambda$ by
$-\lambda$, so $d(r)=-4\lambda$. At $r=\sqrt{34}$ the
change vanishes.

Choose any finite set $C$ of radii at least $l$, spaced
at least $l$ apart. At every chosen radius reverse
everything beyond it. Two reversals restore the
original sign on rows beyond both.
Each pair sees **at most one** chosen radius in
$[m,n)$. Thus the total change is exactly
$$
                             \sum_{r\in C} d(r).               \tag{79}
$$
Indeed the changes add in each participating nonlinear
row. Apply the same linear map $L$ as in (70).

One set of reversals works simultaneously for every
square within the length bound. The outside rows
are part of a single state.

#### 1.37.8. Can the same allowance be spent at every gap?

Go back to a date and a graph in §1.37.1. Choose a
square and $l$ as there. Make the first reversal no
closer than $T l^2$. Every subset of the reversals in
(79) gives a completion passing (77). In fact each keeps
**every** coefficient length, hence the same $Z$.

Do one experiment with the radii where $d(r)\ge0$.
Do another with the rest. Take the first log rate
minus the second. By (79) the answer is
$$
                    \sum_{r\in C}|d(r)|<4\tau .              \tag{80}
$$
Why the strict bound? Compare the two completed fields
directly in §1.37.4. Both satisfy the bound on $Z$,
they agree through $T l^2$, and on every edge of the
square they have the same $B_e$ and $c_e$ as the
actual field. So the four divisions together cost less
than $4\tau$.

The allowance in (80) is for all those radii together.
The two subsets attaining the absolute sum may depend
on the square. An experiment for the whole graph must
use the same choices on shared rows.

There is a finite test for ruling out a change of
sign. Set the remainder to zero as in §1.37.6. Keep the
force fixed and calculate $[J/c]$ from this polynomial. If any two
completions satisfying (77) give opposite signs, then
$$
              |[J/c]_{\mathrm{polynomial}}-d_\square|<4\tau .
$$
Indeed compare the polynomial with the completion on
the other side of zero. Even with all those rows set
to zero the integer must already be offset this closely.

In §1.35.6 we could still ask the next question by
making the difference between the two answers small
enough. There the new questions carried a vanishing
share. Now take $l$ large enough for the whole graph.
Can **two** completions of the rows through $T l^2$
satisfy (77) and give opposite signs to the log rates
on squares carrying almost the whole sum in (65)?

### 1.38. Which choices have to recur?

#### 1.38.1. Move one place

In (70) one remainder has to serve all the rows.
Leave the question about opposite signs open. Which
differences must the field already have made room for
among the splits that carry the sum?

Take one output $k$. Write $p+q=k$, with $p$ the shorter
input, settling ties as in §1.34.1. Give me the last
binary digit of each coordinate of $p$. You have also
given me the last digit of each coordinate of $q$.
What about the next three?

For example if the first coordinate of $k$ is $6$ and
both inputs are odd in that coordinate, the two
quotients on division by $2$ must add to $2$. If both
are even they must add to $3$. In any base $b\ge2$,
write $p=bP+p_0$ and likewise for $q,k$, using remainders
from $0$ through $b-1$ even for negative coordinates. Then
$$
                 P+Q=K-\frac{p_0+q_0-k_0}{b}.
$$
We can move one place again. The carry goes with us.
We have made no assertion that the rows at $P,Q,K$
are occupied.

Group the shorter inputs at this output by their
remainders modulo $b^m$, starting at $m=0$. Each class
can have up to $b^3$ occupied children modulo $b^{m+1}$.
In binary, how often must there be **five**?

Why five? Four triples can all have the same parity
of their coordinate sum. Among five, every nonempty
choice of coordinates gives both parities on adding
the chosen digits. Each parity occurs just four times
among the eight triples.

#### 1.38.2. Count the paths that have few choices

Take any set $U$ of signed keys. It may be infinite.
Follow $p\in U$ through its successive classes. Count a
level if the class of $p$ has more than $b^s$ occupied
children, where $s=1$ or $2$. All keys in the class
get the count, whichever child they take.

Keep just the paths with at most $D$ counted levels.
Through depth $m$ they reach at most
$$
                      b^{sm+(3-s)D}
$$
different classes. To see this start at the root.
With at most $b^s$ children use the bound for depth
$m-1$ in each. With more children every path spends
one count. If $D=0$ none survive. Otherwise use the
bound for $m-1,D-1$ up to $b^3$ times. Either way we
have the claimed bound, starting with one class at
depth zero.

Take $r\ge1$. The first power $b^m>2r$ separates all
keys of length at most $r$. Each coordinate difference
has absolute value at most $2r$. Since $b^m\le2br$ the
number of kept keys in this ball is at most
$$
                  2^s b^{(3-s)D+s} r^s .
$$
The strict inequality matters. The keys $(1,0,0)$
and $(-1,0,0)$ have the same digits modulo two.

Prescribe a finite set $\mathcal B$ of bases. Even taking
the union of the kept paths over all the bases, the
number is at most $C_s r^s$, where
$$
             C_s=1+\sum_{b\in\mathcal B}2^s b^{(3-s)D+s}.
$$
We may use different failing bases at different keys.

#### 1.38.3. Turn the count into a share

Use (59). Take $F\subseteq G$ with at most $Cr^2$ shorter
inputs of length at most $r$ at each output, for all
$r>0$. The keys are nonzero and at a fixed output $p$
determines the edge. Split $S_F=\sum_{e\in F}c_e$ at
$|p|=R>0$ into $A$ below or at $R$ and $B$ above it.

At each output we have
$$
        \sum_{|p|\le R}\frac1{|p|}\le2CR,\qquad
        \sum_{|p|>R}\frac1{|p|^3}\le\frac{3C}R .
$$
Indeed write $1/a=1/R+\int_a^R r^{-2}\,dr$ in the first
sum and $1/a^3=\int_a^\infty 3r^{-4}\,dr$ in the second.
Insert the count under each integral.

Apply (59) at the output, keeping its **whole** sum
on the right. Since $l_e\ge|p|$,
$$
                         L(1+X)A\le2CR S .
$$
For the rest square the estimate of §1.34.7 and
use Cauchy. The input pair occurs only once, so
$$
 B^2\le 2\left(\sum_{|p|>R}\frac{w_k^2}{|p|^3}\right)
           \left(\sum_{|p|>R}|p|x_p^2 w_q^2\right)
      \le 2\,\frac{3C}R Z\cdot X Z .
$$
For $C,z>0$ take $R=(1+X)Cz^2$. We obtain
$$
             z S_F\le 2 S+\sqrt6\, Z
             \qquad(L\ge C^2 z^3).                          \tag{81}
$$
The cutoff moved with $X$. The requirement on $L$
stayed put.

#### 1.38.4. Which splits have company?

Choose any $J\subseteq G$. At each output take for $U$
the shorter inputs **in $J$ at that output**. An
edge of $J$ passes if, in every prescribed base $b$, its
path has more than $D$ levels with more than $b^2$
occupied children. Here $D$ is independent of the
threshold on $|d_\square|$ in (65).

How much can the other edges carry? They meet
the count in §1.38.3 with $C=C_2$. Given $\varepsilon>0$
take
$$
          z=(2+\sqrt6/\alpha)/\varepsilon,\qquad
          L\ge C_2^2 z^3 .
$$
By (81) and $S>\alpha Z$ they carry less than
$\varepsilon S$. **We can choose $J$ last.**

Suppose the forced run misses $H$. Keep the conclusions
of §1.37.1, increasing $L$ before taking the interval.
After any allowed deletion take the union of the
squares in (65) for $J$, with loss $\rho$ there. Edges
carrying more than $(1-\rho-\varepsilon)S$ now have
the required company within that union.

Include base two and take $\rho+\varepsilon<1$. Then there
is such an edge, with five occupied children as
often as prescribed along its path.
The levels may differ from edge to edge. The five
children need not carry comparable sums. Moving
one place in a key has used no time at all.

There is another move we can make. Use the shorter
input $p$ as an **output**. Look back at the pairs
that supplied it on this very motion. How much
of the branching survives that move?

#### 1.38.5. Use the shorter input only once

In §1.33.19 we needed the set of **all** inputs to
$G$. Now take any $F\subseteq G$. Write $I$ for just
its shorter inputs, counting each signed key once.
Then
$$
                 S_F^2\le52 X_I Z^2,\qquad
                 X_I=\sum_{p\in I}|p|x_p^2 .                 \tag{82}
$$
Why doesn't it matter how many outputs $p$ serves?
Put $y_j=\sqrt{|j|}x_j$. Go back one inequality in
§1.34.7 and use $|k|\le2|q|$ on just one of the four
powers of $|k|$ in the square. This gives
$$
       c_e^2\le |k|^4 x_k^2 x_p^2 x_q^2
           \le \frac{y_q^2}{|p|}\, 2 y_p^2 w_k^2 .
$$
Apply Cauchy to these two factors.

In the first sum hold $q$ fixed. Then $p$ determines
$k$, so the shorter keys are distinct. By the shell
count of (47)
$$
 \sum_{0<|p|\le |q|}\frac1{|p|}
   \le |q|\sum_{0<|p|\le |q|}\frac1{|p|^2}
   \le 26 |q|^2 .
$$
Multiplying by $y_q^2$ and summing gives at most $26 Z$.
In the second sum hold $p$ fixed. The outputs are
distinct, so the sum is at most $2 X_I Z$. This
proves (82).

Thus if we can limit the first moment on a set of
shorter inputs, we limit the sum carried by **all**
their uses. We shall do this by asking what those
rows received.

#### 1.38.6. Count at the earlier output

At an earlier date write $a+h=k$, $|a|\le|h|$. Select
any orders at each output. On a tie take the transported
input for $a$ in that order. Suppose the number of
distinct $a$ of length at most $R$ is at most $C R$
at each $k$, for all $R\ge1$. Put $d_k$ equal to the
sum of the lengths of the selected terms there.

At $k\ne0$ let $l=\max(1,|k|/2)$. Then $|h|\ge l$.
The number of selected orders with $|h|\le R$ is at
most $2 C R$, since $a$ determines its partner. Hence
$$
        \sum_{\mathrm{selected}}\frac1{|h|^2}
                 \le\int_l^\infty \frac{4 C R}{R^3}\,dR
                 \le\frac{8C}{|k|}.
$$
Each term has length at most $|k|x_a x_h$ by §1.33.9.
Use Cauchy with $1/|h|$ and $|h|x_a x_h$. In the
second sum each pair $(a,h)$ occurs at most twice
across **all** outputs, since it fixes $k$. Thus
$$
        \sum_{k\ne0}\frac{d_k^2}{|k|}
               \le 8 C\cdot 2 E Y .
$$
Take finite parts first, then exhaust the orders.
As in (63) allow the selections and $C$ to vary
measurably with the earlier date $v$. Write $W_k$
for the heat integral of $d_k$ from $s$ to $t$. Then
$$
             \sum_k |k| W_k^2\le16\int_s^t C E Y.           \tag{83}
$$
There is no restriction on how many outputs one
earlier input may serve. The count starts over at
each output.

#### 1.38.7. Let each row choose for itself

Fix $0<\theta<1$, a positive depth in §1.33.2 and
$\delta>0$. Back at $t$, take $F$ to be the edges
of $G$ whose shorter input $p$ can get
$$
                         W_p\ge\delta J_p(t)
$$
by **some** selection of §1.38.6 with the given $C$.
Use the receipt in the last test for $p$ in (43).

Perhaps no two inputs would choose the same
selection. For each distinct $p$ take one that works
for it. Keep just its orders at output $p$. Put
these choices together and take nothing at any other
output. The count holds at each output and the dates
of selection of each order remain measurable. We
have kept each $W_p$ exactly.

Since $J_p(t)>\theta x_p(t)$, applying (82) and (83)
to this one selection gives
$$
 \begin{aligned}
       (\delta\theta)^2 X_I
           &\le \sum_{p\in I}|p|W_p^2,\\
       (\delta\theta S_F)^2
           &\le 52\cdot16\,Z^2\int_s^t C E Y.
 \end{aligned}                                                \tag{84}
$$
In particular $S_F<\varepsilon S$ if
$$
          52\cdot16\int_s^t C E Y
                     \le(\delta\theta\varepsilon\alpha)^2 .
$$
Indeed $S>\alpha Z$. With constant $C$ we can arrange
this on a miss by starting sufficiently late as in
§1.33.19.

Outside $F$ **every** selection with this count
contributes less in absolute lengths than $\delta J_p(t)$.
We can choose what to test there after seeing the
motion right up to $t$.

#### 1.38.8. Put back the signs

Take $C=C_1$ from §1.38.2. At an input $p$ outside
the exception in §1.38.7 go back to the dates $v$
accepted by (43). Among the eligible pairs at output
$p$ keep those with positive **combined** component
along $u_p(t)/x_p(t)$. Include both orders. Use the
shorter inputs of just these orders at $v$ for $U$
in §1.38.2.

Test each order in this set. Does the path of its
shorter key have more than $D$ levels with more than
$b$ occupied children in every prescribed base $b$?
Select the orders that fail. They meet the linear
count with $C_1$. They also meet the measurability
requirement. For each key the tests of §1.32.6 and
of strict positivity are measurable. Occupancy of a
specified child is a countable union of these tests.
Counting children at a given level is finite and
there are only countably many levels.

Discard a pair only if **both** orders fail. On a
tie one may pass and the other fail. In that case
keep the pair whole. Let $V_p$ be the heat integral
of the signed components of the pairs still in hand,
in the same direction and at the same dates. Then
$$
                    V_p>(1-\eta-\delta)J_p(t).               \tag{85}
$$
Indeed by (41) the eligible component on an accepted
date is at least $(1-\eta)\beta$. Omitting nonpositive
pairs can only raise it. The discarded positive pairs
cost at most the integral of the absolute lengths of
the failing orders, less than $\delta J_p(t)$ by §1.38.7.

Thus we can keep almost the full receipt in its
original direction. In binary the earlier count
requires **three** occupied children. We have yet
to put this together with the five at the current
output.

#### 1.38.9. Which choices can we make together?

Suppose the forced run misses $H$. Keep §1.37.1 with
$0<\alpha<1$ and rate tolerance $\tau>0$. When fixing
$T$ we can also fix $\eta_0>0$ so that any $0<\eta<\eta_0$
will do in (43). Indeed take $\eta_0=1-\alpha_0$ in
§1.37.2. For the initial graph of share $\alpha_0$ in
§1.33.17 use
$$
                  \alpha_0<\alpha_1<(1-\eta)\gamma<1-\eta .
$$
Use (57) with this $\gamma$ and the prescribed $\eta$,
starting at exactly the chosen attained date $s$.
Use the eligible splits directly, as we need no
earlier avoidance list for (59). The rest of the
argument of §1.37.2 is unchanged.

Fix the bases, $D$ and $\varepsilon>0$ as in §1.38.4.
Take any positive depth, $M\ge0$, $0<\theta<1$ and
$0<\delta<1-\eta$. Given any attained prefix, take
$s$ at least that late and late enough for (84) with
$C=C_1$. Take $L$ large enough for §1.38.4 and (65)
with loss $\rho$. We obtain one graph on one open interval.

At any date there make any allowed deletion and
take any maximal packing as in (65). From its union
omit the exception of §1.38.7. Call the rest $J$.
Every shorter input in $J$ satisfies (85). Apply
§1.38.4 **inside this $J$**. The edges that pass
carry more than
$$
                         (1-\rho-2\varepsilon)S.              \tag{86}
$$
Include base two and take $\rho+2\varepsilon<1$. At a
counted level of a passing edge all five choices have
earlier receipts satisfying (85). The five receipts
may use different dates.

#### 1.38.10. What would it cost to keep five?

Ask for more than $b^2$ children also at the earlier
outputs. The failing paths now give a quadratic count
$C_2 R^2$. We can still run §1.38.6.

Omit zero inputs, which contribute nothing. By
§1.38.3 the distinct shorter inputs with $|a|\le R$
have $\sum 1/|a|\le 2 C_2 R$. Thus in the two factors
of Cauchy's inequality use
$$
               \frac1{\sqrt{|a|}\,|h|},\qquad
               \sqrt{|a|}\,|h|x_a x_h .
$$
Include the same factor $|k|$ as before. The first
sum of squares is bounded by $16 C_2/|k|$. The
second, over all outputs, is bounded by $2 X Y$.
So in place of (83) we have
$$
                   \sum_k |k| W_k^2
                          \le 32 C_2\int_s^t X Y .
$$
The argument of §§1.38.7–9 now gives (85) and (86)
with the stronger earlier test whenever
$$
          52\cdot32 C_2\int_s^t X Y
                   \le(\delta\theta\varepsilon\alpha)^2 .    \tag{87}
$$
At any receiving date in the interval, failure of
this stronger conclusion forces a **lower** bound
on the integral in (87). The family $J$ in the
stronger conclusion can differ from the first one.

The integral is finite between attained dates.
The bound on $\int E Y$ used to choose a late start
in §1.38.9 gives us no such uniform estimate here.

Go back to the three choices. How much of the
argument needed the integration in the first place?

#### 1.38.11. Stop before adding the outputs

In §1.38.9 we could take $M=0$. What if we can
choose $M$ after choosing the bases and the number
of levels?

Go back to §1.38.6. Stop at output $k\ne0$.
We have a much better description of the second
sum of squares at **this** output. Recall $I_k$
from (31). At either order of the split $a+h=k$
use the bound
$$
       |h|^2 x_a^2 x_h^2\le (|a|^2+|h|^2)x_a^2 x_h^2 .
$$
Over the full ordered sum the right hand side gives
$2 I_k$. The first sum of squares cost at most
$8C/|k|$. Thus
$$
                     d_k^2\le16 C |k| I_k .                   \tag{88}
$$
We have seen exactly this product before. It is in
the test (41) at the very date and row in question.

Take $C=C_1$. Choose $0<\delta<1-\eta$ and take
$$
                      M\ge4\sqrt{C_1}/\delta .
$$
At **every** passing date we have $d_k<\delta\beta$
for any selection meeting the linear count. Use
the failing orders of §1.38.8. At this one date the
remaining positive pairs together contribute more
than
$$
                        (1-\eta-\delta)\beta .                \tag{89}
$$
This works at any stage, with whatever two sets of
keys that stage uses for eligibility.

In particular on integrating at the last stage we
have $V_k\ge(1-\eta-\delta)J_k(t)$ at every marked
row. For this estimate $s$ can be any attained start.

#### 1.38.12. Is the next choice available?

Return to §1.33.2. Start with a key in $Q_{d+1,j+1}(t)$,
where $j+1\le m(k)$. Its test (43) gave a strictly
positive receipt since $\theta>0$ and $x_k(t)>0$.
Take **any** passing date $s<v<t$. By (89) there is
a positive pair with a shorter key passing the
residue test in every prescribed base.

What about its company? We counted the children
among all the eligible positive pairs at $v$. We
need to be able to go on from the other pairs too.

Take any one of them. We have at least one of the
following ways to proceed.

* Both inputs belong to $Q_d(v)$. Go on from both,
  starting each at its own last stage.
* An input $a$ belongs to $Q_{d+1,j}(v)$. Go on from
  it at stage $\min(j,m(a))$. This can be the longer
  input even when it was the shorter one whose digits
  we counted.

In the first case depth decreases. In the second
case depth stays put and stage decreases. At stage
one a relay is impossible since stage zero is empty.
At depth zero the key is occupied.

Induction first on depth and then on stage proves
that **every** one of these alternatives can go on,
with (89) available afresh at every positive depth.
All use the original motion. No estimate here
requires the names along the way to be new.

We have used two senses of choice. A split can
require us to go on from both inputs. Can we also
choose between two genuinely different splits at
each move?

#### 1.38.13. Two different splits at the same date

Choose one of the bases. Take a pair given by (89)
and an order of it passing the test. Let $p$ be its
shorter key. At **any** of its counted levels $m$
there are at least three occupied children.

Be careful. If two inputs have equal length, each
can serve as the shorter key. The two orders of a
single pair can account for two different children.
For instance $(1,0,0)$ and $(0,1,0)$ add to $(1,1,0)$
and give different triples at the first binary place.

Set aside both residues of the chosen pair modulo
$b^{m+1}$. There is still a child available. It gives
another eligible positive split whose shorter key
$a$ satisfies
$$
  a\equiv p\pmod{b^m},\qquad
  a\bmod b^{m+1}\notin
    \{p\bmod b^{m+1},(k-p)\bmod b^{m+1}\}.
$$
In fact **either** input of one pair differs at
this resolution from **either** input of the other.
Subtract from $k$ to check it. So even a relay that
takes the longer input cannot lose the distinction
on that move.

Make either choice. The second pair need not itself
have passed the residue test. Section 1.38.12 gives
the next move from it just the same.

Starting at depth $d$, repeat for $d$ moves. Indeed
either choice leaves at least $d-1$ depth, on both
sides when both are required. Induct on the number
of moves still requested. We may take either answer
to each successive binary question. Both answers at
a given question use the same earlier date. The
next questions can use different dates and different
digit positions.

#### 1.38.14. Set the thresholds before the depth

Suppose the forced run misses $H$. Use $\alpha,\tau,T$
and $\eta_0$ as in §1.38.9. Prescribe the bases, the
number of levels $D$ and losses $0<\varepsilon,\delta<1$.
Fix the lower bounds on $L$ in §1.38.4 and on $M$
in §1.38.11. **Now** choose the positive depth $d$,
an attained start $s$ and $0<\eta<\eta_0$ with
$\eta+\delta<1$. Keep the other choices of §1.37.1,
including the lower bound on $L$ for (65).

Start the marks at exactly $s$. On the resulting
open interval retain all the conclusions of §1.37.1.
Throughout it, after any allowed deletion, take any
maximal packing in (65) with loss $\rho$. Use its
whole union for $J$ in §1.38.4. The edges passing
the current test carry more than
$$
                          (1-\rho-\varepsilon)S .             \tag{90}
$$
Indeed every key of every edge already belongs to
$Q_d$ by (59). We paid nothing from the current sum
for (89) or for the renewal of the choice.

Include base two and choose $\rho+\varepsilon<1$. Since
$S>0$, take a passing edge in (90) and any of its
counted binary levels. Each of the five occupied
children supplies a shorter key from which we can
choose between different splits for the next $d$
moves. The edges supplying those keys need not
themselves pass the current test.

The same $M$ works all the way back. Increasing $d$
may change the interval, graph and starting key.

What carries a share in (89) is the **sum** over
pairs whose shorter keys have company. Group the
eligible positive pairs at a passing date by their
two residues, unordered. At a counted level we can
separate two groups by moving one place. Can we
renew the choice with each group carrying at least
a fixed fraction of $\beta$, independent of the
requested depth?

### 1.39. What can we do with a limiting velocity?

#### 1.39.1. Find the first missing date

In §1.38.14 the interval may change every time we ask
for another level. Suppose we could give **every row**
its exact value at the end of the motion. Which of our
questions would that settle?

First find the end meant here. Prescribe the projected
force $g$ continuous in $H^5$ on $[0,H]$ and the initial
state at zero. Suppose the run misses $H$. Take
$$
 T=\sup\{t\in[0,H]:\text{an arc reaches }t\}.
$$
Zero belongs to this set. If an arc reached $T$, we
would have $T<H$ by the miss. The local construction
of §1.3.6 through §1.3.9 would then give another
attained date above $T$. Hence $0<T\le H$ and the
run misses $T$.

Every $0\le t<T$ belongs to the set by restriction
from some later member. At each such $t$ take the
endpoint of any arc reaching it. Uniqueness (§1.3.5)
makes these choices agree with **one** motion on
$[0,T)$. In particular, on every closed prefix they
agree with an arc there. Restriction also rules out
every later endpoint, even with the force prescribed
farther.

We can now work more generally. Take $s<T$ and a
motion $u$ on $[s,T)$ giving an arc on every closed
prefix, with $g$ prescribed through $T$ as above.
Say it **joins** at $T$ if an arc on $[s,T]$ agrees
with it throughout $[s,T)$. Allow either answer.
For the first missing date we have just proved the
answer is no.

No velocity at $T$ has entered this construction.
The question about switching off at $T$ still
requires attainment there.

#### 1.39.2. Supply every row

Use §1.25.1 with $T$ in place of $H$. Write
$E(t)=\|u(t)\|_0^2$ and $Y(t)=\|u(t)\|_1^2$. We have
$$
 E(t)+\int_s^t Y\le M,\qquad s\le t<T .
$$
Fix $k$. In the nonlinear term the derivative costs
$|k|$ by §1.27.6, even on pairs of very long inputs.
Cauchy–Schwarz gives
$$
 |B_k(u,u)|\le |k|\sum_p |u_p|\,|u_{k-p}|
 \le |k| E .
$$
The right derivative of $u_k$ therefore has length at
most
$$
 C_k=|k|^2\sqrt M+|k|M+\max_{[s,T]} |g_k| .
$$
Apply the right derivative bound on each closed
prefix. The row is Lipschitz with constant $C_k$ on
the whole half-open interval. Completeness gives
one array $a$ with
$$
                  |u_k(t)-a_k|\le C_k(T-t) .                 \tag{91}
$$
Zero mean, conjugacy and $k\cdot a_k=0$ pass to the
limit. For any finite set $F$ of keys we have
$\sum_{k\in F}|a_k|^2\le M$. Hence $a$ is a velocity
in $L^2$. Call it the **trace**. Any join has
precisely these rows at $T$.

In fact $u(t)$ tends weakly to $a$ in $L^2$. Pair
with any fixed square-summable array $w$, using the
real part of the inner product. On $F$ use (91).
Off $F$ the error in the pairing is at most
$2\sqrt M\,\|w_{F^c}\|_0$. Choose $F$ first.

This last instruction matters. In (91) the constants
grow with the key. A different key at each date
does not come with the same estimate.

#### 1.39.3. What can a squared distance add?

The energy balance on the prefixes gives a limit
$$
 E_*=\lim_{t\uparrow T}E(t)
 = E(s)+2\int_s^T (u,g)_0-2\int_s^T Y .
$$
Indeed the second integral on the right is bounded
by §1.39.2 and the first integrand is bounded by
$\sqrt M\|g\|_0$. Values assigned at $T$ make no
difference to the integrals. Taking finite sums as
before gives $D=E_*-\|a\|_0^2\ge0$.

For any fixed $w\in L^2$, expand the square and use
weak convergence in the cross term. We get
$$
 R(w)=\lim_{t\uparrow T}\|u(t)-w\|_0^2
                =D+\|a-w\|_0^2 .                              \tag{92}
$$
Every squared distance has the same addition $D$.
Two runs agree on all these questions exactly when
their traces and limiting energies agree. For **a
given pair** it suffices to try their two traces.[^trace_price]
Indeed if these are $a,b$, equality at $a$ and $b$
requires
$$
 D_a=D_b+\|a-b\|_0^2,\qquad D_b=D_a+\|a-b\|_0^2 .
$$

[^trace_price]: The differences are $D_a-D_b\pm\|a-b\|_0^2$. The larger absolute difference is $|D_a-D_b|+\|a-b\|_0^2$. For these two candidates and just these two questions, halve it for the best shared error with a free real reply per question (§1.6.2). What if the reply must be one of the two readings? Find both defects again in §1.42.4. In §1.5.1 how far does each table fall from its peak at the other table’s cancelling kick? Must the drops agree? [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#trace_price)

Put $e_F(t)=\sum_{k\notin F}|u_k(t)|^2$. Subtract
the finite sum on $F$ from $E(t)$. We find
$$
 \lim_{F\uparrow}\lim_{t\uparrow T}e_F(t)=D,\qquad
 \lim_{t\uparrow T}\lim_{F\uparrow}e_F(t)=0 ,
$$
where $F$ increases through finite sets. Thus strong
$L^2$ convergence, by (92) at $a$, amounts to $D=0$.
Equivalently, for each $\varepsilon>0$ some fixed $F$
leaves $e_F<\varepsilon$ arbitrarily late. Indeed the
time limit for that $F$ is $D+\sum_{k\notin F}|a_k|^2$.

A join gives $D=0$. We have yet to infer a join from
any of these unweighted comparisons.

#### 1.39.4. Name the state and try to join

Supply a state $b$ in the sense of §1.1.1. Here is
an exact test for joining with endpoint $b$.
$$
 \begin{gathered}
 b_k=a_k\quad\text{for every }k,\\
 \exists K\quad\forall r<T\quad\exists t\in[s,T)
       \quad r<t,\qquad \|u(t)\|_3\le K .                       \tag{93}
 \end{gathered}
$$
A join gives the first line by (91) and a bound
everywhere in the second by continuity on $[s,T]$.

Conversely, the second line alone gives a join.
At every date meeting that bound, §1.3.6 through
§1.3.9 give the same positive length $\delta$ of
local continuation, shortened if necessary to end
at $T$. Take just **one** such date after $T-\delta$.
Glue the new piece there. Uniqueness gives agreement
with the old motion on every closed prefix, even
after the chosen date. The first line now identifies
the endpoint.[^join_endpoint]

[^join_endpoint]: Try arriving by §1.3.18. Any full arc from the same start under the same force agrees with this motion by uniqueness on every closed prefix. Hence attainment is exactly joining. The recurring bound supplies the arc. Can the work test in §1.42.17 replace it? What would be missing with just $D=0$ in §1.39.3? [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#join_endpoint)

Consequently on failure to join, for every fixed finite $F$,
$$
 \lim_{t\uparrow T}\sum_{k\notin F}|k|^6 |u_k(t)|^2
                  =+\infty .                                  \tag{94}
$$
Indeed failure of the second line forces the full
norm past each bound at **all** sufficiently late
dates. The part on $F$ costs at most
$M\sum_{k\in F}|k|^6$. At each such late date a
finite set outside $F$ witnesses the excess over a
prescribed threshold. No one fixed finite set can
witness every threshold.

If $a$ itself is a state we may start a local arc
from it with the force prescribed farther. Whether
the first line in (93) can then hold without the
second remains open here.

#### 1.39.5. What does the head do to the tail?

The continued fractions $[0;2]$ and $[0;1,1]$ both
give $1/2$. Append the same digit 2. Now they give
$2/5$ and $3/5$. Put the tail back in the calculation
**before** asking whether the heads agree.

Use the [continued-fraction rule for Minkowski's question
mark](https://github.com/Protonk/landfall/blob/0ae637a90ae33828bc557e74b4085e2343cd1427/CHANGE-EVALUATION.md).
In this coordinate a digit $d$ acts on a tail $x$ by
$(2-x)/2^d$. Indeed in the alternating sum with
successive terms $\pm 2^{1-(d_1+\cdots+d_j)}$, prefixing
$d$ contributes $2^{1-d}$ and multiplies every old
term by $-2^{-d}$. The two heads act by
$$
             \tfrac12-\tfrac14 x,\qquad
             \tfrac12+\tfrac14 x .
$$
The empty tail gives zero as input to both. Appending
2 supplies $x=1/2$ and gives $3/8$ and $5/8$.

Keep just the arithmetic of the **first** operation.
Put a vector $z$ of norm at most one in place of the
unit in its constant term. Use $y\mapsto z/2-y/4$,
with the first operation outermost. After $n$ places
the action is
$$
 \begin{aligned}
 A_n(y)&=P_n+(-1/4)^n y,\\
 P_n&=\tfrac12\sum_{j<n}(-1/4)^j z_j .
 \end{aligned}                                                \tag{95}
$$
Indeed $A_{n+1}(y)=A_n(z_n/2-y/4)$. The $P_n$ tend
in the Hilbert space to one vector $P$. Every
completion after $n$ places lies within
$(2/3)4^{-n}$ of $P_n$ by the geometric sum.

We are free to form this comparison. We have assumed
no continued-fraction digits in the fluid. Can we fill
every place from the same motion so that **every finite
head** gives zero in the limit, yet the one completed
sum gives arbitrarily large answers of both signs?

#### 1.39.6. Put both derivatives on the fixed partner

Return to §1.39.1. Write $X(t)=-\Delta u(t)$, with
length and real inner product in $L^2$. When $X(t)$
is nonzero put $v(t)=X(t)/\|X(t)\|_0$, and otherwise
put $v(t)=0$.

First,
$$
 u\text{ joins at }T\quad\Longleftrightarrow\quad
                  \sup_{s\le t<T}\|X(t)\|_0<\infty .           \tag{96}
$$
A join gives continuity of $X$ through $T$. Conversely
a bound $B$ on $\|X(t)\|_0=\|u(t)\|_2$ gives
$W_0(u(t))\le8B$ by §1.1.4. Every prefix discount is
at least $\exp(-(T-s)(8B)^2)$. Now §1.3.15 bounds
$\|u(t)\|_3$ throughout and (93) gives a join at the
state supplied by continuation. Thus if the motion
fails to join, $\|X(t)\|_0$ is unbounded after **any**
cut short of $T$, by continuity on closed prefixes.

What if we compare $X(t)$ with a fixed $w$ in $H^2$?
Move the factor $|k|^2$ to the other side of the
inner product and use §1.39.2. We obtain
$$
 (X(t),w)_0=(u(t),-\Delta w)_0
                  \longrightarrow (a,-\Delta w)_0 .           \tag{97}
$$
In particular at any attained $r<T$, $v(r)$ belongs
to $H^2$ because $u(r)$ belongs to $H^5$. Write
$$
 \ell(r)=(a,-\Delta v(r))_0,\qquad
 C(r)=\sqrt M\,\|-\Delta v(r)\|_0 .
$$
Then $|(X(t),v(r))_0|\le C(r)$ at **every** attained
$t$. Only the limit $\ell(r)$ uses the trace. The
allowance $C(r)$ uses the prefix budget and one
attained state.

#### 1.39.7. Choose the dates before the cancellations

Suppose the motion fails to join. We use a gliding
hump argument (§4.5). We will prepare
pairs of dates $r_n<q_n$, each pair after the previous
one and both tending to $T$. Leave two choices open
at **every** place. Take $(t_n,p_n)$ to be either
order of $(r_n,q_n)$ and take any $-1\le c_n\le1$.
Use
$$
                z_n=\tfrac12(v(t_n)-c_n v(p_n)) .              \tag{98}
$$
This has norm at most one.

Start with $K_0=0$. At place $n$, $K_n$ is the maximum
of zero and the allowances $C$ of both dates in every
earlier pair. Require at both new dates $t$
$$
                 n+K_n < 4^{-n}\|X(t)\|_0/48 .                 \tag{99}
$$
By (96) choose $r_n$ meeting (99), after the previous
pair, after $s$ and as late as desired. We may for
instance take it within $1/(n+1)$ of $T$. Choose
$q_n$ still later meeting (99) and also
$\|X(q_n)\|_0>4C(r_n)$. Set
$K_{n+1}=\max(K_n,C(r_n),C(q_n))$.

By (97) and the allowance following it,
$$
 |(v(q_n),v(r_n))_0|\le1/4 .
$$
Both directions have norm one by (99). Thus for
**either** order in (98),
$$
 (X(t_n),z_n)_0
 \ge\tfrac12(1-\tfrac14)\|X(t_n)\|_0
 =\tfrac38\|X(t_n)\|_0 .
$$

The dates are chosen. We have yet to use a single
value of $\ell$, or to commit to an order or a
multiplier. These are comparisons of the given
motion. No second motion has to realize (98).

#### 1.39.8. Can a later choice undo this one?

Take any of the choices left open in §1.39.7. At
$t_n$, every earlier $z_j$ has inner product with
$X(t_n)$ of absolute value at most $K_n$ by (98).
The absolute weights in (95) sum to at most $2/3$.
In particular $|(X(t_n),P_n)_0|\le K_n$.

Now allow **any** $y$ in the ball
$$
            \|y-P_{n+1}\|_0\le\tfrac23\,4^{-(n+1)} .
$$
This includes $P$ for every continuation of the head
through place $n$. Taking the sign at this place,
$$
 \begin{aligned}
 (-1)^n (X(t_n),y)_0
 &\ge -K_n + 4^{-n}\|X(t_n)\|_0
            \left(\tfrac12\cdot\tfrac38-\tfrac16\right)\\
 &=-K_n + 4^{-n}\|X(t_n)\|_0/48\\
 &> n .
 \end{aligned}                                                \tag{100}
$$
The $1/6$ pays for **all** remaining places, even
if their whole contribution opposes this one. This
is why we kept the contraction of digit 2. With a
factor $1/2$ in place of $1/4$, the later absolute
weights would sum to the whole current weight.

In particular, choose one order and one multiplier
at each place, once for all. At the strictly
increasing dates $t_n$ tending to $T$, the very
same vector $P$ gives both signs with unbounded
magnitude. By (97) it cannot belong to $H^2$.
Each $P_n$ does.

There is no need to predict the later choices in
order to secure (100). We still have the freedom
to make a different demand at every place.

#### 1.39.9. Ask the trace for zero

Use the same pairs of dates as in §1.39.7. Now, and
only now, use the trace. Choose the order with
$|\ell(t_n)|\le|\ell(p_n)|$. Then
$$
             \ell(t_n)=c_n\ell(p_n),\qquad |c_n|\le1 .
$$
Take the quotient when possible, and zero when both
values vanish. By (97) each $(X(t),z_n)_0$ tends to
zero as $t\uparrow T$. Consequently
$$
 \begin{aligned}
 &\lim_{n\to\infty}\lim_{t\uparrow T}(X(t),P_n)_0=0,\\
 &\lim_{n\to\infty}(X(t),P_n)_0=(X(t),P)_0
                         \quad(s\le t<T).
 \end{aligned}                                                \tag{101}
$$
The second line has no limit as $t\uparrow T$, by
(100). Even if the trace $a$ is a state, evaluating
the completed comparison there gives **exactly zero**.
Indeed $(-\Delta a,z_n)_0=0$ at every place, so
$(-\Delta a,P)_0=0$ by convergence of (95).

This gives a criterion for joining. Allow any list
(98) using two distinct attained dates in $(s,T)$
at each place and $|c_n|\le1$. **Whenever every
individual comparison tends to zero, does the
comparison with the completed sum tend to zero?**

A join says yes. Then $X(t)$ is continuous through
$T$, so its endpoint is orthogonal to every $z_n$,
hence to $P$. Conversely, on failure we have just
constructed a single list giving no. This applies
at the first miss of any requested horizon.

We have proved neither that a miss occurs nor that
one can have a state for its trace. The comparisons
use only attained velocities, but we chose their
multipliers with hindsight. Where in the equation
of the motion itself must a cancellation pass from
every finite head to the completed sum?

#### 1.39.10. Must we know how far we are from the end?

In §1.39.7 we chose $r_n$ close to $T$. Remove that
instruction. Remove even the allowance from the
selection rule. For a finite set $F$ of earlier dates
put
$$
 B_F(t)=\max\big(\{0\}\cup\{|(X(t),v(r))_0|:r\in F\}\big).
$$
At place $n$ accept a later attained date $t$ if
$$
                 n+B_F(t)<4^{-n}\|X(t)\|_0/48 .               \tag{102}
$$
Use all the preceding pairs for $F$ when taking the
first date. Add that date to $F$ when taking the
second, still at place $n$.

For **either** date, $B_F(t)$ pays for the earlier
head in §1.39.8. At the second, divide (102) by
$\|X(t)\|_0$. Its direction has absolute inner product
less than $1/48$ with the first. This is more than
enough for (100) in either order. Nothing about the
trace has entered (102).

On failure to join, **every finite choice** of earlier
dates leaves room for another, after any attained date.
Indeed $B_F(t)$ is bounded by the maximum of zero and
the finitely many $C(r)$ from §1.39.6. Use (96). This
is where the proof that another date exists needs a
bound which the test itself can omit.

Conversely, each success requires $\|X(t)\|_0>48n$.
On a joined arc this bounds the possible places. On
any closed prefix short of $T$ it does the same. Thus
any dates passing at successive places must tend to
$T$, even without requiring them to be in order.

Only finitely many dates enter one test. Each inner
product still uses a whole Fourier array. We use
(102) to compare parts of a solution. We have yet
to find where the motion must make such a comparison
in order to continue.

### 1.40. Can the supply keep changing lines?

#### 1.40.1. Ask the other input

In §1.39.9 we chose a second date to cancel a first.
At a nonzero output $k$ the equation already pairs the
input $p$ with $k-p$. Reality gives us a neighbor. Write
$p_j=p+jk$ for $j\in\mathbb Z$. Then
$$
 k-p_j=-p_{j-1},\qquad u_{k-p_j}=\overline{u_{p_{j-1}}}.
$$
Call $p+\mathbb Z k$ a line, keeping the step $k$ even
if its coordinates have a common divisor. The ordered
term with transporting key $p_j$ is
$$
 -i(k\cdot u_{p_j})\Pi_k\overline{u_{p_{j-1}}} .              \tag{103}
$$
Here $p_j\cdot u_{p_j}=0$ moved the derivative to $k$.

Keep the motion on $[s,T)$ of §1.39.1 with either answer
about joining. Write $E=\|u\|_0^2\le M$ and $Y=\|u\|_1^2$
as in §1.39.2. For $j\ne0$, incompressibility also gives
$k\cdot u_{p_j}=-p\cdot u_{p_j}/j$. The lengths of (103)
for $|j|>N$ therefore sum to at most $|p|M/N$ by
Cauchy–Schwarz. Every fixed line gives the right answer
at the trace by (91). What if the supply changes lines?

Use the equation supplying **each input**. Write $B_p$
for $B_p(u,u)$, $x_p=|u_p|$ and $\lambda=|p|^2$.
Expand the square of $u'_p+\lambda u_p=B_p+g_p$.
The cross term is $\lambda(x_p^2)'$, so for $s\le t<T$,
$$
 \lambda x_p(t)^2+
 \int_s^t\big(|u'_p|^2+\lambda^2 x_p^2\big)
 =\lambda x_p(s)^2+\int_s^t|B_p+g_p|^2 .                     \tag{104}
$$
The row equation and its continuous right side on
closed prefixes suffice. We can choose $t$ separately
for every $p$.

#### 1.40.2. How often can one input pay?

Use $R=2^n$ for $n=0,1,\ldots$ and the band
$R\le |p|<2R$. For every split $p=q+r$, **at least
one** of $|q|,|r|$ is at least $R/2$. Keep equality.
Write
$$
 H_n(t)=\sum_{2|q|\ge R} x_q(t)^2 .
$$
At a fixed date, sum $x_q x_{p-q}$ first over the
terms with $2|q|\ge R$, then over the rest. On the
first part use Cauchy–Schwarz with $H_n$ on the
first factor and $E$ on the other. On the second
part exchange the roles. The sum is at most
$2\sqrt{E H_n}$. As in §1.39.2 the derivative costs
$|p|$, giving
$$
                      |B_p|^2\le16R^2 E H_n .                \tag{105}
$$
This is a common bound for every row in the band.
We have made no estimate of their sum by that number.

One $q$ can occur in many $H_n$. Before integrating,
count the whole cost of using it at different radii.
The geometric series ends at the last $R\le 2|q|$,
so
$$
 \sum_{n:\,2^n\le 2|q|}4^n\le8|q|^2 .
$$
Multiply by $x_q^2$ and sum. For every finite list of
distinct bands the result is bounded by $8Y$. Thus
$$
               \sum_{n\ge0}4^n\int_s^T H_n
                  \le8\int_s^T Y <\infty .                   \tag{106}
$$
Indeed each $H_n$ is continuous on closed prefixes
by subtracting a finite sum from $E$. Integrate
the finite bound and exhaust the bands. No value
of the motion at $T$ is needed.

#### 1.40.3. Different dates in every band

Give the force one bound $\|g(t)\|_3\le G$ on $[s,T]$.
For a fixed state $v$ and $|p|\ge R\ge1$,
$$
             |p|^2 |v_p|^2\le R^{-2}\|v\|_3^2 .
$$
Apply this to the initial row and to the force. In
(104) use $|B_p+g_p|^2\le2|B_p|^2+2|g_p|^2$, then
(105). Extend the integrals of the nonnegative
bounds up to $T$. This gives a single list
$$
 d_n=4^{-n}\big(\|u(s)\|_3^2+2(T-s)G^2\big)
             +32M\,4^n\int_s^T H_n .
$$
By (106) we have
$$
 \begin{aligned}
 &\sum_n d_n<\infty ,\\
 &4^n x_p(t)^2\le d_n
 \quad(s\le t<T,\ 2^n\le |p|<2^{n+1}).
 \end{aligned}                                                \tag{107}
$$
In particular the sum over $n$ of the **suprema**
on the second line is finite. Taking a supremum
after summation would let all the rows peak
together. Here they may peak at different dates,
in any order.

Make an array $b$ by choosing, separately at each
$p$, either $u_p(t_p)$ at any attained $t_p$ or the
trace $a_p$. Inequality (107) holds for $|b_p|$,
using (91) for the trace. This array need not be
a velocity on the motion. We have not even required
opposite keys to come from the same date.

#### 1.40.4. A selection that can change with every use

Give $C\ge0$. Take any finite set $F$ of keys such
that, for every $R=2^n$,
$$
          \#\{p\in F:R\le |p|<2R\}\le C R^2 .                 \tag{108}
$$
For any array $b$ allowed by §1.40.3, multiply the
number of keys in the band by $d_n/R^2$. Summing
the resulting bounds gives
$$
 \sum_{\substack{p\in F\\ |p|\ge 2^N}}|b_p|^2
                    \le C\sum_{n\ge N} d_n .                  \tag{109}
$$
Thus for each $\varepsilon>0$ one cutoff suffices
to leave less than $\varepsilon$ in the sum on
the left. We may choose $F$ and **all** the dates
after fixing that cutoff. The same estimate holds
for infinite sets by exhaustion.

For example, at a radius $R$ a line with nonzero
integer step has at most $4R+1$ keys of length
less than $2R$. Take a coordinate in which the step
is nonzero. Its values are distinct integers between
$-2R$ and $2R$. So we can take even $L R$ lines in
that band, with $C=5L$ for the whole selection.
At the next radius the lines may all change.

If we could use (109) for the entire lattice we
would have $D=0$ in §1.39.3. The number of keys
per band there grows cubically. How many of them
must act together for the supply at one output to
differ from the prediction of its trace?

#### 1.40.5. A few keys on every line

Instead of taking all the keys on a few lines,
take at most $m$ keys per line in each band. Here
use one fixed step $k\ne 0$. Let $\rho$ be the
largest absolute coordinate of $k$.

Translate **each** selected key in the band by
$$
          0,\ k,\ 2k,\ \ldots,\ \lfloor R/\rho\rfloor k .
$$
All the images lie in the cube of radius $3R$.
At a destination we can recover the translation
from the original key. All possible originals
are on the same line, so the multiplicity is
at most $m$. If we took $b$ keys, then
$$
        b R/\rho\le m(6R+1)^3\le343mR^3.
$$
We can combine the two selections of §§1.40.4–5.
Take every key on up to $L R$ lines **and** up to
$m$ keys on every remaining line in each band.
Condition (108) holds with
$$
                      C=5L+343m\rho .                         \tag{110}
$$

Why pay for the step? Take the largest dyadic
$H\le\rho$. The integer box
$$
              [2H,3H)\times[0,H)\times[0,H)
$$
lies in the band $R=2H$. Any two keys differ by
less than $H$ in every coordinate. Thus its $H^3$
keys lie on different lines. Even with $m=1$,
(108) requires $C\ge H/4>\rho/8$. The dependence
on the step is necessary in this count.

#### 1.40.6. Change the output too

Write $T_p(x)$ for the ordered term (103) at $k$
using the array $x$. In particular
$B_k(x,x)=\sum_p T_p(x)$. For $x=u(t)$ or $a$,
$$
                  |T_p(x)|\le |k|\,|x_p|\,|x_{k-p}|.
$$
Both sums converge absolutely by Cauchy–Schwarz.
For $F$ satisfying (108), restrict to $|p|\ge2^N$.
By (109) the sum of $|T_p(x)|$ there is at most
$$
                   |k|\sqrt{MC\sum_{n\ge N}d_n}.
$$
We spent the entire bound $M$ on the other square.
Translating $F$ to $k-F$ need not preserve (108)
with the same constant.

Give $C\ge0$ and $\varepsilon>0$. For all $t$
sufficiently close to $T$ from below, simultaneously
for **all** $k$ and all such finite $F$,
$$
       \sum_{p\in F}|T_p(u(t))-T_p(a)|
                     \le\varepsilon |k| .                    \tag{111}
$$
Indeed the preceding bound takes care of both tails.
There are only finitely many remaining $p$. For each
one, $k-p$ might still go arbitrarily far. Apply the
same product estimate with the singleton $\{k-p\}$
as the selection, with $C=1$. The product is symmetric
in its two lengths. Choose this second cutoff so the
cost per remaining $p$ is arbitrarily small in units
of $|k|$. Now both inputs range over finite sets.
Use (91) for those pairs.

The zero output costs zero throughout. At a fixed
output the absolute error in (111) tends to zero
even if we keep changing the selection.

#### 1.40.7. Pay with different parts of the same row

How much can go wrong on the **whole** lattice?
Write $z^\perp=\Pi_k z$, $z^\parallel=z-z^\perp$.
The derivative uses only $x_p^\parallel$ and the
projection keeps only $x_{k-p}^\perp$. Thus
$$
 |T_p(x)|\le\frac{|k|}{2}
              \big(|x_p^\parallel|^2+|x_{k-p}^\perp|^2\big).
$$
The sum of the two squares over all $p$ is exactly
$\|x\|_0^2$. The same identity holds on any set
closed under $p\mapsto k-p$.

Fix a finite set $P$. Make just enough room for the
partners by taking $P\cup(k-P)$. This set satisfies
(108) with $C=2\#P$ for every $k$. Use (111) on it.
Outside it, the preceding identity bounds the sum
of absolute differences by
$$
       \frac{|k|}{2}\sum_{p\notin P}(|u_p(t)|^2+|a_p|^2).
$$
By §1.39.3 the sum on the right tends to
$D+2\sum_{p\notin P}|a_p|^2$. First choose $P$ to
make the trace tail small, then take $t$ late.
For every $\varepsilon>0$, eventually for all $k$,
$$
 \begin{aligned}
 |B_k(u,u)-B_k(a,a)|
 &\le\sum_p |T_p(u)-T_p(a)|\\
 &\le (D/2+\varepsilon)|k| .
 \end{aligned}                                                \tag{112}
$$
If $D=0$ every fixed output settles to the prediction
of the trace. We have yet to prove that $D$ vanishes.
Even its vanishing would leave the higher norms in
the joining test (93) to be controlled.

#### 1.40.8. Keep the sign of the discrepancy

Fix $\delta>0$, $C\ge0$ and any finite set $Q$
to avoid. Write
$$
             z=B_k(u(t),u(t))-B_k(a,a) .
$$
Suppose $|z|>\delta |k|$ at a sufficiently late
date. Use its own direction
$f(w)=\operatorname{Re}\langle z,w\rangle/|z|$.
There is a finite set $F$ with **both** $p,k-p$
outside $Q$ for every $p\in F$, such that
$$
 \begin{aligned}
 f(T_p(u))&>c|k|\big(|u_p|^2+|u_{k-p}|^2\big)
                  &&(p\in F),\\
 \sum_{p\in F}f(T_p(u))&>\delta |k|/2,\qquad
                    c=\frac{\delta}{8(M+1)} .
 \end{aligned}                                                \tag{113}
$$
Even after deleting **any** selection satisfying
(108), the remaining sum exceeds $\delta |k|/4$.

First enlarge $Q$ to include a ball so large that
the product bound of §1.40.6 outside it costs at most
$\delta |k|/4$ on any such selection. Take $P$
containing this enlarged set with trace tail
$\sum_{p\notin P}|a_p|^2<\delta/4$. At late dates
(111) costs at most $\delta |k|/8$ on $P\cup(k-P)$.
Outside it, the trace alone costs at most as much
by §1.40.7.

Take a finite sum still witnessing $f(z)>\delta|k|$.
After removing the cut and the remaining trace terms
we have more than $3\delta|k|/4$ from the motion.
Discard the orders failing the first line of (113).
Their signed sum is at most $2cM|k|$. This proves
(113), and the ball pays for the final deletion.

#### 1.40.9. Many times on many lines at once

For each order retained in (113) both inputs are
nonzero. Moreover,
$$
                 c |u_p|<|u_{k-p}|,\qquad
                 c |u_{k-p}|<|u_p| .
$$
Compare the first line of (113) with the product
bound of §1.40.6. Neither member of this comparison
was chosen independently of the other.

Fix $k\ne0$ and give $L,m\ge0$. Take $C$ from
(110). If the discrepancy of §1.40.8 occurs late
enough, there is **one band** in which more than
$L R$ different lines each supply **more than $m$**
orders satisfying (113) at that date.

For if this failed, in each band take the lines
with more than $m$ members of $F$. There are at
most $L R$ of them. On every other line take
the remaining members of $F$. By (110) we could
delete all of $F$, contradicting the positive
sum that must remain.

The band can be required to lie beyond any fixed
radius. Put the lower bands into $Q$. The assertion
is conditional on a discrepancy of fixed size in
units of $|k|$. It gives no fixed share of the sum
to one band. Nor does having many orders on a line
put them next to one another.

Can we force even **two consecutive** uses of the
same line? We must decide first what counts as one
use. The ordered term at $p$ uses the neighbor
$p-k$. The same pair also occurs in the opposite
order, at $k-p$.

#### 1.40.10. Let the neighbors exchange jobs

Give a real linear functional $f$ of norm at most
one. Group the two orders into a **link**. At the
upper end $p$ of the step from $p-k$ put
$$
 W_p=f\big(T_p(u)+T_{k-p}(u)\big).
$$
The sum over all $p$ is $2f(B_k(u,u))$. We counted
the reflected link at $k-p$ too. Write $x_p=|u_p|$.
With the projections of §1.40.7, Cauchy–Schwarz on
two real coordinates gives
$$
 \begin{aligned}
 W_p&\le |k|\big(|u_p^\parallel|\,|u_{k-p}^\perp|
               +|u_p^\perp|\,|u_{k-p}^\parallel|\big)\\
    &\le |k| x_p x_{p-k}.
 \end{aligned}                                                \tag{114}
$$
Reality gave the last subscript.

To see why we need both orders take $k=(1,0,0)$,
$p_j=(j,0,b)$ for $1\le j\le n$ and $b$ a large
odd integer. Prescribe
$$
 u_{p_j}=i^j
 \begin{cases}
 (1,0,-j/b)& j\ \text{even},\\
 (0,1,0)& j\ \text{odd}.
 \end{cases}
$$
Include the conjugates and set all other rows to
zero. Each row is transverse. For $2\le j\le n$
exactly one order of the pair $p_j,-p_{j-1}$
contributes, giving $(0,1,0)$ by (103). The
transporting row always has even first coordinate.

Thus $|B_k|=n-1$ while $E=2n+O(n^3/b^2)$.
Take $n$ large and $b/n$ large. We can approach
$E/2$ without consecutive transporting rows.
These are separate states. Every occupied row has
**zero** nonlinear supply. Two odd last coordinates
cannot add to an odd one.

#### 1.40.11. A continued fraction for how far back

Take a finite set $S$ of upper ends. Suppose there
are no $h$ consecutive links in it, $h\ge1$. Each
vertex $p$ can ask how far back the links go.
Let $d(p)$ be the first $j\ge0$ with $p-jk\notin S$.
Then $d(p)<h$ and, for $p\in S$,
$$
                     d(p)=1+d(p-k).
$$
Give a vertex $2\alpha$ times its own square. Reserve
$r_j$ times the square for the link arriving there
when $d=j$. Leave $2\alpha-r_j$ for the outgoing link.
What must one end leave if the other has already
reserved its share?

To cover $2xy$ by $(2\alpha-r_j)x^2+r_{j+1}y^2$
with nonnegative coefficients it suffices that
their product be one. Complete the square. Starting
at an absent link, try
$$
 r_0=0,\qquad r_{j+1}=\frac{1}{2\alpha-r_j}
                           \quad(j+1<h).                     \tag{115}
$$
We can afford exactly $h$ possible depths with
$$
 \theta=\frac{\pi}{h+1},\qquad \alpha=\cos\theta,\qquad
 r_j=\frac{\sin(j\theta)}{\sin((j+1)\theta)}
                     \quad(0\le j<h).
$$
The sine addition formula gives
$2\alpha-r_j=\sin((j+2)\theta)/\sin((j+1)\theta)$.
This is positive until the last depth and zero
there. The next reciprocal would fail. No link
in $S$ needs it.

#### 1.40.12. Which vertices have to pay?

Sum the inequalities from (115) over $p\in S$,
using $x=x_{p-k}$ and $y=x_p$. A vertex can
appear at most once in each job. Its two shares
add to $2\alpha$. Hence
$$
 \sum_{p\in S} x_p x_{p-k}
       \le \cos\frac{\pi}{h+1}
                \sum_{p\in S\cup(S-k)} x_p^2 .               \tag{116}
$$
We need only the vertices actually touched.
For $h=2$ this says that isolated links can
use at most half the sum of squares.
For $h=3$ the two applications of (115) give
$1/\sqrt2$ and $\sqrt2$ at $\alpha=1/\sqrt2$.

**Can we lower the price?** Take $n=h\ge2$ in
§1.40.10. Multiply row $p_j$ and its conjugate
by $a_j=\sin(j\theta)$, with $a_0=a_{h+1}=0$.
These are the equality weights for the discrete
Wirtinger inequality (§4.5). Indeed
$a_{j-1}+a_{j+1}=2\alpha a_j$. Multiply by $a_j$
and add. With only $h-1$ consecutive links we get
$$
 |B_k|=\sum_{j=2}^h a_ja_{j-1}=\alpha\sum_{j=1}^h a_j^2,
 \qquad E\longrightarrow 2\sum_{j=1}^h a_j^2
$$
as odd $b$ tends to infinity. These are separate
prepared states. We have no such sequence of dates
on one motion.

Now let $G$ be any finite set of upper ends.
Mark **every** $p$ for which
$$
              p,\ p-k,\ \ldots,\ p-(h-1)k\in G .
$$
Write $J$ for the set of marks. Remove the links
with upper ends in $J$. If $h$ consecutive links
remained, the upper end of that run would already
have been marked. Overlapping runs cause no problem.

If $p$ and $p-k$ are outside $P$ for all $p\in G$,
(114) and (116) give
$$
 \sum_{p\in G} W_p
    \le |k|\,\alpha\sum_{p\notin P} x_p^2+\sum_{p\in J} W_p .
$$
The marked ends must pay for everything the
shorter paths cannot supply.

#### 1.40.13. A threshold for consecutive uses

Give $h\ge1$, $\varepsilon>0$, $C\ge0$ and a
finite $Q$ to avoid. Keep $\alpha=\cos(\pi/(h+1))$
from (116). Write $z$ for the discrepancy of
§1.40.8 and $f$ for its direction. At sufficiently
late dates suppose
$$
                     |z|>(\alpha D/2+3\varepsilon)|k| .            \tag{117}
$$
Take $P$ closed under negation, containing $Q$ and
a large ball. Require the squared trace tail to
be below $\varepsilon$. Eventually the squared
tail of $u$ is below $D+\varepsilon$ by §1.39.3.

Remove $P\cup(k-P)$ as in §1.40.8. The cut costs
at most $\varepsilon |k|/2$ by (111), and the
remaining trace at most that much by §1.40.7.
Every sufficiently large finite partial sum
witnesses the strict inequality (117). We may
therefore close its index set under $p\mapsto k-p$.
On what remains the sum of $W_p$ exceeds
$(\alpha D+4\varepsilon)|k|$, since it counts both
orders twice.

Keep as $G$ the links there with
$$
 W_p>\frac{\varepsilon}{2(M+1)}\,|k|
                          (x_p^2+x_{p-k}^2) .                 \tag{118}
$$
The discarded signed sum is at most
$\varepsilon |k|$. For each kept link at least
one order meets the same test with half the
coefficient. Which order can change at each step.

#### 1.40.14. How far to mark a return

Mark the ends $J$ in $G$ as in §1.40.12.
We have
$$
 (\alpha D+3\varepsilon)|k|
    <\sum_{p\in G} W_p
    \le |k|\,\alpha(D+\varepsilon)+\sum_{p\in J} W_p .
$$
In particular the marks carry more than
$\varepsilon |k|$. The ball in §1.40.13 can
be taken large enough in advance that this is
impossible for **any** $J$ satisfying (108).
Use (114) and the product estimate of §1.40.6.

Fix $k\ne0$. Choose $L,m\ge0$ and take $C$ from
(110). Apply the argument of §1.40.9 to the marks
themselves. In one band, beyond any prescribed
cutoff, more than $L R$ lines each have more than
$m$ ends of runs of $h$ consecutive links satisfying
(118). The **ends** are in the common band. The
other vertices can lie outside it.

In particular a discrepancy exceeding $D|k|/4$
by a fixed positive margin at arbitrarily late
dates forces consecutive pairs there. Approaching
$D|k|/2$ for $D>0$ forces runs of every prescribed
finite length. Fix the margin and the length before
asking how late to look.

In §1.40.10 the rows doing all the work for $k$
receive nothing from the nonlinearity. What must
the other rows supply if a positive $D$ is to
occur on **one motion**?

#### 1.40.15. A loss on every sufficiently large finite set

We can now drop the hypothesis about a discrepancy
at one output. Suppose just $D>0$ in §1.39.3.
For a finite set $F$ put
$E_F(t)=\sum_{p\in F}|u_p(t)|^2$.
Give any integrable function $b$ on $[s,T]$ and
any $\delta<D$. Take the limits in the order
indicated, from the inside out.
$$
 \lim_{r\uparrow T}\lim_{F\uparrow}\lim_{t\uparrow T}
 \left(E_F(r)-E_F(t)-\int_r^t b\right)=D .                    \tag{119}
$$
Indeed, hold $r$ and $F$ fixed. By (91) the inner
limit gives $E_F(r)-\sum_{p\in F}|a_p|^2-\int_r^T b$.
Exhausting the lattice now gives
$E(r)-\|a\|_0^2-\int_r^T b$. Send $r$ to $T$.

Consequently for every sufficiently late $r$, for
every sufficiently large $F$ depending on $r$, and
then for every sufficiently late $t$ depending on
both, we have
$$
                 E_F(r)-E_F(t)>\delta+\int_r^t b .
$$
Here sufficiently large means containing a particular
finite set. We compare the **same** rows at $r$ and
$t$. We can use this loss even if $B_k(u,u)$ settles
to the prediction of the trace at every fixed $k$.

#### 1.40.16. Both signs at the same date

At a single date put
$$
         w_p=2\operatorname{Re}\langle u_p,B_p(u,u)\rangle .
$$
This is the nonlinear contribution to the derivative
of $x_p^2$. Either sign is possible. Heat and the
prescribed force also enter the derivative.

Give $K>0$. Suppose on a final interval every finite
$F$ has $-\sum_{p\in F}w_p\le K Y$. Use the equation
of each row there. Since
$-2\operatorname{Re}\langle u_p,g_p\rangle
 \le x_p^2+|g_p|^2$, we obtain
$$
 E_F(r)-E_F(t)\le
 \int_r^t\big((2+K)Y+E+\|g\|_0^2\big) .
$$
This follows by integrating the continuous right
derivatives on the attained interval and adding the
finite list. The integrand on the right is integrable
up to $T$. Take it as $b$ in (119) and use $\delta=0$.
We have a contradiction.

Thus arbitrarily late there is a finite $F$ at a
single date with $-\sum_{p\in F}w_p>K Y$. At that
same date the absolutely convergent sum of all $w_p$
is zero by cancellation of transport. Enlarge $F$
until the sum on the enlargement is sufficiently close
to zero. Its difference $G$ from $F$ satisfies
$$
               -\sum_{p\in F}w_p>K Y,\qquad
                 \sum_{p\in G}w_p>K Y .                       \tag{120}
$$
This use of the full sum finds a second finite list
of simultaneous row comparisons. The equations on
the motion have not been changed.

#### 1.40.17. The outputs and their own inputs

We have two ways of bounding part of (120).
For $p\ne0$ use
$$
             |w_p|\le |p|^2 x_p^2+\frac{|B_p|^2}{|p|^2}.
$$
The zero row does no work. First let $S$ satisfy
(108). In the band of radius $R=2^n$ the second
term costs at most $16 E H_n$ per row by (105).
Using the pointwise bound before (106) gives
$$
             \sum_{p\in S}|w_p|\le(1+128CE)Y .               \tag{121}
$$
This time the selection is made among the **outputs**.

Now use $p$ as the step for its own inputs. Choose
any parts of at most $C|p|^2$ lines at $p$, counting
opposite lines separately as in (31). Index the
orders by the transported input $q$, so they are
$T_{p-q}$ at output $p$. Write $b_p$ for the sum
of the selected orders. By (31),
$$
 |b_p|^2\le 16C|p|^2 I_p,\qquad
 I_p=\sum_q |q|^2 x_q^2 x_{p-q}^2 .
$$
Thus the absolute work of this part is at most
$$
       U_p=|p|^2 x_p^2+16 C I_p,\qquad
       \sum_p U_p=(1+16CE)Y .                                \tag{122}
$$
The last equality uses $\sum_p I_p=EY$.
Each output can make its own selection. If we
take at most $C|p|^2$ individual orders we may
replace $16$ by $1$, by Cauchy–Schwarz directly
with the squares in $I_p$.

#### 1.40.18. What a positive gap would require

Give $C\ge0$ and $A>1$ before choosing the date.
In (120) take
$$
              K=1+128CM+A(1+16CM).
$$
On $G$ take $\sigma=1$, on $F$ take $\sigma=-1$.
On each side keep exactly the rows with
$$
                         \sigma w_p>A U_p .                   \tag{123}
$$
The discarded signed sum on either side is at most
$A(1+16CM)Y$ by (122). What remains on **each**
side exceeds $(1+128CM)Y$. Hence neither remaining
set satisfies (108), by (121).

Each retained row is occupied. On **every** such
row, delete any parts of up to $C|p|^2$ input lines
as in §1.40.17. The remaining orders still give
$$
  2\sigma\operatorname{Re}\langle u_p,B_p-b_p\rangle
                      >(1-1/A)\sigma w_p .                    \tag{124}
$$
Indeed the deleted part costs at most $U_p$.
Take $A=100$. Each retained row on both sides
keeps over $99\%$ of its signed contribution, even
if it chooses the lines that help its sign most.
This is a statement about signed contributions
at the original state. Deleting terms in a comparison
does not give another motion.

If $D>0$, all of this is required at arbitrarily
late attained dates. At one such date **each sign**
has a band with more than $C R^2$ retained rows.
The bands can differ. By increasing $C$ we can
exclude any fixed initial list of bands. We can
also use (110) to locate many of these rows on
each of many lines of any prescribed fixed step.

We now have many outputs at once. At each of them
even the most useful $C|p|^2$ lines can be dispensed
with. But the remaining inputs are rows of the
same motion. Recall the obstruction to direct
help in §1.16.3. Can rows failing (123) for both
signs relay almost everything between the two
sides, however large we require $K$ to be?

### 1.41. Can we start again at every cut?

#### 1.41.1. Add the helper

Draw a cut around any finite set $F$ of rows. Write
$J_{pq}=2 A_{qp}$ with the indices in the order
**from** $p$ **to** $q$. We doubled the work of
§1.16.2 to use the squares of §1.40.16. Thus
$$
 w_q=\sum_p J_{pq},\qquad J_{pq}=-J_{qp}.
$$
Every transfer internal to $F$ cancels. The signed
amount going out per unit time is
$$
 \Phi_F=-\sum_{p\in F}w_p
       =\sum_{q\notin F}\sum_{p\in F}J_{pq}.                 \tag{125}
$$
At each $q$ outside, keep its summand too. A complete
cut uses only the net work of its rows. Keeping just
some destinations requires the ordered work. The change
of assignment in §1.16.2 preserves (125) but can double
the transfer to a specified row (§4.2).

In §1.16.1 take one sign and $h=2$. On $\{0\}$ the
whole $256$ goes to row $1$. On $\{0,1\}$ the same
$256$ goes to row $2$. The helper has zero net work.
Could we predict the effect of adding it if we kept
every summand in (125)?

Start at the **other** end. Take $F=\{2\}$.
For **both** launches the answer is $-256$,
all at row $1$. Now include row $1$.
$$
 \Phi_{\{1,2\}}=
 \begin{cases}
   -128 & h=1,\\
   -256 & h=2 .
 \end{cases}
$$
We needed the work at row $1$, including what it
received from row $0$. The two launches agree on
every transfer across the original cut. Enlarging
the cut asks for a transfer entirely outside it.[^helper_price]

[^helper_price]: For the launches of §1.16.1 keep the old cut and all landings. Predict the new cut. Half the gap (§1.6.2) gives error $64$, attained at $-192$. Add $h=0$. Does the old cut hide the sign in §1.20.2? [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#helper_price)

#### 1.41.2. A quantity we can recover

Return to the motion of §1.39. Fix **any**
$s\le r<T$. We have
$$
 \boxed{\displaystyle\lim_{F\uparrow}
              \int_r^T\Phi_F=D.}                             \tag{126}
$$
The limit runs over all finite sets by inclusion.
We can take $r=s$. We can also take $r$ arbitrarily
close to $T$ and recover exactly the same quantity.

Indeed put $Y_F=\sum_{p\in F}|p|^2 x_p^2$ and
$(u,g)_F=\sum_{p\in F}\operatorname{Re}\langle u_p,g_p\rangle$.
Integrate the row equations on $[r,t]$, then send
$t\uparrow T$. By (91),
$$
 \int_r^T\Phi_F
 = E_F(r)-\sum_{p\in F}|a_p|^2
    +2\int_r^T(u,g)_F-2\int_r^T Y_F .                         \tag{127}
$$
Each fixed row has bounded nonlinear work by the
bound on $B_p$ in §1.39.2. No value of the velocity
at $T$ enters this calculation.

Exhaust the lattice on the right. Use $Y_F\le Y$
and $2|(u,g)_F|\le E+\|g\|_0^2$ under the integrals.
The result is
$$
 E(r)-\|a\|_0^2+2\int_r^T(u,g)_0-2\int_r^T Y
                =E_*-\|a\|_0^2
$$
by the balance on $[s,r]$ and §1.39.3. This proves
(126) without any sign assumption on the summands.
For comparison with the jump in §4.5, the energy
there includes a half and the final value comes
first in the subtraction. The jump is $-D/2$.

#### 1.41.3. Where to take the absolute value

Put $d_p(r)=\int_r^T\Phi_{\{p\}}$. We have just
proved that
$$
          \sum_p d_p(r)=D,\qquad \sum_p |d_p(r)|<\infty .
$$
Indeed the partial sums over **all** finite sets
converge by (126). In particular we may gather the
positive terms and the negative terms separately.

What if we add first? At every attained date
$\sum_p w_p=0$ absolutely, by §1.40.16. Hence
$$
 \int_r^T\lim_{F\uparrow}\Phi_F=0 .
$$
If $D>0$ there can be no integrable majorant for
all $|\Phi_F|$ on any such interval, by dominated
convergence. In particular
$$
                    \sum_p\int_r^T |w_p|=\infty .
$$
The sum of the absolute works would otherwise do.

There is another way to get zero. Fix $F$ and send
$r\uparrow T$ in (127). Both the change of the
squares and the two integrals vanish. So even on a
sequence of expanding cubes we could choose the
start on each cube so late that the answers tend
to zero. In (126) we choose the start **before**
asking how large a set we need.

Can we recover $D$ using just finitely many
destinations for each $F$? How far away must we
look?

#### 1.41.4. The length of a destination

Take $m$ proposed sources at $q$. Give $b\ge0$.
Whenever $\sqrt m\le b|q|$, we have
$$
 \begin{aligned}
 \sum_{p\ \mathrm{chosen}} |J_{pq}|
  &\le 2 x_q \sqrt m\,\sqrt{I_q}\\
  &\le 2 b |q|x_q\sqrt{I_q}\le b P_q,\\
 P_q&=|q|^2 x_q^2+I_q,\qquad
             \sum_q P_q=(1+E)Y .
 \end{aligned}                                                \tag{128}
$$
Use $|J_{pq}|\le 2 x_q |p| x_p x_{q-p}$ from
§1.16.2 and Cauchy–Schwarz with $I_q$ of (122).
These bounds allow a different list at every $q$.

For example, take all the sources in $F$ and
destinations of length at least $R>0$. Use
$b=\sqrt{\# F}/R$. Summing the middle bound in
(128) and using Cauchy–Schwarz again gives
$$
 \sum_{|q|\ge R}\sum_{p\in F}|J_{pq}|
            \le \frac{2\sqrt{M\,\# F}}{R}\,Y .
$$
Indeed the two sums of squares are bounded by $Y$
and $EY$ respectively. This works first on every
finite list of destinations and hence on all of them.

Take $R=\lambda\sqrt{\# F}$, $\lambda>0$, $F$
nonempty. We could make the integral of this bound
small by starting sufficiently late. But we can also
keep the start fixed. For that we want the **last**
bound in (128). It remembers where we paid.

#### 1.41.5. How far to go

Write $J(F,G)=\sum_{q\in G}\sum_{p\in F}J_{pq}$.
Choose $\lambda>0$, however small. Require $G$
to contain $F$ and every $q$ with
$|q|<\lambda\sqrt{\# F}$. By (125) and (128),
$$
 \begin{aligned}
 |\Phi_F-J(F,G)|
   &\le \sum_{q\notin G}\sum_{p\in F}|J_{pq}|\\
   &\le \lambda^{-1}\sum_{q\notin F}P_q .
 \end{aligned}                                                \tag{129}
$$
The right side tends to zero at each attained date
as $F$ exhausts the lattice. It is bounded by
$\lambda^{-1}(1+M)Y$, integrable all the way to
$T$. Thus for every fixed $r$ in (126),
$$
                  \lim_{F\uparrow}\int_r^T J(F,G)=D .         \tag{130}
$$
Indeed each finite sum has an integral by the row
bounds and continuity on the open interval. Apply
dominated convergence to the **error** in (129)
and then use (126). The choice of $G$ can depend
on $F$ throughout.

Internal transfers still cancel, so we may replace
$G$ in $J(F,G)$ by $G\setminus F$. In particular
take the smallest allowed enlargement
$$
 \mathcal A(F)=F\cup\{q:|q|<\lambda\sqrt{\# F}\}.
$$
Only the new rows are needed as destinations. On
enlarging once more, could all the work still be
done by the original sources?

#### 1.41.6. Change both ends

Put $G=\mathcal A(F)$ and $H=\mathcal A(G)$. Compare
three finite answers on the same motion. We have
$$
 \begin{aligned}
 J(G\setminus F,H\setminus G)
 &= J(G,H\setminus G)\\
 &\quad-\big(J(F,H)-J(F,G)\big).
 \end{aligned}
$$
The integral of the first term tends to $D$ by
(130) since $G$ contains $F$. So do the integrals
of **both** terms in parentheses. For the first of
those use $H$ itself as the enlargement of $F$.
We obtain
$$
 \lim_{F\uparrow}\int_r^T
        J(G\setminus F,H\setminus G)=D .                      \tag{131}
$$
The second enlargement can even use a different
fixed positive multiplier.

Suppose $D>0$. Choose $0\le\delta<D$ and any
finite list we wish to leave behind. Start with
$F_0$ containing that list and large enough for
the integral in (131) to exceed $\delta$ on **every**
superset. Now use the same rule indefinitely.
$$
 F_{i+1}=\mathcal A(F_i),\quad L_i=F_{i+1}\setminus F_i,
 \qquad \int_r^T J(L_i,L_{i+1})>\delta .                     \tag{132}
$$
The layers are pairwise disjoint. None can be
empty, so $\# F_i$ grows without bound. The radii
therefore tend to infinity, $F_i$ exhausts the
lattice and the integrals tend to $D$.

All these comparisons use the **same interval**.
There is no assertion that a row receives before
it sends. We have changed the rows in the question
at each repetition.

#### 1.41.7. Where is the third row?

Each $J_{pq}$ in (131) uses a third row, $q-p$.
Could the same old rows do all the transporting?
Keep $G,H$ as before but go only **half** as far
for the destinations. Take
$$
 L=G\setminus F,\qquad
 M'=\{q\notin G:|q|<\tfrac{\lambda}{2}\sqrt{\# G}\}.
$$
By (131) the integral of $J(L,M')$ still tends
to $D$. At each $q\in M'$ strike out all terms
with $q-p\in F$. There are at most $\# F$ of them
since $p\mapsto q-p$ is injective. Also
$|q|\ge\lambda\sqrt{\# F}$. Thus (128) bounds the
total absolute work struck out by the same tail
as in (129). We have proved
$$
 \lim_{F\uparrow}\int_r^T
    \sum_{q\in M'}\ \sum_{\substack{p\in L\\ q-p\notin F}}
                    J_{pq}=D .                               \tag{133}
$$
Now $|p|<|q|$, so $|q-p|<2|q|<\lambda\sqrt{\# G}$.
**All three rows** lie in $H\setminus F$.
We used half the distance to leave room for the
third one.

Apply this at each $F_i$ in (132). A retained
triple meets both $L_i$ and $L_{i+1}$ and lies
entirely in their union. It cannot be a retained
triple at another step, even with its roles
permuted. We can take $F_0$ symmetric under
negation by adjoining its negatives at the start.
Then the same holds even up to conjugacy.

#### 1.41.8. Did the same rows send it on?

Take three successive full layers $L,M,R$ starting
outside $F$. Here $M$ denotes the middle layer.
Write $j(A,B)=\int_r^T J(A,B)$ and at $p\in M$ put
$$
 i_p=j(L,\{p\}),\qquad o_p=j(\{p\},R),\qquad
 P=\{p\in M:o_p\le i_p\}.
$$
Both totals tend to $D$ by (131). How much do the
individual readings disagree? We claim
$$
       2 j(P,M\setminus P)-\sum_{p\in M}|i_p-o_p|
                      \longrightarrow 0 .                    \tag{134}
$$
Draw the cut around $K=F\cup L\cup P$. Put
$B=F\cup L$, $Q=M\setminus P$, $U=B\cup M\cup R$.
Cancel transfers inside $K$ and expand what is left.
$$
 j(K,U)=
 \sum_{p\in M}\min(i_p,o_p)+j(P,Q)+j(B,R)+j(F,Q).
$$
Indeed $L$ sends to $Q$ and $P$ sends to $R$.
These give exactly the smaller readings.

The two last terms tend to zero by (129), as each
skips a whole layer. And $U$ contains the required
enlargement of $K$, since $K\subseteq B\cup M$.
So $j(K,U)\to D$ by (130). Use
$2\min(i,o)=i+o-|i-o|$ to obtain (134).

A large disagreement requires a large signed
transfer **inside** the middle layer, across a
division picked out by the disagreement itself.
Either reading can be negative. This calculation
uses no pairing of individual arrivals with
subsequent departures.

#### 1.41.9. What stays at a row?

We have been following the part passed on. Try the
part **kept**, allowing cancellation over the whole
interval. Fix $r$ as in (126) and put
$$
 \ell_p=(d_p(r))_+,\qquad h_p=(-d_p(r))_+,\qquad
       d_p(r)=-\int_r^T w_p .
$$
Thus $\ell_p$ is a net nonlinear loss and $h_p$
a net nonlinear gain. Both sums are finite by
§1.41.3. A gain here can all go into heat.

The loss always satisfies the stronger bound
$$
       \sum_p |p|^2\ell_p\le Y(r)+\int_r^T\|g\|_0^2 .          \tag{135}
$$
On the gain side even **one** power of length
settles the question in §1.39.1.
$$
 \boxed{\displaystyle
 u\text{ joins at }T\quad\Longleftrightarrow\quad
                 \sum_p |p|h_p<\infty .}                      \tag{136}
$$
In particular a failure to join would require this
sum to diverge at **every** attained start, even
if $D=0$. To see the distinction, (126) asks for
$\sum_p(\ell_p-h_p)$. In (136) a row losing on
balance contributes nothing at all.

We will prove both statements from (127). We will
then recover the test for joining from the changes
in (125) alone, without finding $D$ first.

#### 1.41.10. Use the sign before discarding it

Take any $0\le b_p\le |p|^2$. Young's inequality
at each attained date gives
$$
 2b_p\operatorname{Re}\langle u_p,g_p\rangle
 \le b_p^2 x_p^2+|g_p|^2
 \le b_p |p|^2 x_p^2+|g_p|^2 .
$$
Multiply (127) for the singleton by $b_p$. Keep
one of the two heat terms. We have
$$
 b_p |a_p|^2+\int_r^T b_p |p|^2 x_p^2+b_p d_p(r)
       \le b_p x_p(r)^2+\int_r^T |g_p|^2 .                   \tag{137}
$$
Use $b_p=|p|^2$ on any finite list of rows with
$d_p(r)\ge0$. Drop the trace and heat, add and
exhaust this set. We have (135).

Now use $b_p=|p|$ on an arbitrary finite set $F$.
This is allowed since every nonzero length is at
least one. Move the signed term to the right and
bound $-d_p(r)$ by $h_p$. Thus
$$
 \begin{aligned}
 &\sum_{p\in F}|p||a_p|^2+
            \int_r^T\sum_{p\in F}|p|^3 x_p^2\\
 &\qquad\le Y(r)+\int_r^T\|g\|_0^2+\sum_{p\in F}|p|h_p .
 \end{aligned}                                                \tag{138}
$$
The gain is taken on $[r,T)$ even if we now
shorten the heat integral on the left. A row may
have changed sign as often as it liked.

#### 1.41.11. A single interval suffices

Suppose $\sum_p |p|h_p<\infty$. In (138) shorten
the heat integral to $[r,t]$, $t<T$, and exhaust
the lattice. We have one bound independent of $t$
on $\int_r^t Z$, where $Z=\sum_p |p|^3 x_p^2$.

Use (49) with the entire array $x$ and starting
date $r$. Write $I(t)=\int_r^t W_0^2$. The left
side of (49) is then exactly
$$
        \int_r^t\frac{W_0^2}{1+I}=\log(1+I(t)).
$$
The right side is bounded by $C(1+\int_r^t Z)$.
So $I$ stays bounded. The discount in §1.3.15
stays above a positive constant and $\|u(t)\|_3$
stays bounded. Apply (93) to obtain a join.

Conversely, on a joined arc we have
$$
 \sum_p |p|^5\int_r^T |w_p|
       \le\int_r^T \big(\|u\|_3^2+\|B(u,u)\|_2^2\big)
       <\infty .                                              \tag{139}
$$
Indeed split $|p|^5$ as $|p|^3|p|^2$ in the inner
product and use $2ab\le a^2+b^2$. Both norms on
the right are continuous on the closed interval.
Since $h_p\le\int_r^T|w_p|$, this proves the other
direction of (136).

In fact **any** weights between $|p|$ and $|p|^5$
give the same test. Finiteness with the smallest
weight after integrating the signed work implies
finiteness with the largest even after moving the
absolute value **inside** the integral.

#### 1.41.12. Move the cut twice as far

For each positive integer $n$ take the rows with
$|p|<n$ and write $C_n$ for the integral of (125)
on this cut from $r$ to $T$. Compare $C_n$ with
$C_{2n}$. Both tend to $D$. Nevertheless
$$
 \boxed{\displaystyle
 \begin{aligned}
 \text{join}\qquad &\sum_{n\ge1}|C_n-C_{2n}|<\infty ,\\
 \text{failure to join}\qquad
   &\sum_{n=1}^N(C_n-C_{2n})\longrightarrow+\infty .
 \end{aligned}}                                              \tag{140}
$$
These are the two alternatives in §1.39.1.

Indeed the difference is exactly
$$
             C_n-C_{2n}=\sum_{n\le|p|<2n}(h_p-\ell_p) .
$$
How many times have we asked about row $p$?
Put $m=\lfloor |p|\rfloor$. The integers in question
satisfy $\lfloor m/2\rfloor<n\le m$. Their number
is $m-\lfloor m/2\rfloor$, between $|p|/4$ and
$|p|$ inclusive. Add the two nonnegative parts
separately. By (135) the losses cost a finite
amount in all. The gains cost a finite amount
exactly in case (136).

Use **every integer**. Just taking
$n=1,2,4,\ldots$ would make the signed sum
telescope to $C_1-D$ in either case. Each row of
positive length would appear just once. It is the
repetition of a row in overlapping comparisons
that supplies the length in (136).

#### 1.41.13. A unit through every cut

Could the bound in (128) itself make (132)
impossible? Try some numbers in place of the
integrated transfers. These are labels with
assigned lengths. We give no velocities or dates.

In layer $j=0,1,\ldots$ put $N_j=64^j$ rows of
length $R_j=4^j$. Call the sole row of layer zero
the root. From every row in $j$ to every row in
$j+1$ put
$$
                   e_{pq}=\frac{1}{N_j N_{j+1}} .
$$
Reverse with a minus sign and otherwise put zero.
One unit goes from each layer to the next. The
root sends one. Every other row receives $1/N_j$
and sends $1/N_j$. Consequently the signed amount
out of **any** finite set containing the root is
one. The set can cut through as many layers as we
like. All transfers internal to it cancel.

Each row has only finitely many neighbours. Yet
$$
      \sum_p\sum_q e_{pq}=1,\qquad
      \sum_q\sum_p e_{pq}=-1 .
$$
The outer sums converge absolutely in both cases.
The joint sum fails to converge absolutely. This
is one reason to specify how a comparison like
(126) is made.

All the net gains in this example vanish. By
(136) this would give a join on the actual motion,
and hence $D=0$. First see how little the transfers
themselves cost. Then we will let each layer keep
something.

#### 1.41.14. How much did each repetition cost?

Ask for numbers $P_q\ge0$ giving the last bound
of (128) for our table, for every finite list $S$.
$$
           \sum_{p\in S}|e_{pq}|
                \le\frac{\sqrt{\# S}}{R_j}P_q
                \qquad(q\text{ in layer }j).                  \tag{141}
$$
For $j\ge1$ try the whole preceding layer as $S$.
We obtain
$$
          \sum_{q\text{ in }j} P_q
          \ge\frac{R_j}{\sqrt{N_{j-1}}}=8\cdot 2^{-j}.
$$
This is almost enough for **all** lists at once.
Indeed a neighbouring layer with $k$ rows gives
a vector of $k$ absolute values $1/(kN_j)$ at
$q$. Its Euclidean norm is $1/(\sqrt k N_j)$.
The two neighbours together give norm at most
$$
     \frac{8+1/8}{8^j N_j}\le\frac{9}{8^j N_j}
$$
and the upper bound works also at the root.
By Cauchy–Schwarz we may take
$$
         P_q=\frac{9\cdot 2^{-j}}{N_j},\qquad
                         \sum_q P_q=18 .
$$
The unit has been sent infinitely often. The
sum of the prices required by (141) can be
finite. At the receiving row the number of
sources has grown faster than the square of
its assigned length.

#### 1.41.15. Let the layers keep a little

Multiply the entries from layer $j$ to layer
$j+1$, and their reverses, by
$$
                         1+4^{-j} .
$$
Doubling the previous prices suffices in (141).
The root now sends two. The net gains are uniform
within each layer. For $j\ge1$ they sum there to
$$
          (1+4^{-(j-1)})-(1+4^{-j})=3\cdot4^{-j}.
$$
All gains together sum to one. For any finite set
containing the root, subtract the gains inside from
two to get the amount out. It exceeds one and tends
to one under exhaustion.

Multiply each gain by its row length. The result
is **three per layer**, forever. Multiplying instead
by $a^j$ for any $0<a<4$ gives a convergent sum.
We have exactly the divergence required in (136)
and only one row with any net loss.

We can even do (140) by hand. Each layer $j\ge1$
enters the difference at $4^j/2<n\le4^j$. This
adds $3/2$ to the series per layer. Yet at the
single cut $n=4^j$ the amount above one is just
$$
                        \sum_{i\ge j}3\cdot4^{-i}
                            =4/n .
$$
Could the excess over a **positive** $D$ be that
small on the motion? In our table there was never
any requirement that the transfer from $p$ to $q$
use an actual coefficient at $q-p$.

#### 1.41.16. Who supplies the price?

Return to the actual motion. Fix $r$ as before,
use $C_n$ from §1.41.12 and put
$$
 \begin{aligned}
 Y_{\ge n}&=\sum_{|p|\ge n}|p|^2 x_p^2,\qquad
 \mathcal H_n=\int_r^T Y_{\ge n},\\
 B_r&=Y(r)+\int_r^T\|g\|_0^2 .
 \end{aligned}
$$
First use (137) with $b_p=n^2$ on $|p|\ge n$.
Discard the trace. The sum of $d_p(r)$ over
these rows is $D-C_n$ by §1.41.3. We get
$$
                   \mathcal H_n\le C_n-D+B_r/n^2 .                     \tag{142}
$$
Indeed divide by $n^2$ and use
$\sum_{|p|\ge n} x_p(r)^2\le Y(r)/n^2$.
The heat sums are dominated by $Y$.

Now use the **same rows** in the inputs at
the more distant cut. We claim at each date
$$
              \sum_{|q|\ge 2n} I_q \le 2 E\,Y_{\ge n}.         \tag{143}
$$
In each summand of $I_q$ at least one of $p,q-p$
has length at least $n$. Put the square of the
length on the longer one, which can only increase
the summand. If it is $p$, summing the products
$|p|^2 x_p^2 x_{q-p}^2$ costs at most $Y_{\ge n}E$.
If it is $q-p$, exchange the two roles to get the
same bound. Count ties just once.

In the numerical table we could prescribe a price
at each destination. In (143) its input part must
come from the very coefficients in (142).

#### 1.41.17. How fast can the excess disappear?

The cut at $2n$ has at most $(4n+1)^3$ rows.
At every destination $|q|\ge 2n$ their number
therefore has square root at most $12\sqrt n\,|q|$.
Apply (128) to all these sources. The sum of
$P_q$ at these destinations is at most
$(1+2E)Y_{\ge n}$ by (143). With $M$ again the
bound for $E$, we obtain
$$
              |C_{2n}|\le K\sqrt n\,\mathcal H_n,\qquad
                    K=12(1+2M).                               \tag{144}
$$
All destinations beyond the cut were included,
however far away. Combining (142) and (144),
$$
       \sqrt n\,(C_n-D)
              \ge \frac{|C_{2n}|}{K}-\frac{B_r}{n^{3/2}} .
$$
Now $C_{2n}\to D$. Thus for **every** fixed
attained start,
$$
 \boxed{\displaystyle
    \liminf_{n\to\infty}\sqrt n\,(C_n-D)\ge D/K .}             \tag{145}
$$
The constant is independent of the start. How
far we have to go to exceed a smaller bound can
depend on it.

In particular if $D>0$ the cuts must approach
their limit from above. And even a **half power**
now gives
$$
                    \sum_p\sqrt{|p|}\,h_p=\infty .
$$
Indeed $C_n-D$ is the sum of $h_p-\ell_p$ outside
the cut. If the displayed series converged, its
tail would bound the left side of (145) before
taking the limit and would tend to zero.

#### 1.41.18. Try the table again

At $n=4^j$ the excess in §1.41.15 is $4/n$.
Multiplication by $\sqrt n$ sends it to zero.
The limiting amount is one. **This table fails
(145).** We could also use the half power directly.
Its weighted gains sum to $\sum_{j\ge1}3\cdot2^{-j}$.

Notice the two different tests. A failure to join
requires the divergence in (140), whatever the
gap. A positive gap requires the additional
lower bound (145). When the gap is zero the latter
gives no positive lower bound at all.

What if the amount passed on in the table were
$1+2^{-j}$? The layers after the root would keep
$2^{-j}$ each. At $n=4^j$ the excess would be
$2/\sqrt n$. We could still double the original
prices in (141).

This suggests a question on the motion. Suppose
$D>0$. Could we have, for some fixed $A$ and all
large $n$,
$$
                  C_n-D\le A/\sqrt n\ ?
$$
Then by (142) and (144) the integrated heat
$\mathcal H_n$ would be bounded above and below
by positive multiples of $1/\sqrt n$. How many
of the triples $p,q,q-p$ would have to contribute
together to make (144) work at **every** such cut?
And what would their own row equations require
of them?


### 1.42. Where can the ace play?

#### 1.42.1. A four worth eighteen

Use a 500 Rummy variant (§4.6). From fifty-two cards
deal these six.
$$
 \boxed{\begin{gathered}\,\mathsf A\,\\[-3pt]{\color{red}\heartsuit}\end{gathered}}
 \boxed{\begin{gathered}\,2\,\\[-3pt]{\color{red}\heartsuit}\end{gathered}}
 \boxed{\begin{gathered}\,3\,\\[-3pt]{\color{red}\heartsuit}\end{gathered}}
 \qquad
 \boxed{\begin{gathered}\,\mathsf J\,\\[-3pt]{\color{red}\heartsuit}\end{gathered}}
 \boxed{\begin{gathered}\,\mathsf Q\,\\[-3pt]{\color{red}\heartsuit}\end{gathered}}
 \boxed{\begin{gathered}\,\mathsf K\,\\[-3pt]{\color{red}\heartsuit}\end{gathered}}
$$
Play all the cards in runs of three or more in one
suit. Count the pips, ten for a face, one for the
ace low and fifteen for the ace high. An ace caught
in hand costs fifteen. We allow A–2–3 and Q–K–A.
We forbid K–A–2.

These six give 36. Try to score the ace high and
you strand the two and three. Now deal the four
of hearts.
$$
 \begin{array}{llr}
 \text{A–2–3–4}&\text{J–Q–K}&40\\
 \text{2–3–4}&\text{J–Q–K–A}&54
 \end{array}
$$
Either way we can add the five. Either way we can
add the ten. The four itself scores four. It also
lets the ace change ends. The best complete play
improves by eighteen.

On a whole interval we can give a row one sign
according as it received or gave more. What would
we earn by letting it play both parts?

Here is where we are going. We shall require
four inequalities at the **same** row. With a
single middle date for all the rows we get a test
for joining at $T$, even when $D=0$. In the end
we can take all three dates strictly before $T$.

#### 1.42.2. Walk the hole round

Lay out all the hearts. Leave a place for the ace
at either end. Here it is low.
$$
 \begin{array}{c}
 \boxed{\phantom{\mathsf A}}\ \big|\ \boxed{\mathsf A}\\[2pt]
 \boxed{\mathsf K}\hspace{7em}\boxed{2}\\[9pt]
 \boxed{\mathsf Q}\hspace{11em}\boxed{3}\\[11pt]
 \boxed{\mathsf J}\hspace{6em}{\color{red}\heartsuit}\hspace{6em}\boxed{4}\\[11pt]
 \boxed{10}\hspace{11em}\boxed{5}\\[9pt]
 \boxed{9}\hspace{7em}\boxed{6}\\[2pt]
 \boxed{8}\qquad\boxed{7}
 \end{array}
$$
The slit at the top separates $2$ on the left
from $1$ on the right. Go clockwise from $1$
in thirteen equal steps on a logarithmic scale.
At position $j$ put $2^{j/13}$, $0\le j\le13$.
Reduce $\log_2$ modulo one to make the
log-circle. Lift it back to this
single binade with both endpoints marked. Keep
the cut between the two marks. A run must stay
on the lift. The two places over the cut ask for
**one card**.

Move the ace. The empty place moves to the other
end. The full suit gives 85 or 99. Now take out
one ordinary card. There are two holes. Walk this
second hole round by replacing the missing card
and taking out its neighbour.
$$
 \begin{array}{c|ccccccc}
 \text{absent}&2&3&4&5\text{ to }10&\mathsf J&\mathsf Q&\mathsf K\\ \hline
 \text{low}&-&-&+&+&-&-&+\\
 \text{high}&+&-&-&+&+&-&-
 \end{array}
$$
Indeed, number the faces 11 through 13. At a hole
$m$ the two lengths are $m-1,13-m$ low and
$m-2,14-m$ high. A length may be zero or at least
three. Each plus marks a complete play.
Walk the hole from four to jack, keeping a complete
play at every step. The ace **must** change ends.
Which step made it move?

Choose any one of the seven transitions. Play
low up to it and high after it. Every such choice
works. The need to move follows from the two
ends. No single transition requires it.

The cut keeps the two scores of one ace distinct.
Walking the hole shows how little that tells us
about **where** the change occurs. If many rows
can change parts, can we use one date for them all?

#### 1.42.3. Give every row the same middle date

Take the motion on $[s,T)$ of §1.39.1. Its force
$g$ is prescribed through $T$. Keep an attained
$r$ fixed. Use the signed nonlinear work rate
$w_p$ of §1.40.16 and write
$$
 W_p(x,y)=\int_x^y w_p,\qquad
 S(x,y)=\sum_p [W_p(x,y)]_+,\qquad [z]_+=\max(z,0).
$$
Integrate **before** taking the positive part.
As in §1.41.3 we have $d_p(t)=-W_p(t,T)$ by a
limit from below, $\sum_p|d_p(t)|<\infty$ and
$\sum_p d_p(t)=D$. Hence all our sums are finite
since $W_p(x,y)=d_p(y)-d_p(x)$, taking $d_p(T)=0$.

For $r<t<T$ ask how much more we count.
$$
           \Delta_r(t)=S(r,t)+S(t,T)-S(r,T).
$$
The date $t$ plays the four. The four earned four
points itself and freed the ace to earn $15-1=14$
more. A date earns nothing itself. We count only
the gain from a change of role. The same row can
receive on one side of $t$ and give on the other.

For two numbers $x,y$ of like sign the gain
$[x]_++[y]_+-[x+y]_+$ is zero. For opposite signs
it is $\min(|x|,|y|)$. Put $\ell_p=[d_p]_+$,
$h_p=[-d_p]_+$ and $A(t)=\sum_p h_p(t)=S(t,T)$.
The two contributions to $\Delta_r(t)$ are
$$
 \begin{aligned}
 \text{receive then give}\quad&
 D+A(t)-\sum_p\min(\ell_p(r),\ell_p(t)),\\
 \text{give then receive}\quad&
 A(t)-\sum_p\min(h_p(r),h_p(t)).
 \end{aligned}                                                   \tag{146}
$$
For example the first counts
$\min([d_p(t)-d_p(r)]_+,\ell_p(t))$ at $p$.
Subtract this from $\ell_p(t)$ and we have the
first minimum. Sum and use $\sum_p\ell_p(t)=D+A(t)$.

We changed no velocity. We have no instruction
for matching a particular arrival with a departure.

**What did the two minima remove?** Write $\Omega_p(r,t)$
for their sum at row $p$ and put $\Omega_r(t)=\sum_p\Omega_p(r,t)$.
For $a=d_p(r)$ and $b=d_p(t)$ we have
$$
          |a-b|=|a|+|b|-2\Omega_p(r,t).
$$
For opposite signs both minima vanish. For like signs
$\Omega_p(r,t)$ is the shorter length. Put $V(t)=\sum_p|d_p(t)|$.
Thus $V(T)=0$ and $V(t)=D+2A(t)$ for $t<T$. We get
$$
 \sum_p|W_p(r,t)|=V(r)+V(t)-2\Omega_r(t),\qquad
 \Delta_r(t)=V(t)-\Omega_r(t).
$$
The second equality adds the lines of (146). It also follows
by replacing each $2[z]_+$ in $2\Delta_r(t)$ by $|z|+z$.
The signed terms cancel at each row.[^same_rows]

[^same_rows]: Try separate dates as in §1.42.4. On any common finite list, each discrepancy of totals is bounded by the sum of absolute row errors. Can we take different lists of equal size? Put a unit at $n+1$ and compare $1,\ldots,n$ with $1,\ldots,n-1,n+1$. Both eventually include each fixed row. Can the dates themselves mislead us in §1.42.6? [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#same_rows)

#### 1.42.4. Which total reaches the end?

Put $e_p=|u_p|^2$, $\lambda_p=|p|^2$ and
$f_p=2\operatorname{Re}\langle u_p,g_p\rangle$.
Write $e_p(T)=|a_p|^2$ for the limiting square.
The row equation and (127) give
$$
 e'_p+2\lambda_p e_p=w_p+f_p,\qquad
 d_p(t)=e_p(t)-e_p(T)+\int_t^T(f_p-2\lambda_p e_p).
$$
Thus with $E=\sum_p e_p$ and $Y=\sum_p\lambda_p e_p$,
$$
 A(t)\le\sum_p[e_p(T)-e_p(t)]_+
        +\int_t^T(E+\|g\|_0^2+2Y).
$$
Each summand tends to zero under the summable
bound $e_p(T)$. The integral vanishes by §1.39.
So $A(t)\to0$. In (146) the first overlap also
vanishes by domination by $\ell_p(r)$. Hence
$$
      \boxed{\lim_{t\uparrow T}\Delta_r(t)=D.}                 \tag{147}
$$
The first contribution alone tends to $D$.
Every single row contributes a vanishing amount.
We can also use the absolute sum of §1.42.3. Each
$\Omega_p(r,t)$ goes to zero under the summable bound
$|d_p(r)|$. Thus $\Omega_r(t)\to0$, while
$V(t)=D+2A(t)\to D$. This gives (147) again. For the
general splitting argument see Brezis and Lieb in §4.5.

Try the limit in the **other** place. Keep $t$
fixed and send $b\uparrow T$ in $\Delta_t(b)$.
By (147), $S(t,b)\to S(t,T)+D$. Up to $b<T$
the gains equal the losses by cancellation on a
closed prefix. Consequently
$$
 \lim_{b\uparrow T}\sum_p|W_p(t,b)|=2A(t)+2D,\qquad
 \sum_p|W_p(t,T)|=2A(t)+D .
$$
Passing the limit through this sum is equivalent
to $D=0$. Passing it through any **finite** sum
was free all along.[^work_price]

[^work_price]: Subtract the two totals to get $D$. Do so on each of two runs. The absolute difference of the gaps plus the squared distance of the traces is twice the best shared error in §1.39.3. If we remove finitely many rows from both sums, does the gap change? Try the lists in §1.42.3 or ask for a join in §1.39.4. [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#work_price)

There is a third operation worth trying. Set the middle
date equal to $T$. Since $W_p(T,T)=0$, the extra score
$\Delta_r(T)$ is zero. Formula (147) concerns the limit
from below. It gives the value at $T$ only when $D=0$.

**Let each row choose its own middle date** $y_p\in[t,T)$.
Keep $r$ fixed. Sum the row scores at those dates to get
$\widehat\Delta$. Put $X=\sum_p d_p(y_p)$ and $\widehat E=\sum_p e_p(y_p)$.
The score at $p$ differs from $d_p(y_p)$ by
$2h_p(y_p)-\Omega_p(r,y_p)$. And $d_p(y_p)$ differs
from $e_p(y_p)-e_p(T)$ by the integral above.

Both lists of errors tend to zero in absolute sum, uniformly
in the choices as $t\uparrow T$.
Indeed the bounds above still work at separate dates.
Use $[e_p(T)-e_p(y_p)]_+\le e_p(T)$ and
$\Omega_p(r,y_p)\le|d_p(r)|$. Bound the absolute integrals by
$\int_t^T(E+\|g\|_0^2+2Y)$. Thus the three sums are
finite together. When finite for all sufficiently late $t$,
$$
      \widehat\Delta\to D\quad\Longleftrightarrow\quad X\to D
           \quad\Longleftrightarrow\quad \widehat E\to E_* .
$$
Here $E_*=\|a\|_0^2+D$ by §1.39. Common dates give
$\widehat E=E(t)$, so the last limit is automatic.

#### 1.42.5. How fast can an old loss change?

Omit the zero row, which vanishes. Put
$$
 B_p(x)=\lambda_p e_p(x)+\int_x^T |g_p|^2,\qquad
 c_p(x)=2M\sqrt{B_p(x)}
$$
where $E\le M$. For $x\le y\le T$ Young's
inequality $f_p\le\lambda_p e_p+|g_p|^2/\lambda_p$
gives
$$
       -\lambda_p W_p(x,y)\le B_p(x)-B_p(y).                \tag{148}
$$
Watch $L(y)=[-W_p(x,y)]_+$ with $x$ fixed.
Where $L$ is positive, $B_p(y)\le B_p(x)$.
The convolution bound of §1.39 gives
$$
         |w_p(y)|\le2M|p|\sqrt{e_p(y)}\le c_p(x)
$$
there. Thus $L$ is Lipschitz with constant $c_p(x)$.
Indeed work on each interval of positivity and
pass to its ends by continuity. If a zero intervenes,
bound each reading from a zero between them.

We can add these constants. Cauchy–Schwarz gives
$$
 \sum_{p\ne0}c_p(x)\le
 2M\left(\sum_{p\ne0}|p|^{-4}\right)^{1/2}
 \left(\|u(x)\|_3^2+\int_x^T\|g\|_2^2\right)^{1/2}.
$$
Use the shells in §1.13.7. In particular the first
overlap in (146) is at most $(T-t)\sum_p c_p(r)$.
Its summand is exactly $[L(T)-L(t)]_+$ with $x=r$,
as one sees by subtracting the two signed works.

**Can both overlaps be estimated together?** Fix $x=r$
and write $L_p(y)=[-W_p(r,y)]_+$. Take $r\le y\le T$.
For the sum $\Omega_p(r,y)$ of both minima from §1.42.3,
$$
       h_p(y)-\Omega_p(r,y)=L_p(y)-L_p(T).
$$
Indeed put $a=d_p(r)$ and $b=d_p(y)$. The right side is
$[a-b]_+-[a]_+$. If $b\ge0$ this removes $\min([a]_+,b)$.
If $b<0$ it adds $-b-\min([-a]_+,-b)$.

As in §1.28.9 let each row choose its own date. For $r\le t\le T$,
$$
 \sum_p\sup_{t\le y\le T}|h_p(y)-\Omega_p(r,y)|
 \le (T-t)\sum_p c_p(r).
$$
Here the **start** $r$ stays fixed. We may even discard rows
after choosing their dates.

**Can we move the dates freely in the signed total of (146)?**
Start at a common $t<T$. If $d_p(t)\ne0$ for some row $p$,
move just its date to $y$ between $t$ and $T$. The new sum is
$$
                 D-d_p(t)+d_p(y).
$$
Since $d_p(y)\to0$, every sufficiently late choice changes
the total. Even if $D=0$, one nonzero row suffices.

Move **two**. If at some $t<y<T$ the list differs from
the one at $t$, equal sums require both a rise and
a fall. For any small
$\eta>0$, continuity lets us move those two entries by
$+\eta,-\eta$ at dates in $(t,y]$. Keep the rest at $t$.
The total is exactly $D$. Move the conjugates along
with them to keep the field real.

#### 1.42.6. Four tests at one row

A gain could have gone into heat. Make the
square itself rise and fall. For $r<t<b\le T$ put
$$
 \begin{aligned}
 P_p(r,t,b)&=\big[\min\{W_p(r,t),-W_p(t,b),\\
            &\hspace{68pt} e_p(t)-e_p(r),e_p(t)-e_p(b)\}\big]_+,\\
 P_r(t,b)&=\sum_p P_p(r,t,b).
 \end{aligned}
$$
At $b=T$ the first two tests alone count exactly
the receive-then-give part of (146). Adding the
two tests on the square can only lower the count.
Thus $P_r(t,T)\le\Delta_r(t)$. Each positive reading
passes all four tests by at least the amount counted.
The middle date need not be a local maximum.

Write $U=[-W_p(t,b)]_+$ and $c=c_p(r)$. We claim
$$
 0\le U-P_p(r,t,b)\le c(b-t)+\int_t^b |g_p|^2 .              \tag{149}
$$
If $B_p(t)\le B_p(r)$, restart §1.42.5 at $t$.
Then $U\le c(b-t)$. Otherwise put
$z=(B_p(t)-B_p(r))/\lambda_p>0$.
Both $W_p(r,t)$ and $e_p(t)-e_p(r)$ are at least
$z$ by (148) and the definition of $B_p$.

If $B_p(b)\ge B_p(r)$, (148) gives $U\le z$.
If it is smaller, take any $y$ between $t$ and $b$
with $B_p(y)=B_p(r)$. Pay at most $z$ up to $y$,
then restart §1.42.5 at $y$. Either way
$U\le z+c(b-t)$.

Finally if $U>0$, (148) gives
$U\le e_p(t)-e_p(b)+\int_t^b|g_p|^2$ since
$\lambda_p\ge1$. Take the minimum to obtain (149).
All arguments at $b=T$ use only limits at this row.

**Could we pass all four tests at the wrong dates?**
On $[0,1]$ put $C=2-\cos(4\pi t)$, $A=C'/2$ and
$Z=C e^{2\pi i t}$. Take horizontal velocity $(2A\cos y,0)$.
Give the vertical component the coefficients $iZ,Z$
at $(a,0,0),(a,1,0)$ for each $a=1,2$, with conjugates
at the opposite keys and zero elsewhere. Prescribe the
smooth force $g=u'-\Delta u-B(u,u)$.

Only the horizontal component transports. At the two
keys in each strip $a$ it gives $-iaAZ,aAZ$, so the work
rates are $2aAC^2(-1,1)$. At the second key
$W_p(0,t)=a(C^3-1)/3$.

Read the horizontal velocity and strip one at $3/8$,
strip two at $7/8$, taking conjugates along. In both
cases $C=2$ and $C'=-4\pi$. At the second key
the four tests with endpoints $0,1$ give $7a/3,7a/3,3,3$.
The work rate there is $-16\pi a$ and the square is
falling at rate $16\pi$. Since $C$ and $A$ have period
$1/2$, the works from zero and to one, the squares
and both rates agree row by row with a single cut
at $3/8$. Yet the two strips now have **opposite**
values of $Z$. No date on this motion gives the
assembled field.[^different_dates]

[^different_dates]: On either strip the second coefficient determines $Z$. A single date would require the same nonzero number to equal its negative. The row comparisons of §1.42.3 can all be exact. Compare the unrestricted questions in §1.5.1. What extra agreement does §1.42.17 require of the dates? [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#different_dates)

Move the second strip instead to $5/12$. Now $C=3/2$.
The works in that strip change, but still cancel in pairs.
The signed total remains $D=0$. The two strips now
disagree even about the length of $Z$.

#### 1.42.7. Which start can we move?

Sum (149). Up to $b<T$ the losses sum to the gains
$S(t,b)$. At $T$ they sum to $\sum_p\ell_p(t)=D+A(t)$
while the gains sum to $A(t)$. By §1.42.5, for some
finite $K_r$ independent of $t,b$,
$$
 \begin{aligned}
 0&\le S(t,b)-P_r(t,b)\le K_r(b-t) &&(b<T),\\
 0&\le D+A(t)-P_r(t,T)\le K_r(T-t).
 \end{aligned}                                                  \tag{150}
$$
Take $K_r=\sum_p c_p(r)+\sup_{[s,T]}\|g\|_0^2$.
At fixed $t$ we may also pass from the first
line to the second. Each $P_p$ is dominated by
$[W_p(r,t)]_+$, a summable list independent of
$b$. On the left of the subtraction $S(t,b)$
picks up the extra $D$.

**How much did the tests on the square cost?** Write
$\Delta_r(t,b)=S(r,t)+S(t,b)-S(r,b)$, so
$\Delta_r(t,T)=\Delta_r(t)$. With the very same $K_r$,
$$
 0\le\Delta_r(t,b)-P_r(t,b)\le K_r(b-t),\qquad r<t<b\le T .
$$
At one row put $x=W_p(r,t)$, $y=W_p(t,b)$,
$U=[-y]_+$ and $L(z)=[-W_p(r,z)]_+$. The extra score is
$$
 \delta_p=[x]_++[y]_+-[x+y]_+=U+L(t)-L(b).
$$
If $y\ge0$, both $U$ and $P_p$ vanish. Section 1.42.5
bounds $\delta_p$ by $c_p(r)(b-t)$. If $y<0$, then
$P_p\le\delta_p=\min([x]_+,U)\le U$. Use (149).
We charge each row just once and sum.

Even requiring $e_p(t)$ to exceed both $e_p(r)$
and $e_p(T)$ on every row we count, we recover
$D$ in the limit $t\uparrow T$.
With $D>0$ and any $0<d<D$, **every sufficiently
late** $t$ gives $P_r(t,T)>d$. We have one date for
all the rows we count. Finitely many rows suffice,
and we can close at an attained $b<T$ with the
same strict inequality on that list.

We can now start again. For instance, split
$[r,T)$ at $t$, gaining $\Delta_r(t)\ge P_r(t,T)>d$
by §1.42.6, then split $[t,T)$ sufficiently
late and repeat. The total can exceed any bound.

Reverse the order of choice. Given $t$, bring
$r$ up to it. The extra score is bounded by
$\sum_p|W_p(r,t)|$, which goes to zero by (139)
on this closed prefix. So does $P_r(t,b)$,
uniformly in $b$. By choosing a new $r$ for each
$t$ we can make either reading smaller than any
prescribed positive function of $t$.

**How far can the separate dates of §1.42.4 move $X$?**
Put $J(t)=\sum_p\sup_{t\le y<T}\ell_p(y)$. If finite
once, it tends to zero by domination. Then $X\to0$
uniformly, so $D=0$ by taking common dates.

Otherwise at **any** $t<T$ every positive finite value
$z$ is possible by changing finitely many dates. Start
at $X=D$. For $z<D$ take a finite list with sum greater
than $D-z$ and move it together towards $T$. Its sum
tends to zero. For $z>D$ choose finitely many rows
and dates with sum greater than $z+A(t)$, possible
since $J(t)=\infty$. Their old sum was at most $D+A(t)$.
In either case vary the dates continuously from $t$
to reach $z$. Taking every positive maximum even gives
$X=+\infty$, since the negative parts are summable.

#### 1.42.8. A rate when the gap is zero

Write $\rho(t)=\sqrt{T-t}$ and
$V(t)=\sum_p|d_p(t)|=D+2A(t)$.
For **any** fixed $s\le r<T$ we claim
$$
 \boxed{\begin{aligned}
 u\text{ joins at }T
 &\ \Longleftrightarrow\ V(t)=o(\rho(t))\\
 &\ \Longleftrightarrow\ \Delta_r(t)=o(\rho(t))\\
 &\ \Longleftrightarrow\ P_r(t,T)=o(\rho(t)).
 \end{aligned}}                                                \tag{151}
$$
All limits here are from below. In fact, put $\tau=T-t$.
In §1.42.3 we found $\Delta_r(t)=V(t)-\Omega_r(t)$.
Since $(V(t)+D)/2=D+A(t)$, §1.42.5 gives
$$
 \left|\Delta_r(t)-\frac{V(t)+D}{2}\right|
 =|A(t)-\Omega_r(t)|\le \tau\sum_p c_p(r).
$$
We get the same bound by summing $\delta_p-U$ in
§1.42.7 at $b=T$, since $\sum_p U=D+A(t)$. By (150) the
same comparison for $P_r(t,T)$ costs at most $K_r\tau$.
If $D>0$ all three readings tend to $D$. If $D=0$,
divide by $\sqrt\tau$. The last two readings now agree
with **half** the first to within a vanishing error.
This proves the equivalence of the three rates.

On a joined arc
$$
 \sum_p|w_p|\le 2E\sum_p |p||u_p|=2E W_1(u)
$$
is bounded throughout by continuity in $H^3$
and the shell estimate. Hence on every subinterval
$[x,y]$ the sum $\sum_p |W_p(x,y)|$ is at most a
constant times $y-x$. This proves necessity. It also
gives $J(t)\le\sum_p\int_t^T|w_p|=O(T-t)$ in §1.42.7.

**How many dates can we change and still recover $D$?**
Return to §1.40.4. Give the rows in a set $F$ satisfying
(108) their own
dates in $[t,T)$. Keep all other rows at $t$. Then
$\widehat E-E(t)\to0$ even if $F$ changes with $t$,
provided the same $C$ works in (108). Indeed by (109)
the rows of $F$ at or above $2^N$ contribute at
most $C\sum_{n\ge N}d_n$ to either energy. Choose $N$
first. On the remaining finite set both squares tend
to the same limit at each row. Apply §1.42.4.

**Why might the rate suffice?** Squaring a coefficient
gives an equation with a term of unknown sign.
But we have its **primitive at that very row**.
In fact
$$
      (e_p-d_p)'=-2\lambda_p e_p+f_p .
$$
Put $d_p(y_p(t))$ in its place. Even with differentiable
choices, we now have an extra term
$$
                w_p(t)-y'_p(t)w_p(y_p(t)).
$$
A correct signed total need not cancel it at each row.
We keep the primitive at $t$ itself. First find out
what a missed date would require of the rows.

#### 1.42.9. Leave room for the force

If the motion fails to join, then at **every**
sufficiently late $y$,
$$
       \rho(y)Y(y)\ge c,\qquad c=1/8192 .                     \tag{152}
$$
Take $\tau=T-y$, $N=\lfloor1/\sqrt\tau\rfloor$.
We may assume $N\sqrt\tau\ge1/2$ and
$\int_y^T W_{-1}(g)\le1/24$ by continuity of the
force. Suppose $Y(y)\le N/4096$.

Hold the cube of §1.13.7 still at its value $v$
from $u(y)$. The three shell bounds there give
$$
 W_{-1}(u(y)-v)\le1/12,\qquad W_1(v)\le N^2/8,
 \qquad W_0(v)^2\le N^2/100 .
$$
Use (3) with test one and horizon $b-y$ for any
$y<b<T$. The held cube has residual price per
unit time at most $W_1(v)+W_0(v)^2/2$ and discount
at least $1-(b-y)W_0(v)^2$. Thus the coast from
$u(y)$ has discounted reading at least
$$
 1-3/12-(b-y)(3W_1(v)+\tfrac52 W_0(v)^2)
 \ \ge\ 1-1/4-2/5>1/4.
$$
Use (3) **again**, with the actual arc as reference
for this same coast. The starting distance is zero.
The price is at most $3/24$. So the actual discount
is at least $1/8$ all the way up to $T$.

By §1.3.15 this bounds $\|u(b)\|_3$ uniformly in
$b$. Apply (93) to obtain a join, a contradiction.
Hence $Y(y)>N/4096$, proving (152).
For the exponent in Leray's estimate see §4.5.

#### 1.42.10. Make the unknown term disappear

Keep (152) and suppose $V(y)=o(\rho(y))$.
We want to use $e_p-d_p$ on a **finite** list
$F$ for a whole interval. Put $\tau=T-y$.
Choose a short duration $h>0$. For $a=2\lambda_p$
set
$$
 z=h+\tau,\qquad v=\frac{az}{1+az},\qquad
 R=\frac{a\tau h}{z(1+az)}.
$$
We use this same rule at every frequency.
Why this fraction? It is small far from the
end and it has the following two signs. For
$\tau\ge h$ we have $0\le R\le h/\tau$ and
$$
 \begin{aligned}
 R_\tau&=\frac h{z^2}\left(\frac h z v-\frac{\tau}z v^2\right),\\
 aR+R_\tau&=a\frac h z
   \left(\frac{\tau}z v^2+\frac h z(1-v)\right)\ge0.
 \end{aligned}
$$
Thus $|R_\tau|\le2h/\tau^2$. On $h\le\tau\le2h$,
both fractions in the parentheses are at least
$1/3$ and $v^2+1-v\ge3/4$. We can keep $a/24$
as a lower bound for the last line.

Put $Q(y)=\sum_{p\in F}R(e_p-d_p)$. Differentiate
in the date $y$, so the weight contributes
$-R_\tau$. By §1.42.8
$$
 Q'=\sum_{p\in F}
 \big(-(aR+R_\tau)e_p+R_\tau d_p+R f_p\big).
$$
There is no $w_p$ left, even for a single row.
The price of using its primitive is the term
$R_\tau d_p$.

#### 1.42.11. Keep the list through the interval

Set $\varepsilon=c/1000$. Fix $x<T$ so late that
(152) holds from $x$ on and there
$$
 V(y)\le\varepsilon\sqrt\tau,\qquad
 \sqrt\tau(E(y)+\|g(y)\|_0^2)\le\varepsilon .
$$
Take $2h<T-x$. On $[T-2h,T-h]$ choose **one**
finite $F$ with
$$
             \sum_{p\in F}\lambda_p e_p(y)
                        \ge c/(4\sqrt h)
$$
throughout. Indeed the full sum exceeds this
by (152). Each strict finite inequality persists
on a neighbourhood. Take the union of the lists
from a finite subcover.

Since $\sum_p|f_p|\le E+\|g\|_0^2$, on $[x,T-h]$
we have
$$
 Q'\le 3\varepsilon h/\tau^{3/2}
       -\mathbf 1_{\{\tau\le2h\}}\frac{c}{48\sqrt h}.
$$
Use §1.42.10 with $a=2\lambda_p$. The first term
has primitive $6\varepsilon h/\sqrt\tau$. Split
at $T-2h$ and integrate to get
$$
       Q(T-h)-Q(x)\le(6\varepsilon-c/48)\sqrt h .
$$
Yet $Q(T-h)\ge-V(T-h)\ge-\varepsilon\sqrt h$.
And $Q(x)\le h(E(x)+V(x))/(T-x)\le\varepsilon\sqrt h$
for sufficiently small $h$, independently of $F$.
This would give $c/48\le8\varepsilon$.

This proves (151). The list can change when we
choose a shorter interval. We never differentiated
a sum over the whole lattice.

**How often must a miss show itself?** The argument
already rules out $V\le\varepsilon\rho$ on a final interval
for this **one** $\varepsilon=c/1000$. Drop that assumption
and keep the same finite list. On failure, for any fixed
late $x$ and every sufficiently small $h$,
$$
 V(T-h)+2h\int_x^{T-h}\frac{V(y)}{(T-y)^2}\,dy
                    \ge \frac c{50}\sqrt h .
$$
Indeed use $|R_\tau|\le 2h/\tau^2$ in $Q'$ and
$Q(T-h)\ge-V(T-h)$. The term $Q(x)$ costs at most
$O(h)$ and the force term $O(h\log((T-x)/h))$, since
$E+\|g\|_0^2$ is bounded. Both fit in the difference
between $c/48$ and $c/50$ after division by $\sqrt h$.
Here $V$ is continuous on closed prefixes by (139).

Fix any $B>0$. Some $\tau\in[h,B\sqrt h]$ must give
$V(T-\tau)\ge c\sqrt\tau/400$. For $D>0$ take $\tau=h$.
Otherwise take $x$ so late that $V\le cB/400$ thereafter.
If the assertion fails, change variables to $\tau=T-y$.
The two parts of the integral, including its factor $2h$,
cost at most
$$
 \frac{2hc}{400}\int_h^{B\sqrt h}\tau^{-3/2}\,d\tau
      \le\frac{4c\sqrt h}{400},\qquad
 \frac{2hcB}{400}\int_{B\sqrt h}^\infty\tau^{-2}\,d\tau
      =\frac{2c\sqrt h}{400}.
$$
Add $c\sqrt h/400$ for $V(T-h)$. The total still falls
short of $c\sqrt h/50$. So even one sequence $h\downarrow0$
with $V(T-\tau)<c\sqrt\tau/400$ throughout those
windows would give a join.

#### 1.42.12. How far must the next date be?

Can we dispense with **all** terminal readings
in the test? Keep $r$ fixed. Suppose for each
$\varepsilon>0$ and every sufficiently late $t$
we can choose **some** $b$, $t<b<T$, with
$$
             P_r(t,b)\le\varepsilon\sqrt{b-t}.
$$
Every motion passes. End a closed prefix halfway
from $t$ to $T$. On that prefix §1.42.8 bounds
$S(t,b)$ by a constant times $b-t$. We can always
take a sufficiently short step.

Change just the ruler. We claim that $u$ joins
at $T$ exactly when for each $\varepsilon>0$
and every sufficiently late $t$ there is some
$t<b<T$ with
$$
 \boxed{\displaystyle
       P_r(t,b)\le\varepsilon\big(\rho(t)-\rho(b)\big).}        \tag{153}
$$
We have subtracted **after** taking the roots.
There is still no minimum step. To see necessity
use the linear bound on a joined arc and
$$
      b-t=(\rho(t)+\rho(b))(\rho(t)-\rho(b)).
$$
By this same identity the $K_r(b-t)$ of (150)
can be made smaller than any positive multiple
of the difference of roots, uniformly in $b$.
Thus the test with $S(t,b)$ in place of $P_r(t,b)$
is equivalent to (153).

It is tempting to take a succession of these
steps and add the differences. What entitles
us to suppose the dates so obtained tend to $T$?

#### 1.42.13. Try to take one step

Suppose (153) holds. Give $\eta>0$ and take $x$
so late that for every $x\le t<T$ we can choose
$t<b<T$ with
$$
             2S(t,b)\le\tfrac12\eta(\rho(t)-\rho(b)).
$$
Take **any** finite $F$. The function
$$
        Z(t)=\sum_{p\in F}|d_p(t)|-\eta\rho(t)
$$
is continuous on $[x,T]$ and zero at $T$. If it
has a positive maximum, take a date $t$ of that
maximum. It has a successor $b$ as above. But
$$
 \begin{aligned}
 Z(t)-Z(b)
 &\le\sum_{p\in F}|W_p(t,b)|-\eta(\rho(t)-\rho(b))\\
 &\le 2S(t,b)-\eta(\rho(t)-\rho(b))<0 .
 \end{aligned}
$$
The factor two uses cancellation on an attained
interval. Thus $Z(x)\le0$. Exhaust the lattice
**at $x$**. We have $V(x)\le\eta\rho(x)$ for
every sufficiently late $x$. Now apply (151).

We can also stop at $\eta=c/1000$. If each sufficiently
late $t$ has one successor satisfying the displayed bound
on $2S$ for this one $\eta$, we have $V\le\eta\rho$
eventually. Section 1.42.11 already gives a join.

In particular the following tests are equivalent
to joining. Both use only attained dates.
$$
 \begin{aligned}
 &P_r(t,b)=o(\sqrt{b-t})\quad
      \text{uniformly for }r<t<b<T,\ b-t\downarrow0,\\
 &P_r(t,(T+t)/2)=o(\rho(t))\quad\text{as }t\uparrow T.
 \end{aligned}
$$
A join gives the first by the linear bound. The
first gives the second. Even allowing **any** one
$b$ at or beyond that halfway date, chosen anew
for each $t$ and tolerance, suffices in the second.
The drop in $\rho$ is at least $(1-1/\sqrt2)\rho(t)$.

#### 1.42.14. Let the last date be chosen last

Suppose the motion fails to join. Take
$\alpha=(c/1000)/16=1/131072000$ with $c$ from (152).

Fix **any** attained $r$ and **any** $L>0$.
Arbitrarily late there is a $t>r$ and a finite
list $F$ such that
$$
 \boxed{\displaystyle
 \sum_{p\in F\setminus H} P_p(r,t,b)
        >\alpha\big(\rho(t)-\rho(b)\big)}                      \tag{154}
$$
for **every** $t<b<T$ and **every** deletion $H$
with $\#H\le L/\rho(t)$. We could even choose
which rows to strike out after seeing $b$.

Indeed take $\eta=c/1000$ in §1.42.13. On failure there
must be arbitrarily late $t$ at which
$S(t,b)>4\alpha(\rho(t)-\rho(b))$ for **all** $t<b<T$,
since $\eta/4=4\alpha$. Neither $r$ nor $L$ has
entered. Fix them now.

Pay $K_r(b-t)$ in (150). This costs at most
$\alpha(\rho(t)-\rho(b))$ for all sufficiently
late $t$. At any one such $t$ restart §1.42.5
at $t$ itself. Then
$$
            P_p(r,t,b)\le c_p(t)(b-t).
$$
Since $\sum_p c_p(t)<\infty$, keep a finite $F$
with $2\rho(t)\sum_{p\notin F}c_p(t)\le\alpha$.
The very same list works however close we take
$b$ to either $t$ or $T$. We have twice the
claimed amount left. Can a few rows carry it all?

Here the order of choice itself forces the common
middle date. Try to replace it by $y_p\ge t$ on our
list before seeing $b$. To keep every $y_p<b$ for
every $b>t$, we must take $y_p=t$ throughout.

#### 1.42.15. Take out the largest readings

Return to the list $d_n$ of (107). Here $n$ is
a band index. We need the bound there for a
**single** row at **any** date. In band $n$,
$$
 |w_p|\le 2M |p||u_p|\le4M\sqrt{d_n}.
$$
Since $\sum_n d_n<\infty$, given $\delta>0$ this
is at most $\delta$ outside a fixed finite set.
On that set the sum of absolute rates is bounded
by a constant $C_\delta$, using $E\le M$ again.

Consequently for every finite $H$,
$$
 \begin{aligned}
 \sum_{p\in H}P_p(r,t,b)
 &\le (C_\delta+\delta\,\#H)(b-t)\\
 &\le (2C_\delta\rho(t)+2\delta L)(\rho(t)-\rho(b))
 \end{aligned}
$$
in the range of (154). First take $2\delta L<\alpha/2$.
Then go late enough to make $2C_\delta\rho(t)<\alpha/2$.
This proves (154).

In particular, whatever $b$ we choose, more than
$L/\rho(t)$ rows on the list pass all four tests.
They can have different pasts and different partners.
So far even the rows that pass may change with $b$.

Could each positive reading come from a different
part of the interval, with very few rows giving
at the same instant? The order of choices in
(154) lets us ask about the **middle date itself**.

#### 1.42.16. At the middle date itself

Keep $r,t,F$ and $H$ as in (154). Define
$$
 m_p(r,t)=
 \begin{cases}
 [\min\{-w_p(t),-e'_p(t)\}]_+
   &\text{if } W_p(r,t)>0\ \text{and } e_p(t)>e_p(r),\\
 0 &\text{otherwise}.
 \end{cases}
$$
We claim
$$
 \lim_{b\downarrow t}\frac{P_p(r,t,b)}{b-t}=m_p(r,t).
$$
If either earlier inequality fails, even by
equality, the numerator is identically zero.
Otherwise the two earlier readings are fixed
and strictly positive. Both later readings
tend to zero. Divide **these two** by $b-t$
and use the row equation from the right.
The minimum and the positive part are continuous.

Now divide (154) by $b-t$. The list is finite.
We may take the limit in every term and get
$$
       \sum_{p\in F\setminus H} m_p(r,t)
                       \ge\frac{\alpha}{2\rho(t)} .            \tag{155}
$$
Indeed the quotient on the right before passing
to the limit is $\alpha/(\rho(t)+\rho(b))$.

Thus at this very $t$ more than $L/\rho(t)$
rows have all four strict signs. Each received
on balance from $r$ and is larger than it was
there. Each is now giving and getting smaller.
If there were fewer, or just that many, erase
them all in (155).

There was no need to find the first change of
sign at any row. We took a right derivative only
after fixing the list.

#### 1.42.17. How much of the hand must stay together?

We can now test joining using just $r$ and $t$,
the work between them and the equation at $t$.
For every fixed attained $r$,
$$
 \boxed{\displaystyle
 u\text{ joins at }T\quad\Longleftrightarrow\quad
       \lim_{t\uparrow T}\rho(t)\sum_p m_p(r,t)=0 .}          \tag{156}
$$
At each attained $t$ the sum exists by comparison
with $\sum_p|w_p(t)|$. On a joined arc §1.42.8
bounds the latter uniformly. On failure (155)
already rules out the limit zero on finite lists
chosen at arbitrarily late dates.

**One number suffices.** Take $H$ empty in (155).
We have a second test for joining. It is necessary
and sufficient that
$$
       \rho(t)\sum_p m_p(r,t)<\frac{\alpha}{2}
            =\frac{1}{262144000}
       \qquad\text{for every sufficiently late }t .
$$
A join gives the strict inequality by (156). On failure
(155) gives at least this much arbitrarily late. Thus
we can equally ask for the upper limit to be strictly
below the same constant. We have made no attempt
to find the largest possible threshold.

Try the hand of §1.42.2 once more. We could make
the ace move without being able to name the step
at which it must move. Here we have found a
common date for arbitrarily many strict changes
of role, conditional on a failure to join. We can
take that date arbitrarily late. We have no
distinguished date of the motion.

How far back does the agreement go? At $t$ the
same rows give together. At each of them we
know that the earlier receipt was positive.
Did appreciably many of them ever **receive
together**? Could the receipt at each have
occurred over a different interval, however
many rows we require to give at once?

Letting $b\uparrow T$ in (154) and $b\downarrow t$
to get (155) uses the same finite list. Different members
can supply the two lower bounds. A proof about earlier
receipts would have to keep track of the rows that
supply the **second** one.

**What do the sizes leave out?** In the example of
§1.42.6 even the four tests and both rates let us
change the relative phase of two strips. The companion
calculation in §4.6 asks how much of (156) could be
settled with the work balances and bounds on the
sizes of products alone.

We have yet to prove that every motion passes (156),
even when $D=0$. A join would give us the velocity
at $T$. Whether the coast from it lasts forever is a
second question.[^matched_peak]

[^matched_peak]: For the same start and force, §1.39.4 identifies joining with attainment. Thus the late bound holds exactly when the kick table in §1.3.18 has positive maximum. A join gives $D=0$ in §1.39.3. The converse is open. [Proof](https://github.com/Protonk/a-pulso/blob/main/connections/README.md#matched_peak)

## 2. Freeboard and Waterworks

For today's experiments go straight to **§2.17** to follow a
white stroke in [*Freeboard*](https://protonk.github.io/a-pulso/freeboard/)
or **§2.18** to remove a push in the
[headless Waterworks experiments](https://github.com/Protonk/a-pulso/tree/main/waterworks).
What can we trust about a mark we see, or a past we replay?

The trials in §§2.1–2.16 use the
[lab at `30e34ed`](https://github.com/Protonk/a-pulso/tree/30e34edad0f247e38972788f395aca36faa3fea9).
See §3 to repeat them. We start with the pool, isolate a wave
in a strip in §2.9 and bring its outlet back to the pool in §2.16.

### 2.1. Catch the return

Push across the short side of the pool and lift your finger.
When the wave comes back, push with it. Can two strokes put
water over the rim when either alone leaves the deck dry?

**Keep the strokes and change the wait.** In a pool ten metres
long and five across, move from $(5,4)$ to $(5,1)$ in $0.32$
seconds. Lift and retrace the path at the same speed. Measure
when the second stroke starts on a clock begun with the first.
Add up the water crossing all four walls by $3.5$ seconds.

Start the return at $1.35$ seconds and about $8.6$ litres go
over. At $0.75$ or $1.75$ seconds the reading is zero. Either
stroke alone also leaves the deck dry. At twice as many ticks
per second, $240$ instead of $120$, the $1.35$ second return
spills about $3.5$ litres.

The hand made the same return stroke three times. What changed
was the water it met. Can the water give back a push even when
the thing that stirred it has come to a stop?

### 2.2. What starts the hoop?

A motor turns a hoop of eight beads through still water.
After one turn in six seconds we brake the hoop and hold it
still for half a second. At the centre of the red bead read
the velocity along the tangent, positive in the direction
the motor drove it.

The upper half of the column averages $+0.036$ m/s and the
lower half $+0.424$ m/s. Both halves are moving forward on
average. The reconstructed surface runs back at $-0.282$ m/s.
Which way will the hoop turn when we release the brake with
the motor disconnected?

Half a second later the hoop turns at about $0.226$ radians per
second **forward**. The drag rule weights the upper and lower
readings by $1/\sqrt2$ and $1-1/\sqrt2$. That gave $+0.150$ m/s
at the red bead while the brake was on. The turn depends on the
water throughout all eight patches under the beads.

An unpowered hoop starting from rest in still water stays still.
In the first trial the brake stopped the hoop while the water
kept moving.

### 2.3. Can the surface turn around on its own?

Go back to the water at the red bead while the brake was on.
How could the surface run backwards when both layers were
moving forward?

Freeboard keeps two averages of horizontal velocity at each
place, one for each half of the water column. At a given depth
these determine the fitted curve $a\cos x+b\cos(3x)$, where
$x$ runs from zero at the surface to $\pi/2$ at the bed.
At the surface we read $a+b$. A thin region near the top can
run against the average of the whole upper half.

**Let just that column mix.** Keep the depth $h$ fixed at about
$1.11$ metres. Leave out the beads and any water arriving from
the sides. For a wait of $T$ seconds use local time
$\tau=0.09(1.12/h)^2 T$ on an ordinary tile.

The surface velocity along the circle starts at $-0.282$ metres
per second. After one second it is $-0.029$. After two seconds
it is $+0.074$. There was no further stroke.

The two starting contributions $a,b$ were $+0.201$ and
$-0.482$ metres per second. Integrating the fitted curve over
each half gives $a$ equal to $\pi(2+\sqrt2)/8$ times the drag
reading of §2.2. The two always agree in sign.

The second cosine varies three times as rapidly through the
depth. Viscosity damps it at nine times the rate of the first,
since the rate grows as the square of the frequency. Both contributions shrink.
The one pointing forward outlasts the one pointing back.

This is the mixing step in the pool. Imagine the same profile
repeated side by side in every horizontal direction and continued
periodically in depth. The velocity is constant
along each horizontal plane, so advection vanishes. Viscosity
alone changes this unforced Navier–Stokes shear.
Freeboard runs the decay briefly at each place and takes the
two averages again. The two seconds above belong to the saved
column alone.

**Do the two averages settle the turn?** Try a new column.
Start with $\tfrac12\cos x-\cos 3x$. Add the derivative of
$q(\sin 3x+\sin 5x)$. This primitive vanishes at the surface,
the middle and the bed. Both initial layer averages stay
fixed at $\sqrt2/(3\pi)$ above and $(10-\sqrt2)/(3\pi)$
below. Both point forward. Can we keep the integral of
the squared speed too?
By orthogonality we need
$$
 (-1+3q)^2+(5q)^2=1.
$$
Besides zero this gives $q=3/17$. Compare the two profiles
$$
 \tfrac12\cos x-\cos 3x,\qquad
 \tfrac12\cos x-\tfrac8{17}\cos 3x+\tfrac{15}{17}\cos 5x .
$$
In local time $\tau$ each cosine of frequency $j$ acquires
the factor $e^{-j^2\tau}$. At the surface $x=0$ multiply
both velocities by $e^\tau$. The first becomes
$1/2-e^{-8\tau}$, changing sign at $\tau=(\log 2)/8$.
The second stays at least $1/2-8/17=1/34$.
The choice of two cosines mattered.

The pool also uses the fitted two cosines at the cell faces.
For momentum perpendicular to a shared face it averages the
square of that velocity component in each half. Even where
opposing currents average to zero, their squares can still
contribute. The passage between cells is a numerical approximation.

### 2.4. One worn tile

The return stroke follows the middle of the pool. At two points
equally far to either side, should the water be moving equally
fast in opposite directions along the far wall?

Near the ladder a crack marks the glaze of the far wall.
The wall stays sealed. A scuff on the floor below it changes
the mixing. Over this one square, about $5$ cm across, the
two decay rates increase by $10\%$. The floor stays level.

Start the return at $1.35$ seconds. At $2.5$ seconds add the
signed surface velocities along the wall in columns $17$ and
$174$ of $192$, counted from zero. Use rows $1$ and $2$,
counting from zero at the far wall.

In the row crossing the scuff the two signed readings add to
$+0.194$ mm/s. One row farther in, **both tiles are ordinary**.
The sum there is still $+0.007$ mm/s. Water arriving at those
tiles has changed. With ordinary glaze throughout, both sums
vanish to rounding precision. Both pools spill 8.618 litres by
3.5 seconds.

**Keep only the difference in mixing.** Give the second column
the first one's depth and the opposite velocity at every height.
Keep its own mixing rate. Let the two saved columns coast alone.

After zero, one and two seconds the sums in mm/s are
$0$, $+0.357$ and $-0.536$. With equal
rates the sum would always be zero, whatever the starting profile.
With these two rates each cosine contributes to the mismatch.
Doubling the wait multiplies each contribution by the sum of
its two decay factors. That multiplier is smaller for the fast
cosine. So the exact sums at one and two seconds determine both
starting amplitudes.

### 2.5. Will a resting cell move?

Two taps land eight cells to either side of a station along
the length of the pool. Move one tap two rows towards the near
wall. After three ticks the station is still at rest. Compare
moving the right tap with moving the left.

For the two neighbours along the long side, record depths
and unsigned speeds in that direction for each layer.
Sort the rows by depth. The two tables agree. We have lost
which neighbour is which and which way each layer moves.

**First the long side.** The fourth tick starts with this
sweep. Write $H$ for the resting cell's depth. For a neighbour
of depth $h$, fit the normal velocity $u$ as in §2.3, positive
towards the station. The momentum flux pushing in is
$$
 \frac12\left(h\overline{u^2}+\frac g2(h^2+H^2)+c h\bar u\right),
$$
where bars average over depth. Use the larger wave speed $c$
of the two cells. Each uses $\sqrt{gh}$ at its own depth plus
the larger absolute layer velocity. Each neighbour has four
possible pushes, one per choice of signs. Test all sixteen
pairs in both placements. Among the 32 choices the smallest absolute
momentum at the station, depth times mean velocity after
this sweep, is about $2.87\times10^{-6}$ m²/s. Moving the
right tap gives positive momentum, moving the left gives
negative. With the taps in line the change vanishes.

**Then the short side.** Keep the right tap displaced. In
the next row turn both layers of the cell facing the station
towards it at speed $\sqrt{0.125}$ m/s. Give their velocity
along the long side the values $+0.25$ and $-0.25$ m/s in
separate trials. The first sweep gives the same momentum
each time. After the second sweep and mixing, the surface
velocity along the long side has opposite signs. Set the
component to $-0.16587825957$ m/s instead. The surface reading
is within $10^{-12}$ m/s of zero. One tick later it is
about $+0.00636$ m/s.

### 2.6. A current one cell away

Set both layers of one row moving along a stretch of $64$
cells at $0.4$ m/s. One row over, three stations are at rest.
The two outside stations are twelve columns in from the first
still cells beyond the ends of the current. What will they
feel first?

At all three stations the mean velocity across the current
stays zero through tick eleven. On tick twelve the outside
stations move across the current in opposite directions.
The middle one is still at rest.

**Why wait?** Beside a uniform stretch the water is
level. The pressures balance and neither layer crosses
from one row to the next. In this run each tick takes
one sweep along the pool and one across it. Each sweep
along the pool lets a change at either end reach one
column farther in. Move the two stations a column
closer to those ends, keeping the current fixed.

On tick eleven the mean velocity at the left station changes
along the current while staying zero across it.
This tick sweeps across the pool first. In the last
sweep water passes to the left through the outer face
of each station, in both layers. The right station
receives water already moving across the current.
The left station sends out its own water. It can lose
depth while keeping both transverse velocities zero.
On tick twelve the transverse mean there is negative.

**Change only the clock.** Return to distance twelve.

From 120 to 960 ticks per second, the first nonzero
reading at the left station stays on tick twelve. Its
time falls from 0.100 to 0.0125 seconds. At the fastest
clock this reading is about $-10^{-16}$ m/s, small
enough to worry about rounding. Wait instead for a
speed across the current of at least 1 mm/s.
The wait then falls from $0.150$ to $0.125$ seconds.
Which wait would we notice in the pool?

### 2.7. Do the currents run together?

Two neighbouring rows are moving along the pool.
At the end of six tenths of a second, are their
surface currents going the same way?

A probe starts on the first row and finishes halfway
to the second. It reads the speed along the pool
without the sign, every tenth of a second including
both endpoints. Try two runs with different initial currents.
The readings agree to rounding. Yet the product of the two
signed surface velocities at the finish is negative in the
first run and positive in the second.

**Keep the dates and move the probe.** The second probe starts
and ends at the same places but stays closer to the first row
in between. On this path the seven speeds determine the product
in exact arithmetic.

**Why can that work?** Here the water stays level
at both stations. Until the ends of the currents
can affect them, both columns follow the two decays
of §2.3. Divide out the slower decay and use the
fraction $z$ of the change in the ratio of the two
decays as a clock, from zero to one. Each signed
reading now follows a line, say $a+bz$ and $c+dz$. In the
first run $(a,b,c,d)=(0.06,-0.24,0.12,0.08)$ in m/s.

The first probe mixes them in proportions $1:z$.
The middle term depends only on $b+c$. In the second
run we increased $b$ by $0.19$ and reduced $c$ by
the same amount. Even a signed reading on this path
would agree at every date in the column calculation.

The second probe uses $1:z^2$. Undo the averaging by multiplying by
$1+z^2$. The speed now gives $|a+bz+cz^2+dz^3|$.
At any one date either sign fits. Can we choose
the sign afresh at every date?

The square has degree at most six. Seven values
fix it. If two cubics $P,Q$ have this square, then
$(P-Q)(P+Q)$ is the zero polynomial. One factor
must vanish identically. The same choice of sign
works for the whole run. Reversing both currents
together leaves their product unchanged.

### 2.8. Does the middle of a white stroke travel with the water?

Make two waves meet. On the line $x=5$ move two fingers from
$y=0.72$ and $4.28$ metres to $2$ and $3$ respectively in
$0.2$ seconds. At tick 67 choose a white stroke near the collision.
Put a loose speck exactly halfway between its tips. At tick 83
will it still be halfway between them?
Use the coordinates in the pool. What would you expect if
all three points saw the same current at every step?

**From hand to water.** The browser admits up to 75 milliseconds
per frame, in ticks of $1/120$ second. It clips up to two finger
paths to the last drawn surface and projects each wet stretch
onto a fixed horizontal plane. A short tap can give a radial kick.
A push favours the upper layer. The two fingers draw on
shared allowances for impulse and positive work. Turning and
resting replenish them.

On a $192\times96$ grid the pool stores depth $h$ and, in each
horizontal direction, $hm$ and $hs$. Here $m$ and $s$ are the
mean and half-difference of the two layer velocities. At unit
density the layer momenta per unit area are $h(m\pm s)/2$.

The sweeps alternate order by tick, short side first on
the first tick. Each layer carries its donor's tangential
velocity across a face. Shorten the substep until the wave
speed times its duration is at most $0.76$ cell widths in
both sweeps. After each sweep the thicker layer sends its
surplus at its velocity just after transport to restore equal
depths (§4.6). After each accepted pair the upper layer can
spill over a free outfall. The columns then mix at their
new depths.

**What travels.** A seeded draw picks places for white strokes
using the slope, rise, convergence and opposition between the
surface and the bulk. Each tip moves separately. Before mixing,
take the surface momentum averaged over the mixing interval
in each neighbouring column. Interpolate these averages at the
old tip, divide by the interpolated depth and multiply by the
duration. Apply this displacement to the tip. A loose speck takes
the same step at its own position.

The renderer joins the two tips afresh. A stroke expires on a
timer or when either tip leaves the pool.
[The replay](https://github.com/Protonk/a-pulso/blob/30e34edad0f247e38972788f395aca36faa3fea9/examples/freeboard/traces.mjs)
follows stroke $1100$.
The speck starts near $(4.80564,1.88224)$ metres. Sixteen ticks
later it is **0.028 millimetres** from the new midpoint in pool
coordinates. In a uniform current the three displacements agree,
even if the flow reverses.

**On the deck.** Escaped water lands in a shallow film,
updated every third tick of the pool. Sixteen
samples around the floating ring drive its lift, drift and turn.
The ring exerts no force on the film. In the pool the beads fixed
to the hoop of §2.2 exchange impulses with the water.

### 2.9. Can a push speed up the surface and take energy out?

Seal a strip across the pool. Start at rest with the surface
eight centimetres high at the ladder wall and eight low at
the opposite wall. With $64$ depth modes, at $1.63$ seconds
the surface halfway across moves away from the ladder wall at
about $11.16$ mm/s.

Push through depth like the first cosine in §2.3. Add $10$
mm/s to its amplitude. The surface now moves at $21.16$ mm/s.
Yet the push took energy out. At that instant the first cosine
alone had contributed $-12.51$ mm/s. Where did the other currents
come from?

**One wave across the width.** Write $x$ for distance across
the strip and $z$ for depth below the resting surface. Put
$W=5$, $H=1.12$ metres and $k=\pi/W$. Use the linear hydrostatic
equations with vertical viscosity alone. The bed holds the
water still and the surface has zero shear. Take the rise and
horizontal speed to be
$$
 \eta=A\cos(kx),\qquad
 u=\sin(kx)\sum_{j=1,3,\ldots,2n-1}U_j\cos(j\pi z/(2H)).
$$
Neither wall passes water. The depth mean of cosine $j$ is
$b_j=2\sin(j\pi/2)/(j\pi)$ and its mean square is $1/2$.
The pressure acceleration $-g\eta_x$ is constant through depth.
Project it onto the cosines. **Every odd mode receives a share.**
With $g=9.81$ and the resting slow rate $r=0.09$, conservation
of water and the projected velocity equation give
$$
 A'=-Hk\sum_j b_jU_j,\qquad U_j'=2gk b_j A-rj^2U_j.
$$

For this wave use twice the horizontally averaged energy per
unit density, $E=gA^2/2+H\sum_j U_j^2/4$. The terms coupling
the rise to the current cancel in its derivative. It falls at rate
$Hr\sum_j j^2U_j^2/2$. A push changing $U_1$ by $J$ changes
$E$ by $(H/2)J(U_1+J/2)$. Our positive push brakes the first mode.

**Undo it before letting go.** At the same date add $10$ mm/s,
then subtract it without letting time advance. Reverse the order.
Both pairs restore the wave. Add only the positive work. The
first order costs about $0.000042$ and the second
$0.000098$. For signed works $a,b$ the cost we lose by
recording only $a+b$ is $(|a|+|b|-|a+b|)/2$, the overlap
of $a$ and $-b$ in §4.5.

**Follow a tip.** Between pushes an interior tip satisfies
$(\log\tan(kx/2))'=k\sum_j U_j$. Integrating the matrix
exponential from the last intervention gives its position
without visiting any intervening dates.

**Can further modes reverse the answer?** In the equations above
$k b_j=2(-1)^{(j-1)/2}/(Wj)$. The factors of $\pi$ have gone.
[An integer check](https://github.com/Protonk/a-pulso/blob/a99ddb3d5db77ed332c175e29ccb793ca59eded4/examples/freeboard/certify-strip.mjs)
encloses the exponential at $1.63$ seconds with $A(0)=0.08$
and all velocities initially zero. At mid-pool the 64-mode
surface speed exceeds $11.15$ mm/s and $U_1$ is below
$-12.51$ mm/s. For every longer list the
[error estimates](https://github.com/Protonk/a-pulso/blob/a99ddb3d5db77ed332c175e29ccb793ca59eded4/examples/freeboard/sealed.md)
give a surface speed above $6.78$ mm/s and $U_1$ below
$-11.97$ mm/s. The push still takes energy out.

This strip has a uniform bed and keeps one horizontal frequency.
The layer exchange and nonlinear transport of §2.8 are absent.
The periodic solution of §2.3 supplies the decay rates. It
does not supply the full motion in the walled pool.

### 2.10. Did we ever reach the rim?

At one second both waves below are short of the rim. Both
started level. Use the sealed strip of §2.9. Draw a line on
each end wall $34$ cm above the resting surface. We want to
know whether either wave has touched a line.

**Hide a current.** Take the speeds of the first five odd modes
in m/s from either row and put all remaining modes at rest.
$$
\begin{array}{c|rrrrr}
 &1&3&5&7&9\\ \hline
 +&0&0.6&1&-0.7&-0.9\\
 -&0&-0.6&-1&0.7&0.9
\end{array}
$$
Read the surface speed, then the two half-depth averages.
All three are zero in both rows. For the whole depth weight
the columns in proportion to $1,-1/3,1/5,-1/7,1/9$. For the
upper half use $1,1/3,-1/5,-1/7,1/9$. The energies agree too.

Now give both the same push, changing $U_1$ to $1.56$.
The work agrees. All four readings still agree. Even $A'$ and
$A''$ agree just after the push. To check this, subtract the
minus row from the plus row. While the elevation differences
vanish, each differentiation multiplies the speed differences
by $-rj^2$. Weight these differences by $-Hk b_j$ and add.
With zero, one and two such multiplications the answers are
$0,0,2.22953472$. The last is $A_+'''-A_-'''$ at launch.

The minus row reaches the line between $0.66$ and $0.68$
seconds. The plus row stays below $33.3$ cm throughout the
second. This holds for every finite list of at least eight modes.

**How much did we leave out?** Write $R=\sqrt{2E(0)/g}$.
Then $|A|\le R$. Integrating the equation for each extra
speed from zero gives $|U_j|\le 4gR/(Wrj^3)$. Its contribution
to $A'$ is at most $8HgR/(W^2rj^4)$. The odd tail of $j^{-4}$
after $n$ modes is at most $1/(6(2n)^3)$ by integrating over
intervals of radius one.

Subtract the short calculation from the retained part of the
long one. The extra rows supply a term $F$ in the elevation
equation. For the energy $D$ of the differences the pressure
terms cancel again, giving $D'\le g|\Delta A|\,|F|$.
Since $g|\Delta A|^2\le 2D$, integrate the bound on the
derivative of $\sqrt{2D/g+\varepsilon}$ and let
$\varepsilon$ decrease to zero. Thus
$$
 |\Delta A(t)|\le\int_0^t |F(s)|\,ds
 \le \frac{8HgRt}{6W^2r(2n)^3}.
$$
For eight modes this costs less than a millimetre through one second.

[The rational check](https://github.com/Protonk/a-pulso/blob/a99ddb3d5db77ed332c175e29ccb793ca59eded4/examples/freeboard/rim.py)
encloses the eight-mode exponential and uses
$|A'|^2\le 4HE(0)\sum_j(kb_j)^2$ between readings.
Scale the speeds and the line height down together and the
answer persists. The walls stayed sealed. How much water
would leave through an open weir is a further question.

### 2.11. How much leaves now?

Cut a weir at the $34$ cm line on the **right** wall. Keep
the left wall sealed. Repeat both pushes of §2.10 with $240$
samples per second after launch.

By one second we have collected
$0$ millilitres per metre of outlet for the plus row and $188.22$
for the minus row. In both runs the weir is dry at that reading.
Go back to sample $190$, at $19/24$ seconds. The minus row
is discharging about $0.001367$ m²/s. Its surface is $0.424$ mm
below the level we would have found with the wall sealed.
How much of this difference comes from what is leaving **now**?

**Follow the incoming wave.** Keep the $64$ odd depth modes
of §2.9. Once water can leave, one horizontal sine will no
longer do. It would give zero velocity at the weir. Let each
speed $U_j$ depend on position and time. With the same depth
averages $b_j$, write $Q=H\sum_j b_j U_j$ for rightward flux.
In the linear interior
$$
 \eta_t=-Q_x,\qquad (U_j)_t=-2g b_j\eta_x-rj^2U_j.
$$
Move to the right at speed $c=\sqrt{2gH\sum_j b_j^2}$,
about $3.31$ m/s. On a $C^1$ stretch the spatial derivatives
cancel in the change of $P=Q+c\eta$ along this path. Its rate
of change is $-H\sum_j b_j rj^2U_j$. Follow it up to the wall.

**Hold the arrival fixed.** There $Q=q$, the outward discharge.
The surface stands at $(P-q)/c$ above rest and the wave sent
back carries $c\eta-Q=P-2q$. For crest height $h$ above rest
we use the free outfall law
$$
 q=\kappa\left[\frac{P-q}{c}-h\right]_+^{3/2},\qquad
 \kappa=\sqrt g\,(2/3)^{3/2},\qquad [v]_+=\max(v,0).
$$
As we increase a trial $q$ from zero the right side falls
or stays fixed. There is one answer, positive just when
$P>ch$. At sample $190$ the present drop $q/c$ accounts
for $0.413$ mm. Omit it at the same arrival $P$ and we would
predict $0.001466$ m²/s, over $7\%$ too much.

This calculation takes the arrival as given. What must we
keep to compute it?

### 2.12. What did every finite list miss?

Put the crest $12$ cm above rest. Start the water level
at that height on the right, hence $12$ cm low on the left.
Keep only the first depth mode and set $U_1=0.9$ m/s.
How much does the surface drop per unit discharge in the
first ten microseconds?

At launch the discharge is zero and the quotient undefined.
One step of $10^{-5}$ seconds later we read $0.33509$ s/m,
close to $1/c$ for this depth mode.
[Repeat the calculation](https://github.com/Protonk/a-pulso/blob/39af071b3055c7d08c318fa8e137ed20301d8334/examples/freeboard/opening.mjs)
with the mean and $512$ horizontal cosines for the response
to discharge. The reading falls to $0.00082$ s/m.

**Which limit comes first?** Prescribe a release and measure
the drop from the sealed level at the weir. In a Laplace
transform, weighting time $t$ by $e^{-st}$ with $s>0$, the
transformed drop is the transformed discharge times a factor
$Z$. For any finite number of odd depth modes as in §2.9 put
$$
 D(s)=2gH\sum_j\frac{b_j^2}{s+rj^2},\qquad B(s)=1/\sqrt{sD(s)}.
$$
[Solving across the strip](https://github.com/Protonk/a-pulso/blob/87a0ecf281f947fd59f9a960d97a672c917797bf/examples/freeboard/wall.md)
gives the first factor below. Stopping at horizontal cosine
$L$ gives the second.
$$
 Z=B\coth(WsB),\qquad
 Z_L=\frac1{Ws}+\frac2W\sum_{m=1}^L
 \frac1{s+D(s)(m\pi/W)^2}.
$$
As $s$ decreases to zero both factors multiplied by $Ws$
tend to one. At each fixed $s$, $Z_L$ tends to $Z$ as we
lengthen the list. But let $s$ grow first. Each fixed list
gives zero in the limit, while $sD(s)\to c^2$ gives $Z\to1/c$.

**Read it at first opening.** In continuous time suppose the sealed excess
$S$ above the crest satisfies $S(t)/t\to\alpha>0$ as $t\downarrow0$.
Write the drop as $a q+J$, with $a=1/c$ for all horizontal
waves and $a=0$ for each fixed list. The remaining density
is continuous with positive value at zero. With no earlier release,
$q\le\kappa S^{3/2}$ there, giving $J=O(t^{5/2})$ by integration.
Thus $q\sim\kappa(\alpha t)^{3/2}$ and
$$
 \frac{S-(q/\kappa)^{2/3}}{q}=a+J/q\longrightarrow a.
$$
The shortfall from $\kappa S^{3/2}$ is quadratic in $t$ for
all waves and cubic for a fixed list. Use the actual sealed
excess here. Its curvature can hide the cubic term.
At a reopening an old release can still lower the surface.
The same quotient then exceeded $500$ s/m in the linked test.

### 2.13. When does a release come back?

At sample $190$ in §2.11 we still have about $0.011$ mm of
drop to explain. Could a signal from the first release
have reached the opposite wall and returned?

The journey takes at least $2W/c$, about $3.022$ seconds.
We are less than a second from launch.
Even with a strip extending indefinitely to the left, the
past discharge would still affect the level here. Currents
through the depth lose speed at different rates.

**Separate the paths.** Expand the factor in §2.12 as
$$
 Z=B+2\sum_{m\ge1} B e^{-2mWsB}.
$$
The first term describes what happens without a return.
In time it gives $q/c$ and a weighted integral of earlier
discharges. Each further term adds the effect of travelling
$2mW$ metres. Both parts lower the surface for outward
discharge. [The calculation](https://github.com/Protonk/a-pulso/blob/87a0ecf281f947fd59f9a960d97a672c917797bf/examples/freeboard/wall.md)
gives positive weights and no contribution from a path of
length $\ell$ before the delay $\ell/c$.

By sample $916$ the weir is dry. The local memory accounts
for only $0.0029$ mm. The return accounts for $0.359$ mm.
The water that left has stayed out. What came back is the
disturbance that its departure sent across the strip.

**How sharp is the return?** Remove the delay factor
$e^{-2Ws/c}$ from the first return. At large $s$ only
weight at the leading edge survives. Since
$s(B-1/c)\to M=gH\sum_j b_j^2rj^2/c^3$, we get
$(2/c)e^{-2WM}$ multiplying $q(t-2W/c)$. The rest samples
older releases. We get $0.00051$ s/m in the continuous model
and $0.01990$ in the time approximation before interpolation.
With $256$ depth modes the continuous coefficient is below
$10^{-12}$ s/m. The [sampled return](https://github.com/Protonk/a-pulso/blob/b8239e55ca7b8f219c4cdf94590e0c4bc6a0faa3/examples/freeboard/wall.mjs)
still lowers the surface by over $0.4$ mm at its peak.

**Omit the trip.** In [a one-mode trial](https://github.com/Protonk/a-pulso/blob/39af071b3055c7d08c318fa8e137ed20301d8334/examples/freeboard/telegraph.mjs)
start with a level surface, $U_1=0.9$ m/s and $h=0.12$ m.
At $4.2$ seconds we read $0.01052$ m²/s. Omit only the
reflected signal and the discharge rises to $0.01967$ m²/s.

### 2.14. Count the water twice

Collect the discharge for five seconds. Now measure how far
the surface has fallen below the sealed wave across the
whole strip. Do the two amounts agree even after reflection?

**Take a coarse clock.** Repeat the minus launch of §2.11
at $20$ samples per second. Read the drop at the centres
of five equal intervals and multiply their sum by the interval
width. Then use fifty.

We estimate $174.30$ and $187.89$ millilitres per metre.
The outlet records $187.90$. It joins the discharge samples
by straight segments and adds the areas of the trapezoids.
Call the accumulated amount $V(t)$, zero up to launch.

**Where did we put each release?** The strip keeps the dated
discharges. It reconstructs a station when asked. At fixed
time $t$ transport copies of $V$ along a path of length
$\ell$, with weights $P_k(\ell)$ for extra delays of $k$
steps of length $\Delta$. Write
$$
 T(\ell)=\sum_{k\ge0}P_k(\ell)V(t-\ell/c-k\Delta).
$$
At zero distance we have $T(0)=V(t)$. The path contributes
$-T'(\ell)$ to the surface drop. Moving the date gives
the discharge divided by $c$. Changing the weights brings
in the **mean** discharge over the preceding step.
[The weight rule](https://github.com/Protonk/a-pulso/blob/87a0ecf281f947fd59f9a960d97a672c917797bf/examples/freeboard/wall.md)
gives this derivative relation.

At position $x$ the first two distances are $W-x$ and
$W+x$. As we cross the strip these cover $[0,2W]$ once.
Integrating the two drops gives $T(0)-T(2W)$. The next pair
gives $T(2W)-T(4W)$. Go on until the travel time reaches
$t$, where $T$ vanishes. In exact arithmetic the integral
counts $V(t)$ exactly once.

**Did we get the right volume?** At $20$ Hz even perfect
agreement would give too little. For this launch and the
$34$ cm weir, [a separate enclosure](https://github.com/Protonk/a-pulso/blob/39af071b3055c7d08c318fa8e137ed20301d8334/examples/freeboard/wall-volume.py)
puts the volume in the continuous model between $188.07$ and $188.34$
millilitres per metre. This uses the positive response of
§2.13 and holds for every finite list of at least $64$ depth
modes with the additional speeds initially zero.

**Could both counts miss water?** Raise the crest to
$0.34903$ m. At $60$ Hz every sample in the first second
is dry. Halfway between samples $47$ and $48$ the sealed
right surface is $24$ micrometres above the crest.
At $240$ Hz three samples discharge. At $960$ Hz twelve do.

### 2.15. What if the release changes sign?

The weir only lets water out. Run two waves past it.
Which one discharges faster? The answer can change from
one sample to the next. To compare the two runs we need
the response to a **signed** difference in discharge.

**Keep six samples.** Put $+1,-1,+1,-1,+1,-1$ a round trip
apart, zero elsewhere. Use one depth mode and forty steps
per trip. Write $w_i$ for the drop at the weir $i$ steps
after a unit sample. The work sum is
$$
 \sum_{j=0}^{5}(6-j)(-1)^j w_{40j}.
$$
Multiply each signed sample by the drop at its date and
add. Six samples contribute at delay zero. Five pairs
are one trip apart and have opposite signs. Four are two
trips apart and have the same sign.
If we discard the history from two trips back and earlier,
we get $-0.880$. Keep it all and we get $+0.248$.

**How far can two runs separate?** For a list $e$ write $Ke$
for the drops obtained with all the weights. Use the first
$n$ odd modes and the linear interpolation of §2.14. For
every fixed step $\Delta>0$ the
[work estimate](https://github.com/Protonk/a-pulso/blob/87a0ecf281f947fd59f9a960d97a672c917797bf/examples/freeboard/signed-work.md)
gives, for every nonzero finite list starting after launch,
$$
 \sum_i e_i(Ke)_i-\frac{\Delta}{2W}\left(\sum_i e_i\right)^2>0.
$$
For $r\Delta\le1/4$ the difference is at least
$$
 \sigma\sum_i e_i^2,\qquad
 \sigma=\frac{1}{c\pi^2}\min\left(1,\frac{Wr}{c\pi}\right).
$$
Take $e$ to be the difference of discharges and $s$ the
difference of sealed elevations. The actual levels differ
by $s-Ke$. Higher water at the same crest cannot give less
discharge. Thus $e_i(s_i-(Ke)_i)\ge0$ at every date.
Sum and apply Cauchy–Schwarz. The root mean square discharge
difference is at most the root mean square sealed difference
divided by $\sigma$.

The bound concerns the sampled drops in exact arithmetic.
The linked calculation also tries a drive that changes direction
between samples. Integrating its product with the drop can give
negative work even when the sampled work is positive. The physical
power leaving the strip uses the actual level.

### 2.16. What can we carry back to the pool?

Aim a stroke at a corner. In two pools from rest sweep from
$(6.8,1.8)$ to $(9.5,4.5)$ metres in $0.45$ seconds. Keep
the two layers of §2.8. Give one pool the immediate drop
from the strip. Count the litres over all four walls by $1.5$
seconds. Which changes the spill more, changing the outlet or
halving the tick?

**Change one reading.** The ordinary pool reflects the wave in
two sweeps. At a wet face let $d$ be the depth after those sweeps
and $e=d-1.46>0$ the excess in metres. The ordinary outlet uses
this entire excess. In the other pool freeze the local speed at
$c=\sqrt{gd}$ and solve for the discharge per metre $q$ using
$$
 e_*=e-q/c,\qquad q=\sqrt{8g/27}\,e_*^{3/2}.
$$
We use the reflected depth as an estimate of what the sealed
wall would see. The sweeps already carry the earlier releases.

At a corner both faces use the same head and share the available
water. Each takes its own outward speed $\sqrt{2ge_*/3}$ and the
upper current along its wall. Limit their combined loss of depth
$l$ to $\min(e,d/2)$.

**Who replaces the lost water?** Write $A,B$ for the upper and
lower momenta per unit area in one direction, taking density
one. Let $p$ be the momentum carried away through both faces.
The lower current supplies half the lost depth at speed $2B/d$.
The resulting momenta in that direction are
$$
 A'=A-p+Bl/d,\qquad B'=B-Bl/d.
$$

At 120 ticks per second the two readings are $15.939$ and $13.768$
litres. At 240 they are $11.780$ and $10.312$. The change with the
clock is larger than the difference between outlets.

**Let the water answer back.** In [the moving contact test](https://github.com/Protonk/a-pulso/blob/0fa4ad38bbbde8fbf81b3a4108b34f251178b7ce/examples/freeboard/outlet.mjs)
couple the powered hoop of §2.2 at $(7.9,2.9)$ from $0.5$ seconds
and free its axle at $0.75$. From $0.70$ to $0.95$ sweep from
$(9.5,4.5)$ to $(8.1,4.7)$. At 120 ticks per second the pools
lose $2.811$ and $2.532$ litres. Even the final angular speeds
differ slightly. The same hand path and motor commands now meet
different water. At 960 ticks per second the losses are $0.801$
and $0.736$ litres. These trials leave open how accurately the
one-dimensional wall law describes a corner.

### 2.17. What we lie about in Freeboard

In [the pool](https://protonk.github.io/a-pulso/freeboard/)
push two waves towards one another. As they pass, pick a white
stroke. Does it stay on the ridge? Press **Reset** and try
again.

**The ridge.** Take the collision in §2.8. In column $93$,
counting from zero, look for the highest cell on the far half
of the pool. From tick $67$ to tick $83$ that maximum moves
from row $34$ to row $24$, towards the far wall. Over the same
interval one tip of stroke $1100$ moves the other way, from
$y=1.892$ to $1.932$ metres. The rise above rest at the tip
falls from $96$ to $2$ mm. We light the stroke at a chosen
instant and let it age. Its brightness is no gauge of the
water underneath it.

**The water.** Only the two tips have trajectories. We draw
the join. Even a tip follows the surface we *fit* to two
layer averages. In §2.3 a third cosine changes the sign at
the surface while preserving both averages and the energy.
The periodic shear justifies the decay of a chosen profile
in isolation. It leaves open how to fit one after transport.
Horizontal smoothing here comes from the numerical fluxes.

**The spill.** Push towards a corner. A sheet breaks into
drops. How much went over? For the flight we combine all releases
through one face in one tick into a single packet, averaging
the velocities by volume. We draw connections between nearby
paths and choose where to break them. On landing the packet
gives its water and horizontal momentum to the film on the
deck. The loose ring can move without disturbing that film.

The rim itself is a choice. We reflect first and let the full
excess drive the outflow (§2.16), even if water is already
piling up outside. Nothing on the deck pushes back into the
pool. A convincing sheet cannot settle which outlet to use.

### 2.18. What we lie about in Waterworks

Run [Waterworks](https://github.com/Protonk/a-pulso/tree/main/waterworks)
without a display. Start with the moving hoop and two strokes
of §2.16 in the ordinary pool at $120$ Hz. **Remove the first
hand push of the second stroke.** Will more water have left
by $1.50$ seconds? What does it mean to leave everything else
alone?

**The same future.** At the start of tick $84$ ($0.70$ seconds)
the hoop acts first. Keep that action. Omit the hand push.
From tick $85$ replay the old additions to cell momenta in
their recorded order. By tick $90$ the edited run has spilled
$4.260$ mL less. By tick $91$ it has spilled $7.072$ mL more.
At tick $180$ the difference is $+666.119$ mL.

Now let the hoop and hand respond to the changed water from
tick $85$. The difference at the same deadline is $+294.885$
mL. A replay can hold the pushes fixed or follow the commands
that produced them. The two questions already part company
at the next contact. The [Impulse test](https://github.com/Protonk/a-pulso/blob/main/waterworks/impulse_test.js)
checks the preparation up to that choice.

**The same face.** Restore the push. Keep the commands at
$120$ Hz and request four water steps per contact interval.
In the [eight-slab basin](https://github.com/Protonk/a-pulso/blob/main/waterworks/CONTEST.md)
compare keeping the velocity in each slab with refitting two
cosines from the half averages after every accepted step.
Both runs spill first at face $460$ on the near wall. By
$1.50$ seconds one has lost $0.250$ litres and the refit
$1.364$. The first face alone hides the difference.

**The same water.** Stop the ordinary run at tick $72$
($0.60$ seconds) before either contact. Detach both. Keep
the five fields, loss so far, clock and next sweep direction.
[Excursion](https://github.com/Protonk/a-pulso/blob/main/waterworks/excursion.ml)
tests for depth strictly above the crest after each accepted
pair of sweeps, before discharge. Five more ticks of silence
leave the answer through $1.50$ seconds unknown. On the sixth,
three faces on the right send $0.807149$ mL over the ordinary
$1.46$ m rim. Raise it to $1.62$ m. From the same saved water
we collect $29.234$ mL by the deadline at $120$ Hz, $0.474$
at $240$ Hz and zero at $480$ Hz.

**Where did it come from?** In [Contrast](https://github.com/Protonk/a-pulso/blob/main/waterworks/contrast.ml)
mark the water at tick $72$ with a $1$ mg disk of radius $1$
cm centred in upper cell $(191,65)$. The first three sends
at the ordinary rim carry $0.235$ micrograms. Move the disk to
$(182,86)$ near the end of the first stroke and they carry
none. We spread dye uniformly within each half-cell and move
it with the water, including the exchange that restores equal
depths. We lose the path within the cell.

Can a drop cause a spill without going over? Start from rest
with the rim closed. Put $1$ mg/L in the upper half of the
far-wall cell $(85,0)$. A sensor there lowers the whole rim to
$1$ m for the next test if the concentration is positive.
Lane $90$ on that wall sends $30.760$ mL with none of the trigger dye.
Withhold the drop and the rim stays closed. Withhold it but
replay the recorded openings and the same water leaves.

## 3. Methodology and replication

**What to check.** For §1 choose a claim and try weakening one
hypothesis. Locate the statement that uses it. For §2 predict
a reading, then change one input while keeping the others fixed.
State the clock, the observation and which contacts will respond.
The same recorded pushes can require different work in different
water. A failed prediction can locate an assumption even when
the calculation is exact.

### 3.1. Check the proof and rebuild the paper

The repository contains the Lean library,
a client that prints the formal statements in the order of the
argument, Freeboard and this manuscript. With Git and
Elan installed, start in a directory where you want a fresh copy.

~~~
git clone https://github.com/Protonk/a-pulso.git
cd a-pulso
lake build
lake build Toromi.LifetimeLatticeBound
lake env lean -DwarningAsError=true paper/Check.lean
~~~

Allow network access on the first run. The toolchain file specifies
Lean 4.33.1. Lake fetches the pinned unforced library. The first
build checks the proofs in the local modules. The separate lattice
bound is imported directly by the paper client.

**Verify a claim.** For example, does the proof of a speed bound
assume that the replay gets to the time of observation? Open
`paper/Check.lean` at §1.9. Compare the
statements of `APulso.Thread.markers` and `APulso.Thread.marked_coast`.
The first takes a replay as input. The second supplies one.
Follow either name to its definition to read the proof. To see its
axiom dependencies, replace `#check` by `#print axioms` on that
line in a local copy. A successful build checks the formal statements.
Comparing their hypotheses and conclusions with the printed claim
is a separate part of verification.

**Rebuild the paper.** Run `python3 paper/build.py` with Pandoc,
XeLaTeX and Poppler installed. The font and package requirements
are in `paper/README.md`.

### 3.2. Run the water experiments

**Freeboard.** The first command checks the browser formulas
against the library. The second serves the pool locally.
Leave it running and use another terminal for the trials.
Open `http://127.0.0.1:8000/freeboard/` in a WebGL 2 browser.
Try §2.17. To compare a tip with the ridge and a speck, run
`node examples/freeboard/traces.mjs` with Node 24.

~~~
lake env lean --run examples/EmitWater.lean
python3 -m http.server 8000 --bind 127.0.0.1 --directory site
~~~

**Waterworks.** From the same checkout, run the headless trials
of §2.18. The first command uses Node 24. Its assertions give
the spill differences at each observation. The
others use OCaml 5, Dune 3 and Deno 2 on a little-endian
64-bit Unix host. Start in the repository root.

~~~
node --test waterworks/impulse_test.js
(cd waterworks && dune exec ./excursion.exe)
(cd waterworks && dune exec ./contrast.exe)
(cd waterworks && dune runtest)
~~~

For the two eight-layer runs, follow the [basin comparison](https://github.com/Protonk/a-pulso/blob/main/waterworks/CONTEST.md)
with four water steps per contact, once with `--refit` and once
without it.

**The earlier experiments.** To repeat the measurements in
§§2.1–16 with their original controls, use the
[lab edition](https://github.com/Protonk/a-pulso/tree/30e34edad0f247e38972788f395aca36faa3fea9).
From a full clone, open that revision in a separate directory.
Use Node 24 there.

~~~
git worktree add --detach ../a-pulso-lab 30e34ed
cd ../a-pulso-lab
for trial in check hoop scuff decision arrival crossing \
             traces wall signed-work outlet
do
  node "examples/freeboard/$trial.mjs" || break
done
~~~

To use the old players, serve this directory's `site` as above
after stopping the first server. On the same local host open
`/freeboard/?toys` for the console, `/freeboard/?strip` for
the sealed wave or `/waterworks/` for the interactive film.
The [prediction exercises](https://github.com/Protonk/a-pulso/tree/main/paper/onboarding)
can also be read without a running experiment.

## 4. Sources

**Unforced theory.** Adam, [*A two-sided certificate for a
Navier–Stokes lifetime observable*](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/paper/lifetime-observable.rst).
Toromi, revision
`21497d2c5f175259ac7baea1776362e619e45592`.

Toromi's first four sections give the reading at attained
times, its positivity criterion, the residual price and the
charge at a join (§1.1). We use the reference discount even
when the solution might miss the end of the reference.

The [formal library at the same revision](https://github.com/Protonk/toromi/tree/21497d2c5f175259ac7baea1776362e619e45592/formal)
supplies the periodic state and maximal flow, the restart laws and
the comparison estimates. Its [lifetime interface](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/Lifetime.lean)
gives the statements. §1.3 uses its heat equation and
[restart estimates](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/MildRestart.lean).
§1.11 uses its [energy](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/FlowEnergy.lean)
and [enstrophy](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/GlobalControlStretch.lean)
identities.

**Companion materials.** Adam, [*A pulso*](https://github.com/Protonk/a-pulso).
The [statement guide](https://github.com/Protonk/a-pulso/blob/0fa4ad38bbbde8fbf81b3a4108b34f251178b7ce/paper/README.md)
connects the printed steps to the source files.
[*Freeboard*](https://protonk.github.io/a-pulso/), its
[solver](https://github.com/Protonk/a-pulso/tree/b03b01ce3f118f47283dd5b4494c51d6e696e8d4/site/freeboard)
and the [experiments](https://github.com/Protonk/a-pulso/tree/b03b01ce3f118f47283dd5b4494c51d6e696e8d4/examples/freeboard)
supply the numerical examples in §§2.1–8.
The [sealed strip and independent checks](https://github.com/Protonk/a-pulso/blob/a99ddb3d5db77ed332c175e29ccb793ca59eded4/examples/freeboard/sealed.md)
give the separate linear experiments in §§2.9–10.
For §§2.11–16 see the [open wall](https://github.com/Protonk/a-pulso/blob/87a0ecf281f947fd59f9a960d97a672c917797bf/examples/freeboard/wall.md),
the [signed comparison](https://github.com/Protonk/a-pulso/blob/87a0ecf281f947fd59f9a960d97a672c917797bf/examples/freeboard/signed-work.md)
and the [corner trial](https://github.com/Protonk/a-pulso/blob/0fa4ad38bbbde8fbf81b3a4108b34f251178b7ce/examples/freeboard/outlet.md).
Opus 5.6 suggested the first-opening test and the frequency
comparison for signed work. For §§2.17–18 see the
[tracers](https://github.com/Protonk/a-pulso/blob/main/site/freeboard/traces.js)
and [Waterworks experiments](https://github.com/Protonk/a-pulso/tree/main/waterworks).

**Epigraph.** Bill Watterson, [*Calvin and Hobbes*, October 7, 1986](https://www.gocomics.com/calvinandhobbes/1986/10/07).

Beyond Toromi, §1 gives its own arguments. Here we
distinguish proofs we followed from later comparisons
and show which results the reader can take directly.

### 4.1. A reading, a message and a moving frame

**The reading.** Toromi points to [Lei and Lin](https://arxiv.org/pdf/1203.2699v3#page=4)
for the inverse-frequency norm and absorption by dissipation.
For small data [Bae (Theorem 1.3)](https://doi.org/10.1090/S0002-9939-2015-12266-6)
on $\mathbb R^3$ and [Ambrose, Lopes Filho and Nussenzveig Lopes
(Theorem 2)](https://arxiv.org/pdf/2205.12383v1#page=9) on the torus
use the square-root weight, following Lemarié-Rieusset.
The periodic result also gives a linear lower bound on
the radius of analyticity. For the short restart from
data of arbitrary size in §1.28.9 see the proof of
[Theorem 3 of Biswas, Jolly, Martinez and Titi](https://arxiv.org/pdf/1310.3496v1#page=17)
and §4.4.

For a relative of §1.1.2 see [Meng, Zhou and Liu,
(24)–(25)](https://arxiv.org/pdf/2311.15119v2#page=6)
and the [fixed-point identity in Proposition 24](https://arxiv.org/pdf/2311.15119v2#page=7).
Their Zubov–Koopman operator reads at the evolved state
and discounts for the intervening motion. They assume
global trajectories. In §1.3 we must also test for arrival.

**The message.** For two high frequencies making a fixed low
one in §1.5.4 compare [Bourgain and Pavlović, Section 3](https://arxiv.org/pdf/0807.0882v1#page=6)
and the [two-wave calculation of Cheskidov and Dai](https://arxiv.org/pdf/1212.3801v3#page=6).
Here the kick that brings out the low frequency identifies a return.

The table in §1.6.3 encodes one-way Equality.
[Roughgarden, Lecture 3, Theorem 1.1](https://theory.stanford.edu/~tim/w15/l/l3.pdf#page=2)
credits the public-coin bound to Yao. Label the five
returns by coordinate vectors. Two random inner products
modulo two as in that proof give independent uniform
two-bit colors. Send the return's color. Answer $e^{-x}$
for a match with the probe and $1$ otherwise.
For a fixed unequal pair success has probability $3/4$.
Equal pairs always succeed. For **all five probes** on one fixed return its color
must be unique. The probability drops to $(3/4)^4$.
Require accuracy on every return at once as in §1.6.3
and every coloring fails.

**The frame.** In §1.12 we follow [Tao's proof of Proposition 1.7](https://arxiv.org/pdf/1108.1165v4#page=38).
Assuming his unforced Conjecture 1.4, he obtains a smooth
solution for each horizon by choosing a linear frame velocity.
[Remark 6.2](https://arxiv.org/pdf/1108.1165v4#page=40)
explains, omitting details, how a rapidly growing nonlinear
velocity would give a single smooth solution on the half-line.
These frame arguments allow nonperiodic pressure (§1.12.9).
The [Clay errata to (8)](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf)
require periodic pressure, fixing the mean acceleration by the mean force.
With $g$ continuous in $H^5$ and $W_{-1}(g)$ integrable,
one constant acceleration per tolerance suffices for our
discounted comparison at all states, dates and stable tests.

### 4.2. Follow a coefficient

**A shear and its recording.** In [(2.1) on p. 674](https://doi.org/10.1007/BF01214424)
DiPerna and Majda extend a planar flow by a passive vertical velocity.
[Bardos, Titi and Wiedemann (proof of Theorem 5)](https://arxiv.org/pdf/1208.2352v1#page=4)
take the planar flow to be a shear evolving by heat.
In §1.7.1 we can also change the vertical force
without disturbing the planar flow. Independence of
height matters. Add $e_z\cos y$ to $e_x\cos z$ instead.
The new term immediately contributes $e_x\cos y\sin z$
to the horizontal equation. Projection leaves it alone.

**Which shell sets the rate?** The rows $(1,2j)$ of §1.11
form one [Fourier class in Li, Definition 1](https://arxiv.org/pdf/math/0010240v2#page=11),
for shear key $(0,2)$. Compare the Euler analysis of
[Dullin, Latushkin, Marangell, Vasudevan and Worthington](https://arxiv.org/pdf/1901.01367v3#page=4)
and the [viscous reduction in Vasudevan](https://arxiv.org/pdf/2011.02244v1#page=4).
Only $(1,0)$ lies strictly inside the shear circle in this
class. For this geometry
[Vasudevan's Theorem 2.9](https://arxiv.org/pdf/2011.02244v1#page=15)
gives linear instability of his normalized, maintained shear
at sufficiently small positive viscosity.

In [(II.9), (III.1) and Lemma III.1](https://arxiv.org/pdf/math/0010240v2#page=14)
Li uses the weight $|k|^{-2}-1/4$ on squared vorticity and
proves conservation on each class for linearized Euler.
Since $|\widehat\omega(k)|^2=|k|^2|\widehat u(k)|^2$,
multiplication by $-4$ gives just the weights $|k|^2-4$
on squared velocity in §1.11.6. On our class these begin
$-3,1,13,\ldots$.

In [(27)–(31)](https://arxiv.org/pdf/nlin/0201002v2#page=17)
Tran and Shepherd give the **nonlinear** balance for $J$. In (29) take
ordinary viscosity one and $\lambda_s=4$. Even a steady
force on $|k|^2=4$ cancels in the subtraction. Write
$d_k=|k|^2$. Their balance gives, for any $b$,
$$
 \frac12\frac{d}{dt}\big(e^{2bt}J\big)=
 -e^{2bt}\sum_k(d_k-b)(d_k-4)|\widehat u(k)|^2 .
$$
Their (30)–(31) take $b=4$, giving a square. Even the
wave at $(1,0)$ by itself would give strict loss.

In §1.11.6 the shear is free to decay. We take $b=1$.
On the lattice $(m,2j)$ there
is no squared length strictly between one and four.
The weight remains nonnegative and now vanishes on
**both** original shells. Strict loss detects a visit to
a higher shell. Admit $(1,1)$ and its weight would be negative.

**Who sends what?** [Kraichnan (pp. 514–515)](https://courses.physics.ucsd.edu/2017/Winter/physics216/Kraichnan-First%20DIA_W17.pdf#page=18)
distinguishes the ambiguity of a transfer between two modes
from the definite mean transport across a wavenumber cutoff.
For the triad $(-q,p,q-p)$ the [formulas
(2.7) and (2.11) of Dar, Verma and Eswaran](https://arxiv.org/pdf/nlin/0109004v1#page=3)
give the ordered work $A_{qp}$ in §1.16.2. These authors already
allow a circulation around the triad. In [(3.11) and (3.15)](https://arxiv.org/pdf/2004.10107v1#page=8)
Plunian, Stepanov and Verma give an explicit family with the
same combined work. We use their $\alpha_E^u=0$. In §1.41.1 we count
$J_{pq}=2A_{qp}$, sender first. Compare
[two assignments on the same eight rows](https://github.com/Protonk/a-pulso/blob/b03b01ce3f118f47283dd5b4494c51d6e696e8d4/docs/transfer-conventions.md).
Their gross totals in §1.16.2 units are $512$ and $2048$.
Even the amount sent across a cut to a specified row can
change. The full signed cut (125) and the scores in §1.42
depend only on the row balances and stay fixed.

**An infinite wait at launch.** We first used the half-plane
argument of [Foiaș, Hoang and Nicolaenko](https://doi.org/10.1112/plms/pdl003)
for a [question about eventual sign](https://github.com/Protonk/a-pulso/blob/b03b01ce3f118f47283dd5b4494c51d6e696e8d4/docs/late-sign.md#why-one-fixed-reading-settles).
In their account of the helicity proof [Foiaș, Hoang and Saut
(p. 744)](https://www.jaac-online.com/data/article/jaac/preview/pdf/20180306.pdf#page=18)
cite Proposition C.1 of that paper for the Phragmén–Lindelöf
step. The version we prove in §1.19.6 takes a bounded continuous
function on the closed right half-plane, holomorphic inside it.
If it decays faster than every exponential along the positive
real axis, it vanishes. Our [formal proof](https://github.com/Protonk/a-pulso/blob/b03b01ce3f118f47283dd5b4494c51d6e696e8d4/APulso/LateSign.lean#L93-L116)
uses [Yury Kudryashov's more general result in Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/PhragmenLindelof.lean#L749-L763),
which permits growth in the interior.

Sections 1.19.5–6 send any $a\ge0$, even the **launch**,
to infinity by setting $t=a+1/(1+z)$. Mere flatness would allow $e^{-1/(t-a)}$
on the right of $a$. It becomes $e^{-(1+z)}$, bounded
on the half-plane but beating only the slower exponentials.

### 4.3. Which products can occur together?

**The missing square.** Compare [Evans and Lai, Theorems 2.1
and 2.3](https://arxiv.org/pdf/1709.08836v4#page=5) on
conjugate phase retrieval by real vectors. A complex list $x$
gives a real Gram matrix $G_{ij}=\Re(x_i\overline{x_j})$.
A real vector $v$ reads $|v^{\mathsf T}x|^2=v^{\mathsf T}Gv$.
Differences of two such matrices have rank at most four.

For $M\ge4$, [their Theorem 2.5](https://arxiv.org/pdf/1709.08836v4#page=6)
gives $4M-6$ generic real frame vectors as a sufficient count.
At length $M=2m+1$ this gives $8m-2$. Now cover the square
of products of two left entries. What remains, up to symmetry,
is our table in §1.19.18. Their measurements can use the covered
square. Our prescribed derivatives of one effect see only
the table. For $m\ge4$ we still ask whether $8m-2$ readings
give the uniform bound in §1.19.29.

**What does filling the square cost?** [Theorem 2.1 of Tian,
(2.3) and (2.5)](https://arxiv.org/pdf/1301.4238v1#page=7)
gives the minima in §1.19.25 for Hermitian completions.
Set $P=0$ in his formulas and take the matrix equation to be
$[I\ 0]X=K=[A\mid B]$. Let $p,q$ count positive and negative
eigenvalues of $A$ and put $s=\operatorname{rank}K-\operatorname{rank}A$.
The least counts for $X$ are
$\operatorname{rank}K-q=p+s$ and $\operatorname{rank}K-p=q+s$.
They add to the least rank, $2\operatorname{rank}K-\operatorname{rank}A$,
so any rank minimizer attains both.

Take the missing square to be $D=B^{\mathsf T}A^\dagger B$,
using the inverse on the range and zero on the kernel.
This is the real choice in §1.19.25. See the [block formulas
in Tian, (2.27), (2.33) and (2.34)](https://files.ele-math.com/articles/jmi-08-01.pdf#page=8).
The first, which he [credits to Marsaglia and Styan](https://files.ele-math.com/articles/jmi-08-01.pdf#page=53),
gives $s=\operatorname{rank}((I-AA^\dagger)B)$.
The other two then add $s$ signs each way.

Each launch supplies two real squares. Thus an actual difference
requires both minima to be at most two. A limit can escape this
test. At $m=3$ take $A=0$ and $B$ of rank three.
Both minima are three, yet the table passes the closure test of §1.19.26.

**Two ways to perturb.** The midpoint shift of §1.22.6
puts the small and large indices on opposite sides of zero.
For this exponential dichotomy see [Zelik, (2.20)–(2.23)](https://arxiv.org/pdf/1303.4457v1#page=7).
We use the two decay directions on a finite interval.

When $B\ne PA$ the ratio multiplying the relative allowance
in §1.23.5 is the condition number for summing $B$ and $-PA$
under componentwise relative perturbations. Compare
[Higham, Section 2, p. 785](https://nhigham.com/wp-content/uploads/2023/10/high93s.pdf#page=3).
Changing $A$ here costs a change of the earlier rows as well.

**A pair and a circuit.** [Proposition 2.2 and Remark 2.4
of Kishimoto and Yoneda](https://arxiv.org/pdf/2110.08039v1#page=9)
give the quiet-pair criterion in §1.25.12 and §§1.26.3–6.
Compare their [closed chain in the proof of Proposition 4.4](https://arxiv.org/pdf/2110.08039v1#page=18)
with our two routes to an antipode. We need the opposite
key occupied. Its phase does no work here.

**From one family to all finite supports.**
For solutions supported on a fixed finite set over an open
interval, [their Theorem 1.4](https://arxiv.org/pdf/2110.08039v1#page=6)
proves stationarity for Euler and classifies the fields.
[Theorem 5.1](https://arxiv.org/pdf/2110.08039v1#page=22)
gives heat evolution at positive viscosity and zero rotation.
The two products of §1.28.10 already cancel in their
[proof of Lemma 3.3](https://arxiv.org/pdf/2110.08039v1#page=13)
at the first step along a dilated edge. In
[Case A at (5.8)](https://arxiv.org/pdf/2110.08039v1#page=25)
they use unequal heat rates to exclude a higher power of
the vorticity over the interval.

At **one** unforced date suppose the support is finite,
all nonlinear outputs vanish and a pair is active.
Apply Theorem 1.4 to the frozen Euler field. Part (ii)(b)
gives the family of §1.28.11 after the other cases are
excluded in [An empty row after a cancellation](https://github.com/Protonk/a-pulso/blob/a65d567a549cc91e83c4b85232554a6ae52c6a2e/docs/finite-silence.md).
At launch the empty $k=dp+q$ of §1.28.10 has
$u''_k=(d-1)|p-q|^2X\ne0$ for the term transported by $p$.
By §1.28.14 this date cannot be interior. Thus at a
finite interior cancellation every pair is quiet and
the entire coast follows heat. The descent of §1.26.8
works even with infinite support.

### 4.4. Averages, trees and planes

**All the derivatives.** For the shrinking cutoffs of §1.28.5
see [Casselman's proof of Borel's lemma, pp. 2–3](https://personal.math.ubc.ca/~cass/research/pdf/Emile.pdf#page=2).
We increase the spatial order too. In §1.28.6 compare
Hardy's condition in [Lin, Theorem 2](https://arxiv.org/pdf/1703.01027v3#page=6).
For a probability measure on the half-line, an exponential
moment of the square root suffices for determinacy by its
moments. For a real component with vanishing
moments apply this to its positive and negative parts
after dividing by their common mass if nonzero.

**The short restart.** In [Biswas et al., proof of Theorem 3](https://arxiv.org/pdf/1310.3496v1#page=18)
take $\nu=\kappa_0=1$, $f=0$, $q=2$, $\sigma=\beta=0$.
For $M=W_0(v(0))$ and $\sqrt T M$ small, their
[(2.11)](https://arxiv.org/pdf/1310.3496v1#page=4)
and [(4.4)](https://arxiv.org/pdf/1310.3496v1#page=12) give
$\sup_{0\le x\le T}\sum_k e^{\sqrt x|k|}|v_k(x)|\le CM$.
Restart at $t-T$ with $M\le m_0$ as in §1.28.9.
Compare [their (2.24)](https://arxiv.org/pdf/1310.3496v1#page=5)
with the coast as in §1.20.15. From equal data with $W_0$
bounds $M_1,M_2$ the supremum $d$ of the row differences over
an interval of length $h$ satisfies $d\le\sqrt h(M_1+M_2)d$
since
$|k|\int_0^h e^{-s|k|^2}ds\le\sqrt h$.
Short successive pieces give equality.

**The missing term.** In [(21) and (24)](https://www.ams.jhu.edu/~eyink/Turbulence/classics/Germano92.pdf#page=4)
Germano uses the stress $P(U\otimes U)-PU\otimes PU$ for filters
that need not obey the Reynolds rules. In §1.29.12 put
$V=PU$ and $Z=U-V$. The subgroup keeps $V\otimes V$
and drops both mixed products, leaving $P(Z\otimes Z)$.
Section 1.29.13 needs only vanishing mixed **transports**
at retained outputs. On one line transversality suffices.

**Both children.** Equation (45) counts the Horton–Strahler
number. See [Hackl, Heuberger and Prodinger, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4).
Start leaves at zero. Keep the larger number, adding
one for a tie. The heat integral still has to measure
the eligible work.

**The logarithm.** For the Fourier split of §1.32.9 compare
[Brézis and Gallouët, proof of Lemma 2 in two dimensions](https://sites.math.rutgers.edu/~brezis/PUBlications/84-journal.pdf#page=2).
[Theorem 1 of Brézis and Wainger](https://sites.math.rutgers.edu/~brezis/PUBlications/87_journal.pdf#page=3)
gives the static bound on $\mathbb R^3$. Take $0\le h\le x$
of finite support, $A=\|h\|_{3/2}>0$ and $H=\|u\|_3$.
Then $f(\xi)=\sum h_k\cos(k\cdot\xi)$ has $f(0)=W(h)$.
Multiply by a fixed smooth compactly supported cutoff equal
to one near zero. The product rule and interpolation bound
its $H^{3/2}$ and $H^3$ norms by $CA$ and $CH$ since
$h_0=0$. Divide by $CA$ and take $p=q=2$ with orders
$3/2$ and $3$. This gives
$$
 W(h)\le C'A\big(1+\sqrt{\log(1+H/A)}\big).
$$
On the torus use [Biswas et al., proof of Proposition 25](https://arxiv.org/pdf/1310.3496v1#page=23)
with $\sigma=-3/2+\delta$, $0<\delta\le1/2$. In their
sum $\sum |k|^\sigma v_k$ set $v_k=|k|^{3/2-\delta}h_k$.
This gives $W(h)$ exactly. Their $\ell^2$ norms of $v_k$
and $|k|v_k$ are bounded by $A,H$. Keeping an absolute
lattice constant gives $W(h)\le C A^{1-\delta}H^\delta/\sqrt\delta$.
Take $\delta=1/(2+\log(H/A))$ to get the display.

For $R\ge2$ use $1+H/A\le R^{3/2}(1+R^{-3/2}H/A)$
and $\sqrt{\log(1+y)}\le1+y$. This recovers the split,
then monotone convergence removes the truncation. We still
have to choose $R$ and integrate using §1.30.5 and (48).

**The same divisor twice.** For a primitive normal $n$ in
§1.34.3, [McMullen's theorem](https://doi.org/10.1112/blms/16.3.275)
equates the integer spacing $|n|$ on its line with the
area of a lattice cell in the perpendicular plane.

[Gressman, Sohinger and Staffilani, Lemmas 3.9–10](https://warwick.ac.uk/fac/sci/maths/people/staff/vedran_sohinger/3dtorusgrosspitaevskii.pdf#page=18)
use this determinant and give a count of at most
$C(r+r^2/|n|)$ on each parallel plane in our ball of radius
$2r$. Here $|n|\le |p-p'|\le4P\le4r$ absorbs the first term.
Our residue count gives the same bound with $|n|_\infty$.
For fixed $p$ the distinct nonzero differences $p-p'$ have
diameter at most $4P$. Their [Lemma 3.7](https://warwick.ac.uk/fac/sci/maths/people/staff/vedran_sohinger/3dtorusgrosspitaevskii.pdf#page=17)
bounds the sum of $1/|n|$ by $CP^2$, counting the normal
once for each difference, multiples included. This gives
the off-diagonal row sum of §1.34.4.

### 4.5. At the last date

**One test for many dates.** For the gliding hump in
§§1.39.7–10 compare [Sokal's proof of uniform boundedness](https://arxiv.org/pdf/1005.1585v2#page=2).
He recalls how Hahn and Banach used this method to prove
the principle in 1922. A small change answers a large functional.
Arrange that all subsequent changes together cannot undo the
answer. Here we choose the pairs of dates before settling their
order and still require the final test to cancel against the trace.

**Runs.** [Theorem 9 of Fan, Taussky and Todd](https://doi.org/10.1007/BF01302991)
gives both the discrete Wirtinger bound and its equality
vectors. Put zeros just beyond the two ends of a path of
$n$ vertices. Expand the sum of squared differences. Their
constant $4\sin^2(\pi/(2n+2))$ gives the multiplier
$\cos(\pi/(n+1))$ on the sum of squares. Apply this on
each path, with $n\le h$, to get (116). The continued
fraction in (115) supplies ratios of consecutive entries
of the sine vector for $n=h$.

**The jump.** In [Lemma 2.6](https://arxiv.org/pdf/1910.04204v2#page=7)
Cheskidov and Luo obtain weak traces at both ends. In their [equation (3.7)](https://arxiv.org/pdf/1910.04204v2#page=9)
the jump is $-D/2$ in our units. They subtract the limiting
half-energy from the half-energy of the trace. The result
is the limit of a sum on a fixed final interval, a nonlinear
flux plus a possible error in the work of the force.

In [their solution class](https://arxiv.org/pdf/1910.04204v2#page=6),
[Lemma 4.3](https://arxiv.org/pdf/1910.04204v2#page=10)
rules out this error for $f\in L^p_t H^{-2+2/p}$, $1\le p\le2$.
They use dyadic filters and assume smooth velocity and
force in the interior. Our force meets the $L^1_t L^2_x$
bound at $p=1$ without that smoothness assumption (§1.39.1).
In (127) domination works for all finite sets ordered by
inclusion. This lets us sum the **absolute values** of
the integrated row transfers in §1.41.3. See
[Which time weights can we use?](https://github.com/Protonk/a-pulso/blob/b03b01ce3f118f47283dd5b4494c51d6e696e8d4/docs/transfer-conventions.md#which-time-weights-can-we-use)
for a limitation.

**A score on each half.** Compare [Brezis and Lieb, Theorem 1,
Remark (ii)](https://sites.math.rutgers.edu/~brezis/PUBlications/99-journal.pdf#page=3)
at exponent one, with counting measure. For any sequence
$t\uparrow T$ the list $W(r,t)$ tends row by row to $W(r,T)$.
The difference is $d(t)$ with norm $V(t)\to D$, so the lists
are bounded in $\ell^1$. Their theorem gives
$$
 \|W(r,t)\|_{\ell^1}=\|W(r,T)\|_{\ell^1}+V(t)+o(1).
$$
Indeed the absolute value of $|W_p(r,t)|-|d_p(t)|$ is bounded
by the summable $|W_p(r,T)|$. Use $2[z]_+=|z|+z$. The signed
terms cancel in $2\Delta_r(t)$, leaving $2V(t)+o(1)$. This
proves (147) once we know $V(t)\to D$.

**What did the $o(1)$ discard?** By §1.42.3 the error is
$-2\Omega_r(t)$, minus twice the sum of the overlaps in (146).
For §1.42.8 we need
$$
 \Delta_r(t)-(V(t)+D)/2=A(t)-\Omega_r(t)=O_r(T-t).
$$
The estimate in §1.42.5 bounds the sum of the absolute errors
even if each row chooses its own date between $t$ and $T$.
It uses the change in each old loss $[-W_p(r,\cdot)]_+$.

Even exact splitting alone gives no such rate. Try a list of
two numbers with $d(r)=0$ and $d(t)=(T-t)^{1/4}(1,-1)$ near
$T$. Then $\Omega_r(t)=D=0$ and $A(t)=(T-t)^{1/4}$.
This list fails the Lipschitz test on the old losses.

**The rate of the slope.** In [Section 21, after (3.19)](https://warwick.ac.uk/fac/sci/maths/people/staff/james_robinson/lf/leray.pdf#page=70),
Leray bounds the gradient norm from below by a constant times
$(T-t)^{-1/4}$ on approach to an irregularity. Squaring
gives the exponent of (152). Leray treats the unforced
problem in space. Here we freeze a Fourier cube and compare
twice to allow for the force on the torus.

### 4.6. Freeboard and the games

**The two layers.** For the fixed layer fractions in §2.8 see
[Audusse, Bristeau, Perthame and Sainte-Marie,
(2.27)–(2.30)](https://numdam.org/item/10.1051/m2an/2010036.pdf#page=6)
with $l=1/2$. Which velocity travels with the mass?
By [(2.11)](https://numdam.org/item/10.1051/m2an/2010036.pdf#page=4),
$G_{\alpha+1/2}>0$ adds mass to layer $\alpha$ from
layer $\alpha+1$. In this case [equation (2.23)](https://numdam.org/item/10.1051/m2an/2010036.pdf#page=5)
prints $u_\alpha$, the receiver's velocity.
[Equation (5.108) and the display after (5.110)](https://numdam.org/item/10.1051/m2an/2010036.pdf#page=23)
use the same sign for the discrete mass transfer. The display
refers back to (2.23) but selects $u^n_{\alpha+1,i}$ for
positive transfer, the donor's velocity. For negative transfer
the prescriptions still select receiver and donor respectively.
At zero the exchanged momentum vanishes either way.

Freeboard uses the donor at a different stage. We take the
velocity of the thicker layer **after** each directional
sweep and send its surplus at that velocity to restore
equal thicknesses. At a face the normal flux uses
[Rusanov-type dissipation](https://doi.org/10.1016/0041-5553(62)90062-9).
Each layer carries its tangential velocity from the upwind side.

We follow the ANUGA team's distinction between
[reflection at a wall](https://anuga.readthedocs.io/en/latest/setup_anuga_script/boundaries.html)
and [flow over a weir](https://anuga.readthedocs.io/en/develop/setup_anuga_script/riverwalls.html).
ANUGA accounts for submergence. The pool assumes a free
outfall. Water on the deck cannot reduce the discharge.
We use the periodic solution in §2.3
for the isolated mixing step. Stability of the whole pool
does not follow from that solution or from the estimates
for the other numerical schemes.

**Questions that changed a calculation.** The common age
in §1.31.4 comes from [*One Bit Is All You Need, And You
Ain't Got It*, Step 5](https://github.com/Protonk/underhand/blob/c69eaa2eb7c180082600a93f8e328518caab34f1/paper/one-bit-is-all-you-need-and-you-aint-got-it.md#5-what-date-have-we-found).
A [discussion with Opus 5.6](https://github.com/Protonk/a-pulso/blob/b03b01ce3f118f47283dd5b4494c51d6e696e8d4/docs/who-supplies-both.md#the-two-questions-put-to-opus)
suggested testing growth of the squared half-derivative norm
in §1.32.10. In [*the master's tools?*, “Which dollar?”](https://github.com/Protonk/Martingale/blob/99550588b162decf6d100a1cb38e9acade2bcc84/paper/the-masters-tools.md#31d1-which-dollar)
Adam credits Fable with two head counts at the last payment.
Count those seated as the proprietor pays, then those still
seated after one gets up. At any earlier payment both counts
are too high by exactly the same amount. That suggested the
subtraction in §1.33.3. We keep the second calculation going
even at keys where the first one has stopped.

What can we pay for just once when each summand gets
its own choice? The common terminals and the change of
summation order after (6.1) in [OpenAI, *Paths, trees and
grids separate Valiant's hierarchy*](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/path.tex#L185-L222)
(24 November 2026) suggested that question in §§1.33.13–15.
No tensor theorem enters the estimate.

**One ace, two places.** For the two scores and the ban on
K–A–2 see [Pagat's 500 Rummy](https://www.pagat.com/rummy/500rum.html).
Our puzzle leaves out the jokers and requires complete runs.
A web agent supplied the note *The fourteenth card*.
It gave the seven hearts, the fourteen places and the proof
of (147) for one common split with a fixed start. It also
showed how to repeat the split for $D>0$ and asked how long
the old losses can overlap the new ones. Adam suggested
following the hole. We walk a second vacancy in §1.42.2
and take up the question about the rate in §§1.42.5–8.

Three Opus 5.6 readers helped us test these arguments.
One found the compensation and the energy criterion for
separate dates in §§1.42.4–5 and the range of totals in
§1.42.7. We keep all but finitely many dates fixed for
each finite target. A second showed how to recover a
factorial on a whole edge in §1.28.13 and use it to
exclude a past. We use shrinking time discs in §1.28.14.

The third pointed out the recurrence in §1.42.11 and
the existence of an absolute threshold in §1.42.17.
We carried the original allowance $c/1000$ through
the argument to obtain the printed value. This reader
also proposed [a moving annulus](https://github.com/Protonk/a-pulso/blob/a65d567a549cc91e83c4b85232554a6ae52c6a2e/docs/annulus.md).
It meets the work balance and convolution size bound
with $D=0$ and fails the rate in (156). Its row inputs
cannot be the projected products of its velocity.
