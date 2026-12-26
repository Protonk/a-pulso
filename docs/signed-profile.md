# Can a fixed kick miss the whole profile?

Take the two wave orientations of Section 7, with the same kick in both.
Allow the prescribed vertical velocity amplitude $a$ to change sign
between the push $s$ and release $H$. Can the transverse replay give
back exactly the horizontal shear at $H$ with $a$ nonzero in between?

**What is checked.** [`Thread.terminal_tests`](../APulso/TwoThreads.lean)
identifies three equivalent observations on an attained transverse replay.
All the $(1,m,0)$ vertical coefficients vanish, every tracer on the
transported diagonal has zero vertical speed, or the fresh reading equals
that of the horizontal shear. Each says exactly that the whole terminal
velocity is the shear. The heights could still remember the journey.
For a nonnegative nonzero profile ending at zero, a kick of four and
$19(H-s)^2<8$, [`Nine.four_center`](../APulso/ThreadSeparation.lean)
rules out this return by a single negative coefficient.

**What is experimental.** A construction suggested by Opus in the review
of *Two threads* runs the row equations backwards in the **row index**.
The finite calculation below can be reproduced. The infinite construction
at the end is a candidate argument awaiting formal verification. We have
kept it out of the paper.

## Run the test

```sh
uv run --script examples/two_threads/signed.py
```

The [experiment](../examples/two_threads/signed.py) constructs a different
signed profile at each depth $N$ for a kick of four and $H-s=1/2$. It
then replays that profile forward with Fourier cutoffs 20 and 24.
The table gives the largest absolute excess coefficient over the sampled
run and at release. The last column changes only the kick.

| Depth | During, kick 4 | At release, kick 4 | At release, kick 3.9 |
|---|---:|---:|---:|
| 3 | 0.0261 | $3.36\,10^{-7}$ | $4.97\,10^{-7}$ |
| 5 | 0.0188 | $9.74\,10^{-12}$ | $3.50\,10^{-9}$ |
| 7 | 0.0147 | about $10^{-16}$ | $3.35\,10^{-11}$ |

The kick $-4$ gives the same magnitudes as $4$. At the last depth
roundoff is comparable to the residual. Neither a small residual nor
increasing the depth with changing inputs establishes exact erasure
for one fixed input. Asking for exact return at every kick accumulating
at zero would run into [identification by the whole terminal field](coast-record.md).

## Which equations are being inverted?

Use elapsed time $x=t-s$, $L=H-s$, $q=\varepsilon e^{-x}$ and
$D=d/dx$. Here $a$ is the velocity amplitude. The drive is $a'+a$.
Write the **total** vertical coefficient at $(1,m,0)$ as
$(-i)^m e^{-x}Y_m$, with $Y_{-m}=(-1)^mY_m$. For $m\ge1$,
$$
 Y'_m=-m^2Y_m+(q/2)(Y_{m-1}-Y_{m+1}),\qquad
 Y'_0=-qY_1+e^x(a'+a)/2 .
$$
Put $Y_m=(q/2)^m m U_m/(m!)^2$ for $m\ge1$. Dividing by the
coefficient of $U_{m-1}$ gives, for $m\ge2$,
$$
 U_{m-1}=(1+\alpha_m D)U_m+\kappa_m e^{-2x}U_{m+1},
 \qquad \alpha_m=\frac1{m(m-1)},\quad
 \kappa_m=\frac{\varepsilon^2}{4m^2(m^2-1)}.
$$
Rows one and zero now determine the required background, starting at rest,
$$
 Y_0=U'_1+q^2U_2/8,\qquad
 a(x)=2e^{-x}\left(Y_0(x)+\int_0^x q^2 U_1/2\right).
$$
The integral must vanish at $L$ to give a compactly supported input.

## A finite check using polynomials

Set $U_{N+1}=0$ and $U_N=\beta$. A step using $\kappa_m$ descends
two rows and contributes one factor $e^{-2x}$. Hence the integrand
in the last display is a sum of $e^{-2kx}$ times constant-coefficient
derivatives of $\beta$, with $1\le k\le J=\lceil N/2\rceil$.
For a test that can impose all these moments algebraically choose
$$
 \beta=\prod_{k=1}^J(D-2k)\,[x(L-x)]^{N+J+3}.
$$
For each moment, integration by parts moves the corresponding factor
onto the exponential and kills the integral. The endpoint zeros absorb
all the derivatives. The script verifies the polynomial primitives
and endpoint conditions over the rationals before the floating-point
solve. This closes the system through row $N$. In the full system a
nonzero $Y_N$ feeds row $N+1$. The forward solve allows this leakage.

## What would have to converge?

For the proposed infinite construction **fix** a smooth bump $\beta$
supported strictly inside $(0,L)$ with
$\|D^n\beta\|_\infty\le C A^n(n!)^\sigma$ for some $1<\sigma<2$.
For example, on an interior interval $(l,r)$ take
$\exp(-(x-l)^{-2}-(r-x)^{-2})$ and extend by zero. Cauchy estimates
on circles of radius a small fixed fraction of the distance $\delta$
to the nearer endpoint give $n!(c\delta)^{-n}e^{-c'/\delta^2}$,
hence order $3/2$ after maximizing in $\delta$.

Start at $U_N=\beta$, $U_{N+1}=0$. Move exponentials to the left
in the downward recurrence. The terms with $k$ double steps have
the form $e^{-2kx}P_{m,k}(D)\beta$. A derivative crossing $j$ such
factors becomes $D-2j$. Thus the coefficientwise absolute values of
$P_{m,k}$ admit the following proposed majorant in a formal variable $X$,
$$
 \frac{(\sum_{i>m}\kappa_i)^k}{k!}
   \prod_{i>m}\big(1+\alpha_i(X+2k)\big).
$$
Indeed each set of double steps determines the remaining single steps.
Allowing even overlapping choices only increases the positive sum.
The factorial comes from counting each set in all orders. Each single
step crosses at most $k$ factors. Inserting the missing positive
factors bounds its product by the displayed one.

For $X\ge0$ the product is at most $\exp(\pi\sqrt{X+2k})$ by summing
$\log(1+(X+2k)/j^2)$ below its integral on $(0,\infty)$.
Taking $X=\max(1,n^2)$ bounds the coefficient of $X^n$ by this value
divided by $X^n$. The resulting double sum should converge absolutely
even after any fixed number of derivatives. The factor $n^{-2n}$
beats $A^n(n!)^\sigma$, and $k!$ absorbs $e^{\pi\sqrt{2k}}$ and any
fixed polynomial costs from the additional derivatives.

The next formal target is convergence in each derivative for fixed $m$,
followed by $U_m\to\beta$ as $m\to\infty$. One can index terms by
finite sets of double steps and of differentiated single steps. The
remaining identity steps have weight one. Increasing $N$ eventually
includes each fixed term. Sending $m$ to infinity removes all but the
identity term. The majorant above is intended to justify both passages.

If this works, all rows retain the support of the seed. Two disjoint
bumps permit a nonzero linear combination annihilating the one remaining
integral. The factorial decay in $Y_m$ would give bounded rows, so
uniqueness against the actual transverse replay would identify the
constructed field. The same uniqueness with zero drive would exclude
$a\equiv0$ since $U_m\to\beta\ne0$ for a nonzero kick. The crucial
remaining work is to certify this limit for one fixed seed and pass
the differential equations to it.
