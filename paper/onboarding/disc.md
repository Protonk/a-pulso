# A disc at one date

## §1.20.11

A coast is an unforced solution. Its Fourier coefficients satisfy
$u'_k=B_k-|k|^2 u_k$, with $u_0=0$ and $p\cdot u_p=0$.
The nonlinear term $B_k$ is the orthogonal projection onto
$k^\perp$ of the sum of $-i((k-p)\cdot u_p)u_{k-p}$ over
$p\in\mathbb Z^3$. The squared norm $\|u\|_j^2$ is the sum of
$|k|^{2j}|u_k|^2$. You may use the product estimate on this page,
continuity in $\|\cdot\|_3$ and $\sum_{k\ne0}|k|^{-4}<\infty$.

[Read §1.20.11](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-bound-rows-before-choosing-restart)

### A bound at each date

On $[0,1]$, scalar row $n\ge1$ has a triangular pulse of height
$1/n$ supported on $[2^{-n},2^{1-n}]$, falling to zero at both
ends. What is the largest sum of absolute values at a single date?
Can one summable sequence bound each row at all dates? Explain
where the argument for the coast gets the extra information.

## §1.20.12

[Read §1.20.12](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-recover-one-derivative-on-complex-disc)

### Slide the ray to the imaginary axis

Test just the integral estimate with $D_k=1$. Replace $Q_k$ by
an arbitrary complex vector function $f_k(s)$ of length at most
$|k|$. For fixed $z=i\tau$, $\tau>0$, can you choose its phase
to make the length of the integral term grow without bound as
$|k|\to\infty$? Which inequality for the disc has been lost?
What would it take to make this an example of a fluid solution?

## §1.20.13

If starting here, $A_k$ bounds the $k$th row at every possible
restart and $m=\sum_k A_k<\infty$. The iteration $\Phi$ starts
with a heat term bounded by $A_k$. On $D_R=\{|z-R|<R\}$ with
$2R\le\eta^2$, the integral term is bounded by $\eta D_k$ when
the quadratic input is bounded by $|k|D_k$ along the ray. The
starting point $0$ lies on the boundary. On the real diameter
the given coast solves the same integral equation.

[Read §1.20.13](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-one-summable-bound-for-all-iterates)

### Spend more on each iteration

Replace $\eta m\le1/8$ by $\eta m\le1/4$. Does the argument
still give $\sum M_k\le2m$? Does that estimate alone prove the
iterations of $\Phi$ converge? Distinguish the two sequences
being iterated.

## §1.20.14

[Read §1.20.14](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-integrate-from-edge-disc)

### A primitive on the open disc

Try $f(w)=1/w$ in the integral for $F$. The disc still admits a
holomorphic primitive of $f$. Compute the integral from $\theta$
to $1$ with the factor $z$ included. Which step of the argument
would require more than existence of the primitive?

## §1.20.15

[Read §1.20.15](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-identify-motion-on-real-diameter)

### Find the actual coast

Revisit the change to $1/4$. What contraction factor can you
guarantee from the displayed bounds? Would $1/5$ work?

A colleague centres a calculation at the date of interest by
setting $b=t$ in the restart formula. Where does $t$ lie in
the complex picture? Explain both how to put it inside and how
to know which real solution the limit represents.
