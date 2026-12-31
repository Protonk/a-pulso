# A date with no accidental zeros

## §1.20.16

Along one unforced coast $u$ on $[0,H)$, assume each Fourier
coefficient $u_k$ is continuous and real analytic for $0<t<H$.
Write $\lambda_k=|k|^2$ and $g_k=(|u_k|^2/2)'=w_k-\lambda_k|u_k|^2$.
Both the nonlinear work $w_k$ and the gain $g_k$ are continuous
up to launch. At some dates $s$ every zero reading $w_k(s)=0$
persists on an open interval about $s$, possibly a different one
for each $k$.

[Read §1.20.16](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-when-one-zero-gives-whole-history)

### How many exceptions can you avoid?

One observer chooses a date outside the union in the step.
A second asks for a whole open interval free of exceptions.
Does countability give both observers what they want?
Try scalar real analytic functions indexed by rational numbers.

A witness supplies only a launch reading $g_k(0)>0$. Can
you still exclude a later interval of zero work? Which
continuity do you use?

## §1.20.17

Assume now a finite maximal time $H$. For every signed key $k$,
$\mathcal R_k$ is the drop in production $P$ when we erase
$k,-k$ from the present state. The sum of these drops is $6P$,
and $A(S)=\sum_{k\in S}|\mathcal R_k|$ is finite. At a chosen
late date the two separate bounds $4L A(S_F)<6P$ and
$4L A(Z_\delta)<6P$ on the page are available. Here $L\ge1$.
The second bound holds for all sufficiently small positive
$\delta$ after fixing the scales. Assume $N\ge1$.

[Read §1.20.17](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-choose-tolerance-before-list)

### A list that learns the tolerance

After hearing $\delta$, a reader excludes the $N$ keys they
think most likely to satisfy all three tests. Explain why this
cannot exhaust the witnesses. Give a lower bound on the number
of signed witnesses and explain whether you can fix one key
before seeing the list. Can the reader win if allowed to
choose each finite scale after hearing $\delta$? Does the argument
supply a tolerance for a second date?
