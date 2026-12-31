# What did the missing pair contribute?

## §1.20.1

### Two launches

An unforced run is called a coast. Each Fourier row has a signed
key $k$, velocity $u_k$, squared frequency $\lambda_k=|k|^2$ and
nonlinear input $B_k$. We use
$$
 u'_k=B_k-\lambda_k u_k,\qquad
 w_k=\operatorname{Re}\langle u_k,B_k\rangle,\qquad
 g_k=(|u_k|^2/2)'=w_k-\lambda_k|u_k|^2 .
$$
The sum of the works $w_k$ is zero. With all signed keys counted,
$Y=\sum_k\lambda_k|u_k|^2$, $D=\sum_k\lambda_k^2|u_k|^2$,
$P=\sum_k\lambda_k w_k$ and $Y'=2(P-D)$.

Here the horizontal shear has coefficients $a_p$ at $(0,p,0)$.
The vertical coefficient $c_j$ at $(1,j,0)$ gets input
$-i\sum_n a_{j-n}c_n$. Include the conjugate at the opposite key.

[Read §1.20.1](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-reverse-middle-row)

### A recorder that adds two readings

A recorder saves the sum $|c_0|^2+|c_2|^2$ and the middle
$|c_1|^2$. Can their launch values and first derivatives identify
the sign? Which single neighbour could you record instead?
Find the leading term of the difference in middle squared
amplitude (positive launch minus negative launch) at small $t>0$.
Does its sign order the readings for the entire coast?

Before opening §1.20.2, replace the first meter by $a g_0+b g_2$
at launch. Count each of the two displayed neighbours once.
Exactly which weights hide the sign? Check $a=1$, $b=5$.

## §1.20.2

[Read §1.20.2](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-measure-effect-one-deletion)

### Two meters on the same deletion

Use §1.20.1. A meter gives the difference in $Y'$ at launch,
whole state minus state without the middle pair. Another gives
the difference in $P$. Predict both readings for each sign.
Can you recover the second from the first if someone also tells
you the two deleted amplitudes and their squared frequencies?

## §1.20.3

[Read §1.20.3](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-sum-separate-experiments)

### A technician erases the launch

Start with the positive launch of §1.20.1. The technician reports
the sum of the production drops for one deletion per conjugate
pair, restoring the launch each time. A second technician erases
the same pairs successively, saving the drop after each erasure
without restoring anything. Predict both totals. What would the
first report become if filed once per signed key?

If a step of the calculation separates the two weights in
$\mathcal R_k$, why might a bound on their difference alone be
insufficient to justify that step?

## §1.20.4

[Read §1.20.4](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-when-must-squared-frequencies-equally-spaced)

### Shut down one outer reading

Use vertical indices $1,2,3$ with $x=y=1$. Choose the direct
transfer $c$ so that the first row has zero redistribution.
Check the work and redistribution at the other end. Does this
give disjoint supports with $P>0$? Can a different $c$ shut down
both outer readings? Check that your first choice is realisable
with $(c_1,c_2,c_3)=(i,1,-i)$ and suitable shear coefficients.

## §1.20.5

[Read §1.20.5](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-all-redistribution-on-shrinking-rows)

### A rapid rise with a shrinking contributor

Set $M=1$ and use the prescribed launch. Find the sign of $g_7$
and compute $g_5$ and $\mathcal R_5$. A colleague tries to
recover the entire signed sum by inspecting only growing keys.
What total will they find? Check the rapid rise by computing
$(P-D)/(1+Y)$ or bounding it from below. What evidence does this
give about arbitrarily late dates of one fixed coast?
