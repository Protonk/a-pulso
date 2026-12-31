# One date and many rows

## §1.20.6

### A conditional experiment

Suppose an unforced run from $a$ has finite maximal time $H$.
Work at attained dates $s<H$. Each signed Fourier key $k$ has
amplitude $x_k=|u_k|$, squared frequency $\lambda_k=|k|^2$,
nonlinear work $w_k$ and rate $g_k=(x_k^2/2)'=w_k-\lambda_k x_k^2$.
Write $E=\sum_k x_k^2$, $Y=\sum_k\lambda_k x_k^2$,
$D=\sum_k\lambda_k^2 x_k^2$, $P=\sum_k\lambda_k w_k$.
Then $E'=-2Y$ and $Y'=2(P-D)$. At each attained date
$\sum_k x_k$ is finite and the state is continuous in $H^3$.

For each $k$ erase $k,-k$ from the whole state. The drop in $P$
is $\mathcal R_k$. It varies continuously along the run.
Counting both signs, $\sum_k\mathcal R_k=6P$ and
$|\mathcal R_k|\le6x_k\sqrt{YD}$. Use these facts and the
existence of the rapid rise quoted in this step.

[Read §1.20.6](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-how-much-chosen-set-contribute)

### A list chosen after the date

An observer wants the $2N$ signed keys with largest absolute
redistributions to supply at least a quarter of the signed total.
Choose $L,B$ before $N$ so the observer fails at the selected
date even with access to every reading. Would the same argument
work for $N^2$ keys? What information about a longer list would
allow the original estimate to apply?

## §1.20.7

[Read §1.20.7](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-choose-date-away-from-every-boundary)

### What is shared?

Imagine countably many continuous scalar readings
$f_n(t)=\max(0,|t-s|-1/n)$, $n\ge1$, with $s$ inside the
interval of strict rise. Is $s$ on any boundary of a zero set?
Can one open neighbourhood of $s$ certify all the zero readings
at once? What if just ten of them are requested? Explain what
this test of the argument says about Fourier rows.

## §1.20.8

[Read §1.20.8](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-which-rows-had-to-grow-earlier)

### Collect different witnesses

At fixed $b,N,s$, collect a key outside $S$ with positive
redistribution. Add its **pair** to the exclusion list $F$ and
repeat. How many distinct pairs are guaranteed by this procedure
if $N=9$? If the reader may count signed keys separately, how
many distinct keys can they certify? Which dates can they share?
Must any of these witnesses have zero work at $s$?

## §1.20.9

[Read §1.20.9](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-how-small-work)

### A tolerance for a second observer

Keep the date and scales fixed. After you choose the tolerance,
a second observer chooses a subset of the remaining keys. Can
you choose one positive tolerance that works for every such
subset? Give a proof using a finite list and a bound on the tail.
What if the observer may also choose arbitrary finite scales
after hearing the tolerance? State a condition under which that
freedom defeats your bound. Would real analyticity alone remove
that difficulty?

## §1.20.10

The launches from §1.20.1 have the same horizontal shear
$20e_x\cos y$. The vertical field has coefficients $c_j e_z$
at $(1,j,0)$, with $(c_0,c_1,c_2)=(10i,10\sigma,-10i)$ and
$\sigma=\pm1$. Include the conjugates. At launch
$P=8000\sigma$. For any output $k$, each advection term contains
$k\cdot u_p$ since $p\cdot u_p=0$.

[Read §1.20.10](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-keep-whole-history-one-row)

### Widen the recording

You may now record every coefficient at $(0,m,0)$ for all time,
and its entire nonlinear input. Can you tell which launch makes
the deletion of the horizontal pair lower production at time
zero? Which feature of the launches makes the enlarged experiment
behave this way? How long does the sign comparison last?
