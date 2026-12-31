# A rise before the horizon

## §1.13.7

### Restart before the horizon

Let $H$ be a finite maximal time on an unforced coast, and write
$E(t)=\|u(t)\|_0^2$ and $Y(t)=\|u(t)\|_1^2$. The energy law is
$E'=-2Y$. The estimate in this step says that a state with
$Y\le N/16384$ lasts for more than $N^{-2}$, for every integer
$N\ge1$.

[Read §1.13.7](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-slope-bound-for-reaching-horizon)

### What must be large?

1. For every sufficiently large $N$, use restart at
   $t=H-N^{-2}$ to show $Y(t)>N/16384$. Why is the inequality
   strict? If the time remaining were $h$ and you used the
   restart estimate with integer $m$, which way would you need
   the inequality between $m^{-2}$ and $h$ to go?
2. What follows from just these readings as $t\uparrow H$?
   Now let a second observer restart at any attained $r$ between
   $t$ and $H$. Can you improve the conclusion about $Y$?
   What can you say about $E$? Would its limit by itself tell you
   that the velocity field converges?

## §1.13.8

The same coast has $E'=-2Y$, $Y'=2(P-D)$, and $E(t)$ decreases to
a finite limit as $t\uparrow H$. Use the lower bound on $Y$ from
§1.13.7. For any fixed $C>0$, take
$b=H-1/(2N)$ and $t=H-1/N^2$.

[Read §1.13.8](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-find-rapid-rise-strictly-before-last-test)

### Find the rise before the last test

1. Show that some $r\in[b,t]$ has $Y(r)<N/32768$ for all
   sufficiently large $N$. Which bound on the energy drop would
   result if every point of the interval failed this test?
2. Starting from this $r$, show that $Y(t)-Y(r)>N/32768$.
   Compare this rise with
   $CN\big(2(t-r)+E(r)-E(t)\big)$. Explain why there is a point
   $s\in[r,t)$ where $P(s)-D(s)>CN(1+Y(s))$.
3. You have only right derivatives. Could the minimum in the
   argument occur solely at the right endpoint? Must the derivative
   ever strictly exceed the secant slope? Try a straight line.
   Mark the high reading and the positive derivative on your
   time axis. Which one supplies the date for the next step?

## §1.13.9

At one attained state, let $x_k=|u_k|$, $E=\|u\|_0^2$,
$Y=\|u\|_1^2$, and $g_k=\operatorname{Re}(\overline{u_k}B_k)-
|k|^2|u_k|^2$. Then $P-D=\sum_k |k|^2g_k$. The step bounds
$|k|^2g_k\le EY$ for every row.

[Read §1.13.9](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-bound-contribution-one-growing-row)

### How many rows must help?

At the date found in §1.13.8, suppose only $m$ rows have $g_k>0.
Before dividing, show $EY>0$. Give a lower bound on $m$ in terms of
$C,N,E,Y$. Can you give a lower bound using just $C,N$ and
the initial energy? When does it rule out one row accounting
for the whole rise? State what this count does not say about
the rows' histories.
