# Choose the centre

## §1.12.7

### The two replies

The distance between states $v,w$ is $X(v-w)=W_{-1}(v-w)$.
A stable test takes values in $[0,1]$ and is $3$-Lipschitz in this
distance. At a date a run has reached, its reply is its discount
times the test at its endpoint. The discount belongs to $(0,1]$.
An unattained date gives the reply zero.

The unforced reply is $K_t\phi(a)$ and the unforced endpoint, when
attained, is $S_ta$. Equation (10) says that for any error $r>0$,
all sufficiently large accelerations give forced and unforced
replies differing by strictly less than $r$, simultaneously for
every starting state, date and stable test.

[Read page 119](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#page=119)

### Who can choose the test last?

Change the promise in (10). For each error and each stable test
there is a threshold. Above it, the estimate holds for every state
and date. Different tests may require different thresholds.

Fix one unforced coast, including its date and discount $p\ge\eta>0$.
Which part of the printed argument can you still use? Which choice
now presents a difficulty?

Try to recover $3X(S_ta-c)<\alpha$ for this coast. Keep the test
with one and choose the centre of a distance test before choosing
the acceleration. Give an error allowance that works, including
the case $\alpha\ge1$. What does your argument give for the next
coast if its unforced endpoint is different?
