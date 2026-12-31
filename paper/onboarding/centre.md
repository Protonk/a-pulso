# Two replies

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

[Read §1.12.7](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-test-distance-to-answer)

### What would you ask?

Change the order of choice in (10) for this exercise. Which choice
could you make **after** fixing the acceleration on the printed page?
Now give each stable test its own threshold for each error. Above
that threshold the estimate still holds for every state and date.

Fix one unforced coast with discount $p\ge\eta>0$ at its date.
Before choosing the acceleration, which endpoint can you name?
Write down two stable tests now. What does each reply tell you?

Given $\alpha>0$, choose errors for those tests. Show that the
forced run arrives and that $3X(S_ta-c)<\alpha$ at its endpoint
$c$ for all sufficiently large accelerations. Can you meet the
same target for a finite list of coasts? Which part of this
argument would need attention for an infinite list?

## §1.12.8

Here $T^{g_\lambda}_{0,t}$ gives the forced reply. Recall that
$G(a)>0$ exactly when the unforced run from $a$ lasts forever.
For §1.12.6 you may use that a global unforced run has forced
discount at least $G(a)/2$ at every date for all sufficiently
large accelerations, with arrival at every such date.

[Read §1.12.8](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-recover-lifetime-reading)

### Which promise did you spend?

Keep the changed promise of §1.12.7. Which tests need a threshold
to compare the two infima? Derive the error bound, including the
case where an infimum is never attained.

Now set aside §1.12.6 and work just with nonincreasing discount
records in $[0,1]$ starting at one. Keep the comparison for test one,
but allow its threshold to depend on the date. At each fixed $t$,
the forced reading still converges to the unforced reading as
$\lambda\to\infty$. We see each forced record through $t=\lambda$,
always at least $1/2$ so far.

1. Choose a date first. Which records include it? Bound the
   unforced reading there and then $G(a)$.
2. Choose one $\lambda$ first. Must the same bound hold for
   $F_\lambda(a)$? Give one unforced record and a family of forced
   records. Check their starting values, every displayed prefix,
   each fixed-date limit and each infimum. Which conclusions concern
   the records alone?
