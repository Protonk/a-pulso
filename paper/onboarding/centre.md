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

[Read page 119](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#page=119)

### What would you ask?

Suppose each stable test has its own threshold for each error.
Above that threshold the estimate holds for every state and date.

You have one unforced coast with discount $p\ge\eta>0$ at its date.
Invent your own tests. What would you ask the forced run to learn
how close its endpoint is to $S_ta$? What would each reply tell you?

For a given $\alpha>0$, can you guarantee $3X(S_ta-c)<\alpha$
for the forced endpoint $c$ at all sufficiently large accelerations?
What does your argument give for another coast?

## §1.12.8

Here $T^{g_\lambda}_{0,t}$ gives the forced reply. Recall that
$G(a)>0$ exactly when the unforced run from $a$ lasts forever.
For §1.12.6 you may use that a global unforced run has forced
discount at least $G(a)/2$ at every date for all sufficiently
large accelerations, with arrival at every such date.

[Read page 120](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#page=120)

### Which promise did you spend?

Keep the changed promise of §1.12.7. Which tests need a threshold
to compare the two infima? Derive the error bound, including the
case where an infimum is never attained.

Now set aside §1.12.6 and work just with nonincreasing discount
records in $[0,1]$ starting at one. Keep the comparison for test one,
but allow its threshold to depend on the date. At each fixed $t$,
the forced reading still converges to the unforced reading as
$\lambda\to\infty$. We see each forced record through $t=\lambda$,
always at least $1/2$ so far. Does that give a lower bound for $G(a)$?
Does it give the same lower bound for $F_\lambda(a)$ for any one
$\lambda$? Try numerical records. State what this tells us about
the inference and what it leaves open about the fluid.
