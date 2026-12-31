# A coast and its continuation

## §1.2.4

### What you may use

From §§1.1.1–3, 1.1.6 and 1.2.1 take the following facts.

* A coast from a state $a$ follows the unforced solution $S_t a$ for
  $0\le t<T_a$, where $T_a>0$ may be infinite. The norm $W_{-1}$
  measures differences between states.
* A path accumulates action $A$ and has discount $e^{-A}$. Discounts
  start at one, decrease or stay constant, multiply across joins and
  are positive at attained times. Write $I_a(t)$ for action on the
  coast and $q(t)=e^{-I_a(t)}$. At a finite maximal time $T_a$,
  $q(t)\to0$ as $t$ approaches $T_a$ from below.
* The reference motion $V$ reaches $h$. Its discount is $p(t)$.
  A continuous $r\ge0$ bounds the residual of its unforced equation
  in $W_{-1}$. A true coast has zero residual. On the common attained
  interval the states $S_t a$ and $V(t)$ are velocity fields.
  Their distance $x(t)=W_{-1}(S_t a-V(t))$ is continuous.

The stopped comparison (1) applies at any common time $t$ for which
$x\le1/3$ throughout $[0,t]$, including a first contact with $1/3$.

$$
 |p(t)-q(t)|+3p(t)x(t)
 \le 3x(0)+3\int_0^t p(v)r(v)\,dv.
$$

[Read §1.2.4](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-ensure-that-coast-reaches-its-end)

### Price a proposed coast

1. You know $p(h)=3/5$ and $E=3/10$. Does the coast reach $h$?
   Give bounds on $q(h)$ and $x(h)$. Explain why your proof can start
   before you know whether $S_h a$ exists.
2. Keep $p(h)=3/5$ and raise $E$ to $3/5$. Which parts of the
   reasoning still work? What can you conclude about arrival?

## §1.2.5

* The fresh reading $G(a)$ belongs to $[0,1]$. It is positive exactly
  when $T_a=\infty$. On an attained coast $G(a)=q(t)G(S_t a)$.
  Also $|G(a)-G(b)|\le3W_{-1}(a-b)$.

[Read §1.2.5](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-test-far-end-even-arrival-uncertain)

### Interpret a zero

1. A colleague objects that (1) gives no control after first contact.
   Account for (3) if contact occurs, if $x(0)>1/3$, and if the
   coast ends without contact at $T_a\le h$. Explain why a single
   $E$ suffices.
2. A device reports $K_hG(a)=0$. Which possibilities remain? Choose
   a second stable test that distinguishes them. Interpret both
   possible outcomes of your test.

## §1.2.6

A kick $d$ adds $d$ at the current clock and leaves the action unchanged.

[Read §1.2.6](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-carry-test-backwards-through-list)

### Change a kick, then run the same list

Both experiments carry a prior discount $w>0$. Define their reports
as the final discounted $G$, including $w$, extended by zero if an
instruction fails.

* For $R_a$, attempt the true coast from $a$ to $h$, kick by $d$,
  then execute a finite list $C$.
* For $R_V$, follow $V$ to $h$, kick by $d'$, then execute the same $C$.

1. You know $p(h)$, $E$, $w$ and $D=W_{-1}(d-d')$. Find an upper
   bound $B$ for $|R_a-R_V|$ retaining both discounts. It should work
   for every length of $C$ without any smallness assumption. Justify
   your comparison even if a coast in just one experiment fails.
2. Suppose $R_V>B$. What does this certify about the instructions in
   the first experiment? What does it certify about the unforced
   future from its final state?
