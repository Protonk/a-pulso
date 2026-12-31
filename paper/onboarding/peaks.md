# A peak and a Fourier coefficient

## §1.9.6

### What you may use

For the first two steps, start with the scalar hypotheses in §1.9.6.
Assume $s<H$. The value and slope of $F$ are continuous on $[s,H]$
and have the stated right derivatives on $[s,H)$. You may use
elementary calculus and convexity.

[Read §1.9.6](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-how-far-away-negative-peak-must)

### Stop the recorder early

1. The recorder stops at $c=s+(H-s)/2$. What signs can $F(c)$ take?
   If $F(c)=0$, what follows about the motion on $[s,c]$? Prove your
   answers without assuming an endpoint sign at $H$.
2. Now take $s=0$, $H=1$, $K=6$. You know $F\ge0$ on $[0,3/10]$,
   $F'(3/10)\ge0$ and $F(17/20)\le0$. Could $F$ have been nonzero
   anywhere on $[0,17/20]$? Give an argument using §1.9.6 alone.
   Before applying the distance bound, explain why your tangent
   point $u$ lies at or before the negative peak $x$.

## §1.9.7

[Read §1.9.7](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-clamped-start-forces-positive-finish-or-silence)

### Change which intervals are available

1. List the endpoints $b$ of the prefixes on which the proof uses
   the curvature bound. Suppose it is available only for
   $b\in[c,H]$. Does the proof still go through?
2. Now suppose the **only** bound is $F''(t)\ge-KM_H$ throughout
   $[s,H)$. On $[0,1/2]$ with $K=19$, does a nonpositive finish
   force silence? Prove the implication or give a function satisfying
   the modified hypotheses that disproves it. Identify where the
   original argument needs more information.

## §1.9.8

### Return to the fluid

Use the following facts from §§1.1.1, 1.7.3–5 and 1.9.4–5.

A Fourier key $k$ names the exponential $e^{ik\cdot(x,y,z)}$.
A cosine has coefficient $1/2$ at each of its two opposite keys.
The unedited vertical waves are

$$
 u^X(t)=a(t)e_z\cos x,\qquad u^Y(t)=a(t)e_z\cos y.
$$

Give each fluid the kick $4e_x\cos y$ at $s$ and continue under
its own original drive. Put $p(t)=e^{s-t}$ and
$h(t)=4p(t)e_x\cos y$. The edited fields are

$$
 v^X=u^X+h+w e_z\quad\text{(blue)},\qquad
 v^Y=u^Y+h\quad\text{(gold)}.
$$

The excess $w(x,y,t)$ is independent of height and starts at zero.
Its coefficient at $(1,m,0)$ is
$4z_m$. The entire blue vertical field uses only keys with first
coordinate $\pm1$. The central $z_0$ is real. Put
$F=-\operatorname{Re}z_0/(4p^2)$ and $R_2=\operatorname{Re}z_2$.
Write $Y_b$ for the supremum of $|z_j(t)|$ over $j\ge2$ and
$s\le t\le b$. Then $F(s)=F'(s)=0$ and on every prefix $[s,b]$,

$$
 F''=(1-8p^2)F+2R_2+a/4,\qquad
 |R_2|\le Y_b\le6M_b,\qquad M_b=\max_{[s,b]}|F|.
$$

For a real $C^1$ profile $a$, both replays reach the requested dates
and have positive fresh readings. The reading $G$ asks about the
unforced evolution **started at the date in question**. For the
shear, $G(h(t))=e^{-8p(t)^2}$.
At any fixed time, a vertical field $v$ independent of height may
be zero. If $v\ne0$, then $0<G(h+v)<G(h)$.

[Read §1.9.8](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-one-coefficient-orders-two-fresh-readings)

### Which comparison have you proved?

Use a kick at $s=0$ and a new profile. Take
$a(t)=t^2(1/3-t)^2$ on $[0,1/3]$ and zero elsewhere. Observe
the same replay at $H=1/4$ and $H=1/2$.

1. Check the hypotheses at both dates. Why is the zero alternative
   in §1.9.7 impossible?
2. At each date write the real vertical coefficient at $(1,0,0)$
   for the original blue wave, the edited blue field, the edited
   gold field and the shear. Give bounds where needed. Where does
   gold carry its vertical wave when that wave is present?
3. Use **only the strict drop** proved in §1.9.8. At each date
   substitute zero for the total blue coefficient in that inequality.
   Is it compatible with the inequality? What can you infer about the
   whole vertical field?
4. Give the strongest comparisons of the three fresh readings for
   blue, gold and the shear that follow by the argument in §1.9.8.
   State the premise of each strict inequality. What bound remains
   when strictness is undecided?

### Check your comparison at the earlier date

Keep your first answer. At $H=1/4$, retain only the shear $h(H)$,
the allowed Fourier keys and the strict drop at $(1,0,0)$. Give
two possible **total** vertical fields $v$ with exactly the same
coefficient at that key. For one, obtain $G(h(H)+v)=G(h(H))$.
For the other, obtain $G(h(H)+v)<G(h(H))$. In each case compute
the change from the original blue coefficient.

These are examples at a single date. You need not realize them
by a replay. Reserve estimates from the curvature equation for
the further questions.
