# Further questions

These problems ask for arguments beyond the printed steps. Use them
after the corresponding sequence. A useful partial answer identifies
precisely which estimate stops short.

## What can all the terminal tests recover?

After [the coast sequence](coasts.md), retain just (3) at a single
date for **every** stable test. Suppose $E<p(h)$. What can you
deduce about arrival?

Once both endpoints exist, write $p=p(h)$, $q=q(h)$,
$u=S_h a$, $v=V(h)$ and $x=W_{-1}(u-v)$. What is the largest
possible value of $|q\phi(u)-p\phi(v)|$ over all stable $\phi$?
Give a test on the full state space attaining it.

Does this family of inequalities alone give
$|p-q|+3px\le E$? Work at the level of two weighted states.
Any example here concerns the information in the inequalities.
There is no need to realize the two states and weights by a flow.

## What happens at eight?

After [the peak sequence](peaks.md), keep the curvature bound on
every prefix and replace $KL^2<8$ by $KL^2=8$. Which steps of
the printed proof lose strictness? Does a nonpositive finish
still force the entire motion to vanish? Prove your answer.

## Can a changed coefficient pass through zero?

Return to the [page 107 exercise](peaks.md) with $s=0$ and
$a(t)=t^2(1/3-t)^2$ on $[0,1/3]$, zero elsewhere.
Keep the same blue replay through $1/2$. You now have the
**whole curvature equation** and the bounds from the exercise.

1. At $H=1/4$ can you decide the sign of the total coefficient
   $C(H)$? Derive a bound with explicit constants. What further
   comparison of fresh readings does it justify?
2. By $H=1/3$ the original wave has returned to zero. What does
   this imply about the existence of a date when the edited blue
   coefficient vanishes while differing from the original coefficient?
3. Does the value of this one coefficient at that date suffice
   to decide whether the entire vertical field has vanished?

## Which conclusions survive a change of hypotheses?

After [the two windows](windows.md), try these two independent
checks. Keep your earlier answers.

1. Use only the field descriptions and strict comparison rule from
   page 107. At one date, original blue has vertical field
   $2e_z\cos x$. Edited blue has horizontal shear $h$ and an unknown
   vertical field with longitudinal frequencies $\pm1$. You know
   only that the change in its real coefficient at $(1,0,0)$ is
   strictly negative. Here a cosine has coefficient $1/2$ at each
   opposite key. What is the strongest comparison of the edited
   reading with $G(h)$? Justify sharpness with explicit fields.
   This asks what follows from the given data alone. You need not
   realize any example by an actual replay.
2. In the sampling problem of page 108 keep window $B$ and its zero
   speed report. Suppose $L$ is continuous, even and $2\pi$-periodic,
   with no further symmetry assumed. Which conclusions about $L$
   remain valid on the window and outside it? Prove your answer,
   giving an example for any lost conclusion.
