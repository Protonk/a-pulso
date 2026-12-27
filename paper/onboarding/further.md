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

## Which run reached the kick?

Resume the [comparison after §1.2.6](coasts.md). The two lists
also differ at a later kick by distance $D_2$. All coasts still have
the same prescribed durations.

1. What extra allowance suffices? Use the discount at the later
   kick if you can. Whose discount is it? What if the reference
   fails before this kick but the edited run gets there?
2. Now put three differences in the list, counting the first one
   at $h$. The reference reaches the second but stops before the
   third. The edit reaches all three. Give a bound. For each
   comparison write down which version of each kick the two runs
   would use. Which of those runs are certain to miss the third?
3. What rule would work for any finite number of differences?

## What happens at eight?

After [the peak sequence](peaks.md), keep the curvature bound on
every prefix and replace $KL^2<8$ by $KL^2=8$. Which steps of
the printed proof lose strictness? Does a nonpositive finish
still force the entire motion to vanish? Prove your answer.

## Can a changed coefficient pass through zero?

Return to the [§1.9.8 exercise](peaks.md) with $s=0$ and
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

## What if only evenness survives?

After [the two windows](windows.md), keep window $B$ and its zero
speed report in §1.9.9. Suppose $L$ is continuous, even and
$2\pi$-periodic, with no further symmetry assumed.

Which conclusions about $L$ remain valid on the window and outside
it? Prove your answer. For any lost conclusion, give an example and
check the speed report on the whole window, including both endpoints.

## Can the threshold depend on the test?

After [§1.12.7](centre.md), consider this proposal.

> Another coast has its own centre and its own threshold.
> We need an extra assumption to get one threshold for every coast.

Which claim about the proof can you support? Which claim about the
conclusion can you support? Try to settle the second sentence.

Keep the promise that for each fixed stable test and each positive
error, its threshold works for **all** starting states and dates.
Can you recover (10) itself, even for tests chosen after seeing the
endpoint? You may only use the form of the replies and the distance
on the state space.
