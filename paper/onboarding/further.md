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

This is an extension of the [two replies exercise](centre.md).
On the printed page (10) already gives one threshold for every
stable test. Here we start with the changed promise. Each test
gets its own threshold for each error, valid for **all** starting
states and dates. Consider this proposal.

> Another coast has its own centre and its own threshold.
> We need an extra assumption to get one threshold for every coast.

Which claim about the proof can you support? Which claim about the
conclusion can you support? Try to settle the second sentence.

Can you recover (10) itself, even for tests chosen after seeing the
endpoint? You may only use the form of the replies and the distance
on the state space.

### Two examples to try after your first attempt

Work on a countable set where distinct points are at distance one.
Both discounts are one. A test takes values in $[0,1]$ and is
$1$-Lipschitz. At stage $n$ we compare its readings on $x_n,y_n$.

1. All the points are distinct. A test that is one only at $y_7$
   sees a difference only at stage seven. Find **one** test that
   sees a difference at every stage. Does the sequence meet the
   changed promise?
2. Take distinct $a_1,a_2,\ldots$ and put $x_n=a_n$, $y_n=a_{n+1}$.
   How far is $y_n$ from $x_n$? From the set of **all** the $x$'s?
   Keep infinitely many pairs so that distance to the retained
   $x$'s gives zero on one side and one on the other.

In the second example, which two distances between **different**
pairs should you check before keeping another pair?

### What does one bad reply force?

Suppose there is no common threshold at error $\varepsilon>0$.
At stage $n$ choose a failure at acceleration at least $n$, possibly
with a new state, date and test. Put $\delta=\varepsilon/2$. Discard
enough stages that the two replies to the constant test one differ
by less than $\delta$. If one endpoint were missing, how large
could the error on **any** test be? Compare it with $\varepsilon$.

At one remaining stage write the offending replies as $q\phi(x)$
and $p\phi(y)$, with $x$ the forced endpoint. Use the distance
$d(x,y)=\min(1,3X(x-y))$. In this distance the tests are exactly
the $[0,1]$-valued $1$-Lipschitz functions.

1. If the larger discount is at least $0.4$ and the discounts
   differ by less than $0.2$, how small can the smaller one be?
2. Now prove **both** $\min(p,q)>\delta$ and $d(x,y)>\delta$.
   Check any proposed bound on the reply difference with $x=y$
   and unequal discounts.

### How can one test keep detecting failures?

Start afresh with pairs $(x_n,y_n)$ satisfying $d(x_n,y_n)>\delta$
and discounts $p_n,q_n>\delta$. The pairs need not come from the
same starting state or date.

Keep infinitely many indices so that $d(x_i,y_j)\ge\delta/4$ for
**all** retained $i,j$. Try an open ball of radius $\delta/4$
containing infinitely many points from either side. Also handle
the case where there is no such ball.

Check your ball estimate on $[0,1]$ with ordinary distance.
Take $\delta=0.5$ and the pairs $(0.4,0.91)$ and $(0.6,0.09)$.
Both first points lie in the ball about $0.5$. Find the distances
from $0.91$ to $0.4$, $0.5$ and $0.6$ separately. Which one gives
the distance to the set of first points?

Let $A$ consist of the retained $x_i$. Try $\psi(z)=\inf_{a\in A}d(z,a)$.
Check its range and Lipschitz bound as written.
Give a positive lower bound on
$|q_j\psi(x_j)-p_j\psi(y_j)|$ independent of $j$.
Why does this contradict the promise for a single test even if
you used the whole sequence to define $A$?
