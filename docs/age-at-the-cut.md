# What can one earlier frame do?

Give a reader access to the [kick table](mark-the-reader.md) at a
cut. Ask how much action the water has spent. One high wave can
defeat a reader who has to stop after finitely many noisy questions.

Let the reader ask questions at **one earlier cut** as well. Tell
them only which came first. If there has been any motion between
the two, they can recover the later action and velocity to any
requested accuracy. They need no size estimate on the velocity
at either cut.

Now try to recover the earlier action instead. Even knowing the
exact elapsed time and being allowed to keep asking questions
arbitrarily far into the future can fail to buy the same right.

These are hand arguments. They use the [periodic normalization](../paper/A-PULSO.md#111-the-problem-at-an-attained-instant)
and the [collision of finite transcripts](../APulso/AcrossCut.lean)
from the previous experiment.

## A change buys a little time

Take attained cuts $s<t$ on one arc. There are no kicks between
them. Allow a continuous prescribed projected force with a public
upper bound $W_0(g)\le F$. In particular we can take $F=0$.
The history before $s$ may already have spent action. At either
cut $z$, write $p_z=e^{-A(z)}$ for the cumulative discount.
The reader can ask for

$$
 R_z(d)=p_z G(u(z)+d)
$$

within any positive rational error. Each question starts afresh.
It asks about switching off at the cut with that kick. The reader
does not see the clock, the action or the velocity.

Suppose the two tables differ. Find a rational trigonometric kick
$d$ and a positive rational $\gamma$ certifying
$|R_t(d)-R_s(d)|>\gamma$. Interleave the enumeration of kicks
with refinements of the replies already requested. Density and
[continuity in the kick](../paper/A-PULSO.md#113-the-price-of-a-residual)
make this search terminate. The tables must differ if the velocity
is ever nonzero between the cuts. The maximum of each is its
discount and the action has strictly increased.

Put $D=W_0(d)$ and $h=t-s$. We claim

$$
 |R_t(d)-R_s(d)|
 \le \left(3F+3W_1(d)+\tfrac52 D^2\right)h+5D\sqrt h .
$$

A certified difference therefore gives a positive rational **lower**
bound $h_0$ on $h$. Halve a trial duration until its right hand
side is strictly below $\gamma$. Rational upper bounds for the
coefficients suffice.

To prove the claim, use $V=u+d$ on the intervening arc as a
reference. Put $S=W_0(V)$, $W=W_0(u)$ and let $P,Q$ be the
discounts of $V,u$ respectively, both starting at one at $s$.
The mixed estimate in [§1.1.4](../paper/A-PULSO.md#114-pair-the-two-transport-terms),
applied to $u=V-d$, bounds the residual in $W_{-1}$ by

$$
 F+W_1(d)+DS+D^2/2 .
$$

The [residual price](../paper/A-PULSO.md#113-the-price-of-a-residual)
is three times its integral weighted by $P$. To replace $P(t)$
by $Q(t)$ use

$$
 (Q-P)'=-W^2(Q-P)+P(S^2-W^2),\qquad
 |S^2-W^2|\le 2DS+D^2.
$$

The extra cost is at most $\int_s^t P(2DS+D^2)$. Since
$\int_s^t PS^2=1-P(t)\le1$ we have $\int_s^t PS\le\sqrt h$.
Add the costs and multiply by $p_s\le1$. This is a version of
[moving a kick](../paper/A-PULSO.md#1610-move-a-fixed-kick-through-the-schedule)
that needs no advance action allowance.

## A little time buys a size

Find a rational $p>0$ below some later reply, again enumerating
kicks and refining precision. This search terminates because the
maximum $p_t$ is positive at an attained cut, even when $G(u(t))=0$.

The [row estimate](when-they-meet.md#one-common-interval) gives
$W'\le W^3/4+F$. Thus $Z=W e^{-A/4}$ satisfies $Z'\le F$. Over
the last $h_0$ units of the arc we have $Z\ge Z(t)-Fh_0$ and

$$
 \int_{t-h_0}^t Z^2
 =2(e^{-A(t-h_0)/2}-e^{-A(t)/2})\le2 .
$$

It follows that

$$
 W_0(u(t))\le p^{-1/4}\left(Fh_0+\sqrt{2/h_0}\right).
$$

Round this bound up. The [finite search for a cancelling kick](mark-the-reader.md#give-the-reader-a-size)
now recovers $A(t)$ and $u(t)$ to prescribed positive error, with
velocity error measured in $W_{-1}$. No earlier size, clock origin
or duration was supplied. What the earlier cut had to provide was
a **witness to change**. Even a single old answer with its kick
and error bar suffices if a new answer separates from it.

The reader assumes access to numerical replies. Computing $G$ is
a separate problem. If the tables agree, the search for a change
will not stop. Equality would imply rest on this arc, but the
reader is given no equality test.

## Ask about the first cut

Here is an obstruction even on analytic unforced coasts, with
the launch hidden. Use shears along $e_y$. Launch $2\cos x$ and
put the first cut at age $\log 2$. The water there is $\cos x$,
the action spent is $3/2$ and the total unforced action is two.
Ask about $d=-\cos x\,e_y$ at this cut and again one unit later.
The replies are $e^{-3/2}$ and $e^{-5/2+e^{-1}}$. There is a
fixed, detectable difference.

Instead launch $\cos x+b_k k\cos(kx)$ for an integer $k\ge2$,
put the first cut at age $k^{-4}$ and choose $b_k>0$ by

$$
 1/2+b_k^2/2+2b_k k/(1+k^2)=2 .
$$

Both waves follow heat. Integrating the square of their summed
lengths gives exactly this total action. Here $b_k\to\sqrt3$
and the action at the first cut tends to zero. Every zero-kick
reply throughout both films is exactly $e^{-2}$.

At elapsed time $r\ge0$ after the first cut, the ordinary amplitudes
are $c=e^{-r}$ and $c'=e^{-r-k^{-4}}$. The extra wave has amplitude
$kb$ with $b=b_k e^{-k^2(r+k^{-4})}$. The second film's discount is

$$
 \exp\left(-2+c'^2/2+b^2/2+2c'bk/(1+k^2)\right).
$$

For any fixed kick the [one-wave estimate](mark-the-reader.md#move-the-action-across-the-cut)
removes the extra wave from $G$ at cost $O((1+W_0(d))/k)$ and
introduces $e^{-b^2/2}$. This cancels the extra square above.
The mixed exponent is $O(1/k)$, and $|c-c'|\le k^{-4}$. The
resulting error in the replies is uniform over **all** $r\ge0$.

Answer a finite adaptive reader strictly inside its error bars on
the first film. Choose $k$ after the reader stops. The whole
conversation, including the certified change, fits the second film
as well. The first action remains ambiguous. This does not affect
recovery at any fixed positive delay.

For the case of equal tables compare rest after spending $a^2/2$
with a fresh wave $ak\cos(kx)e_y$. Its amplitude at age $r$ is
$k b$ with $b=ae^{-k^2r}$. The same cancellation applies with
no low wave at all. Put the two cuts on the wave just $k^{-3}$
apart, the first at launch. The action at the second cut tends
to zero. A reader stopping on the resting film could be facing
this arbitrarily young launch instead.

## Who chooses the question?

We let the reader go back to the earlier cut and try more kicks
until something changes. Suppose the older reader has to write
the questions in the envelope **before the younger reader chooses
a cut**. Can they select a finite list of rational kicks from
the old replies alone, guaranteeing that at least one reply
changes at every positive delay on a nontrivial unforced coast?
Allow refinement of precision. An exact cancelling
kick would work if we already knew the state. The zero kick stays
constant for the entire coast.

[Prepare the question](prepare-the-question.md) gives two ways
to leave a single question and tests what happens if the old
answers must also be final.
