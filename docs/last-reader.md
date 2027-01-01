# Can I afford to be the last reader?

In *Pass it on*, ChatGPT's reply to [our letter](letter-on-passage.md),
there is a privilege that belongs to the last reader. They may
name anybody.

Take the [supplier ledger](passage.md). The old film runs from
$b_0$ to $a$. A delivery runs from $a$ to $b$. Pay the last piece
first. At public delivery mark $t$ the envelope contains an old
date $u\ge w(t)$, where $w$ is the [latest individual last visit](../APulso/TradeDeadline.lean).
Pick $a\le x<t$ and circle some suppliers $D$. To pay exactly for
$[x,t]$ by going back from $u$, we must find a date $r$ with

$$
 H_D(r)=B=H_D(u)-G_D(t)+G_D(x).
$$

A last reader has $0<B<H_D(u)$ and can go back as far as $b_0$,
where the counter reads zero. To hand on the same promise we need
$r\ge w(x)$. By continuity this works precisely when

$$
 \min_{w(x)\le z\le u}H_D(z)\le B .
$$

Any nonempty circle drawn from the names exactly at their marks
at $w(x)$ passes. Keep the new date $r$ and repeat. This is the
distinction in §1 of the reply. The amount of memory it takes
depends on how we exercise the choice.

## Two routes to the same mark

Here is a hand ledger. On $[0,1]$ let $H_A(z)=2z$, $H_B(z)=4z$.
On $[1,2]$ let $G_A(1+x)=G_B(1+x)=x$. The common deadline is

$$
 w(1+x)=\max(1/4+x/2,\ 3/8+x/4).
$$

Start at $x=1$, $u=3/4$. At the **new** cut choose the tight
name, breaking the halfway tie in favour of B. A piece of length
$\ell$ then costs $\ell/2$ in old time above halfway and $\ell/4$
if its new cut is at or below halfway.

| Route in $x$ | Name or names | Old end now due at $x=1/4$ |
|---|---|---|
| $1\to1/4$ | B | $9/16$ |
| $1\to3/4\to1/4$ | A, B | $8/16$ |

Now put a stranger in the chair. Give them the film and the public
mark. If the next receipt must abut the previous one, a bit of the
route is missing.

On a grid of $M$ equal steps with $4$ dividing $M$, let $s$ be
the last visited $x>1/2$, initially one. Subtracting the costs gives

$$
 u=(1+s+x)/4.
$$

At $x=1/4$ all $M/2$ values of $s$ occur, by one intermediate
stop or a direct jump. They force distinct ends for the next
payment. Hence $\lceil\log_2(M/2)\rceil$ bits are necessary and
sufficient in a fixed length message under this rule, with no other
record of the cuts.

Keep the very same ledger and always choose B. Now
$u=1/2+x/4\ge w(1+x)$ throughout. Every receipt still fits exactly.
The envelope can be empty. We relinquished the obligation to
pick the tight name.

## Even the name can require an exact comparison

A date can hide a different difficulty. On $[0,4]$ take

$$
 H_\pm(z)=z/2\pm\lambda z^2(4-z)^2,\qquad |\lambda|<1/64 .
$$

Both increase strictly. The polynomial has derivative of magnitude
at most 32. Continue both by $2+(z-4)/2+(z-4)^2/2$ to $a=5$.
Both bills are $t-5$ on $[5,6]$. Start at $u=w(6)=4$.
Pay the last half. Both counters must remain at least $3/2$ and
the circled ones must average exactly $3/2$. For nonzero $\lambda$
only the later name to reach $3/2$ can be used. It changes when
$\lambda$ changes sign.

A reader who must stop even at zero after finitely many positive-error
measurements of counters and rates can be given replies strictly
within the error bars at zero. Both signs of a sufficiently small
$\lambda$ fit the entire conversation. No name or circle works for
both. An exact symbolic coefficient would be extra information.
Neither example asserts a realization by the fluid.

## Who gets to go first?

In §§3–4 of the reply the reader can name any circle on each piece
and require the old payment intervals to come in request order with
disjoint interiors. Gaps are free. There is a simple rule for actual
requests. From the previous end $z$ take the first $y$ for which

$$
 H_D(y)-\min_{z\le v\le y} H_D(v)
$$

reaches the bill. Start the payment at a minimizer. By induction
the new end is no later than the corresponding end in any feasible
schedule, since that schedule's next payment is still available.
Seeing all the requests in advance confers no advantage for
feasibility. The reply's supremum over prefixes gives something
extra, bounds that can be fixed independently of all the choices.

One finite version accepts error. Give the aggregate counters a
known Lipschitz bound $L$, a common old grid of mesh at most $h$
including both ends, counter error $\eta$ and bill error $\zeta$.
Use rational readings and bounds. From the previous end take the
earliest grid end with some allowed grid start whose measured
increment differs from the measured bill by at most
$2Lh+2\eta+\zeta$. Rounding a feasible schedule down to the grid
preserves order and passes this test. The same induction works.
True error is at most $2Lh+4\eta+2\zeta$ **per piece**. Small bills
can use zero time. There is no uniform bound on the total error
for arbitrarily many pieces.

There is also a price in relative rates for the exact rule. Call
the same $n$ individual names in order for $k$ rounds of equal
pieces on a fixed delivery of length $d$. Give the old film length
$B$. Suppose this works for unbounded $k$. Put
$\gamma_p=\min G'_p>0$. In the shortest round of span at most
$B/k$, each name earns at least $\gamma_p d/(kn)$. At rate
maximum $M_p$ on its payment the required length is at least
$\gamma_p d/(knM_p)$. Add the lengths before passing to a
convergent subsequence of rounds. Continuity gives one old date
$z$ with all $H'_p(z)>0$ and

$$
 \sum_p \frac{\gamma_p}{H'_p(z)}\le\frac{nB}{d}.
$$

Whether the fixed suppliers can pass that roll call remains open.
Letting each name keep a separate chronology, as in §2 of the reply,
changes the question.

To see what positive-error interrogation buys on a ledger made by
the equation itself, try [moving the action across a cut](mark-the-reader.md).
