# Can the next reader pass it on?

A reader opens the [announcement](announce.md) and certifies that
the watches still agree. Can they leave somebody else the same
chance, using only the answers they just heard?

**Once, yes.** The first reader who accepts can always seal a
new number for the second. To go on renewing, look at **which
kick won**. Mark some of the kicks in advance. A win by a marked
kick lets the reader start the whole argument again.

Keep the [same company and launch conditions](announce.md#announce-at-the-first-qualifying-tick).
Let $B$ bound all settings when the announcer launches last.
At the announcer's first qualifying tick at $N\ge128B$, everyone
holds $N$. The watches keep running on the same forced film.
Take the subsequent readings at any later attained cuts in order.
They need not be ticks. A certificate concerns the instant sampled.
It says nothing about the time taken by arithmetic or delivery.

## One list for everybody

Use $W=W_0(u)$, $\alpha=1/64$, $w=W/(\alpha N)$. Write $L(v)$
for the sum of lengths of the Fourier coefficients of $v$ at
$0<|k|<N$, divided by $\alpha N$. Fix $r=2^{-18}$.

From $N$ alone make the [finite mesh](mark-the-reader.md#give-the-reader-a-size)
of rational solenoidal polynomials $v$ covering $W\le\alpha N$
within $r$ in $W_{-1}$. List the kicks $-v$. Mark a kick when
$L(v)\le45/128$. The mark can be decided by algebraic comparison.

At any cut the [reply](mark-the-reader.md#what-is-on-the-table)
to $-v$ is $pG(u-v)$, where $p=e^{-A}$ and everyone counts
action $A$ from the same origin. Each question tries an unforced
future. It leaves the film alone. We assume access to rational
reports within any requested positive error.

At the announcement refine the reports until the largest true
reply is enclosed in $[l,(513/512)l]$ for a rational $l>0$.
Seal $q=(61/64)l$. Here and at every renewal pass only $N,q$.
The number of digits may grow.

1. At the new cut ask the list **once**, to error $\zeta=qr^2$.
   Keep the largest report $m$, breaking ties by list order.
2. If $m\le q+\zeta$, decline to certify. Otherwise certify
   agreement.
3. On acceptance with a marked winner, seal
   $q'=(61/64)(m-\zeta)$ for the next reader.

For just two successors, the first can omit the mark test in
step 3. A refusal gives no verdict on agreement.

## How much room does the announcement leave?

Call the first visit to $w=3/8$ after the announcer's launch
the crossing. Nobody can leave $N$ before it. The [announcement
argument](announce.md#why-it-works) places the announcement
before the crossing. We can sharpen its estimate.

By entry to $N$ the announcer has already waited $4/N^2$ at
$N/2$. From entry until the crossing the mass at $|k|\ge N$,
in units of $\alpha N$, is at most

$$
 \frac{e^{-4}}{128}+2\alpha(3/8)^2+\frac1{16\cdot128^3}
 <\frac5{1024}.
$$

Apply the [high row bound](when-they-meet.md#why-the-grid-can-stay-put)
from launch, where $w\le1/128$. This works between ticks too.
At the preceding unqualified tick the raw sum, its rounding loss
and this tail give $w<(328+36+5)/1024$. If there was no such
tick use $19/64$ at entry. Add at most $1/300000$ for one wait.
Thus at the announcement $w<370/1024$.

From **any** such reading before the crossing, reaching $384/1024$
costs more than $1/8$ in action. Indeed, from the last visit to
$370/1024$ apply the [growth estimate](when-they-meet.md#one-common-interval)
$W'\le(9/8)W^3/4$. The action is at least

$$
 \frac{32}{9}\log\frac{384}{370}
 \ge\frac{32}{9}\left(1-\frac{370}{384}\right)
 =\frac7{54}>\frac18 .
$$

If the crossing never comes, the watches keep $N$ to the end
of the film.

## What the winning reply pays for

Whenever the mesh covers the state, some reply reaches
$(1-2r^2)p$ by the [small norm estimate](../paper/A-PULSO.md#117-a-small-initial-norm-guarantees-a-global-coast).
This makes the opening search terminate and gives
$(509/513)p\le l\le p$. Thus

$$
 (16/17)p<q\le(61/64)p .
$$

Suppose the seal leaves more than $1/16$ of action to the
crossing. Write $a$ for the action since sealing, $p'=pe^{-a}$.
Every true reply is at most $p'$, even outside the mesh.
Acceptance gives $p'\ge m-\zeta>q$. Hence $a<1/16$ since
$e^{1/16}\ge17/16$. Everybody still holds $N$, and the new
state is covered.

Conversely, if $a\le1/32$ the state is covered and
$p'\ge(31/32)p$. Some true reply clears $q+2\zeta$, so every
allowed rounding accepts. Indeed

$$
 (1-2r^2)(31/32)>(1+2r^2)(61/64).
$$

On acceptance $\zeta<r^2p'$. The report for the best true reply
is at least $(1-2r^2)p'-\zeta$. The winning report is at least
as large. Subtract its error too to get

$$
 (509/513)p'\le (1-4r^2)p'\le m-\zeta\le p'.
$$

So the new number has the same bounds relative to $p'$. Even
without the mark the first renewal leaves more than
$1/8-1/16=1/16$ to the crossing. This buys the second decision.

### What the mark adds

On acceptance every winning candidate $v$ has
$p'G(u-v)\ge m-\zeta$. Thus its unforced coast is global with action
$I\le-\log(1-4r^2)<8r^2$. In its first $N^{-2}$ units of time
some frame has mass at most $N\sqrt I$ by averaging.
[Run the low rows backwards](prepare-the-question.md#why-the-same-kick-works).
Heat costs at most $\mathrm e$, and the integrated transport
term before that factor costs at most $NI$. Therefore

$$
 |L(u)-L(v)|\le L(u-v)
 \le 3\cdot64(\sqrt I+I)
 <3\cdot64(3r+8r^2)<1/256 .
$$

For a marked winner this gives
$w<(360+4+5)/1024=369/1024$, including the tail of the actual
forced film. This restores the full $1/8$ promise. Conversely
if $w\le11/32$ every winner on acceptance is marked.
These bounds allow ties.

There is also a rule with one extra bit. Set it at the announcement
and at each marked renewal. An unmarked winner may renew on
acceptance if the bit is set, clearing it in the process.

[Lean checks](../APulso/Renew.lean) the numerical implications
and their iteration in `Chain.sealed` and `Chain.before`.
The proof tracks action left to the crossing.
If the crossing never comes, on any finite chain use the action
through the last sample plus one instead. The mesh, spatial
estimates and examples are hand arguments.

## Can we keep going?

Take cuts with at most $1/32$ of action between handoffs and
$w\le11/32$ at each new cut. Every reader accepts and renews.
For instance hold the [cosine shear](announce.md#what-a-late-reader-cannot-reconstruct)
at its $11/32$ plateau. There the raw reports sum to at least
$44N^3-2$, so the announcement comes by the first plateau tick
at $N$. Hand on the number at every tick. Each full wait on
the plateau costs $(11/32)^2/64^2$. Over $2^{16}$ such renewals
the film spends $121/64$ in action. We can hold the plateau as
long as we like. On a [miss](water-clock.md#the-instructions), no
chain at this fixed $N$ can follow the film all the way to its
end. The watches eventually leave.

Now try renewing on every acceptance without looking at the
mark. Use the [two pulses](announce.md#what-a-late-reader-cannot-reconstruct)
with the other watch launched at zero and the announcer last
at $(1-\sqrt2/4)/N^2$. Start the ramps after both launches.
In the announcer's wait the other watch still ticks at phase
$\sqrt2/4$. Take a new reader at every announcer tick from the
announcement through the pulse.

Throughout, $w<1/2$. Each wait costs less than $1/16384$ and
the mesh covers every sample. So the numerical test keeps
accepting and the numbers keep their discount bounds. The
two films give identical states and actions at all these ticks.
The new readers can hear exactly the same answers. Yet the
other watch rings at the peak of the narrow pulse. At the
next handoff it holds $2N$ on one film and $N$ on the other.

What stopped the guarded chain? Already at the tick opening
that wait the low mass is $3/8-4/(128N^3)$. No winning kick
there can carry the mark.
