# What can we put in the envelope?

Mark a time in the middle of a delivery. I'll write down one date
before the delivery interval and seal it in an envelope. When you
open it you can still choose which suppliers to ask about.

What can I promise you about **your** suppliers at **my** date?

## Three minutes

Try a ledger on paper. Two suppliers start empty. All rates are
steady within each minute.

| Minute | An outsider pays | The suppliers deliver |
|---|---|---|
| First | 3 to Alice | 0 |
| Second | 3 to Bob | 0 |
| Third | 0 | 1 each to the company |

Each supplier delivers half a unit in each half of the third minute.
Find an earlier interval in which Alice received one unit. Mark
where she received the first half of that unit. Do the same for
Bob. Can you put their halfway marks at the same date?

Bob needs the mark **after** minute one. Otherwise he has received
nothing for the first half. Alice needs it **before** minute one ends.
Otherwise she has nothing for the second half.

Now split each early payment equally between Alice and Bob.
The two counters outside the pair, one for money in and one for
money out, read exactly as before at every instant. This time a mark
at the end of minute one works for both. In the original ledger it
worked for the pair taken together. Between minutes ⅔ and 1 they
received one unit, and between 1 and 1⅓ they received another.

## The amount comes first

Here is the rule behind the marks. Suppose the forced motion
[misses its endpoint](../APulso/TerminalJoin.lean). Choose a cutoff
$b_0$ before the missing date $T$ and a multiplier $m>0$. Take the
[sample, retired keys and fixed suppliers](fixed-suppliers.md)
$F,U,L$ and fix one delivery interval $[a,b]$ of positive length
inside the receiving window. All the dates are before $T$.
Keep $P=F\cup U$ fixed.

Circle any nonempty part $D$ of $L$. Read two amounts on the
recorded motion.

* $H_D(y)$ is the **signed** import into $D$ from outside $D\cup P$
  between $b_0$ and $y$. It can go down. A supplier left outside
  the circle can pay one inside.
* $G_D(t)$ is $m$ times the **gross** trade between $D$ and $P$
  from $a$ to $t$. Take the absolute value on each edge. Every
  supplier delivers throughout the window, so this increases strictly.

By [the earlier payment](fixed-suppliers.md#which-receipts-can-we-add),
$H_D(a)$ exceeds $G_D(b)$ by more than enough to cover 99% of the
closing stock and $m$ times the earlier trade with $P$. Split the
whole difference in half. For each $t\in[a,b]$ set

$$
 h_D(t)=\frac{H_D(a)-G_D(b)}{2}+G_D(t).
$$

The [proof of `prior_cover`](../APulso/PriorCover.lean) takes the
**last** earlier date $f_D(t)$ when $H_D$ visits that level. The
level is strictly between zero and $H_D(a)$. Continuity gives a visit.
After the last one the receipt stays strictly above the level through
$a$. A higher level has its last visit later.

**Divide the delivery again after seeing the marks.** For $x\le y$
the signed import between $f_D(x)$ and $f_D(y)$ equals
$G_D(y)-G_D(x)$. No old mark moves. Disjoint delivery interiors
use disjoint earlier interiors.

## Name the suppliers after opening

Apply the rule to the first ledger with $m=1$, $b_0=0$, $a=2$ and
$b=3$. Halfway through delivery the readings are

| Circle | Received by 2 | Level at 2½ | Last visit to that level |
|---|---:|---:|---:|
| Alice | 3 | 1½ | ½ |
| Bob | 3 | 1½ | 1½ |
| Both | 6 | 3 | 1 |

At a common date [the amounts add](../APulso/TradeLevel.lean).
A trade between two suppliers appears with opposite signs in their
signed imports and cancels. Each edge to $P$ is priced just once.
Thus $H$, $G$ and $h$ all add over disjoint circles. The last column
shows what happens to the dates.

Put **1½** in the envelope. At that date Alice has 3 on her counter
and Bob has 1½. Even if you wait until now to circle names, your
counter reads at least your level. Bob is exactly there. Move the
date back at all and Bob falls short.

For the actual suppliers take

$$
 w(t)=\max_{p\in L} f_{\{p\}}(t).
$$

This [single choice](../APulso/TradeDeadline.lean) increases strictly
with $t$. If $x<y$, take a supplier whose last visit for $x$ was at
$w(x)$. Its last visit for $y$ comes later, so $w(y)>w(x)$.

At $w(t)$ at least one supplier is exactly at its level. Every other
supplier has made its last visit or is making it now. Add the
individual inequalities. **For every nonempty circle** $D\subseteq L$,

$$
 H_D(w(t))\ge h_D(t),\qquad
 H_D(q)>h_D(t)\quad\text{for }w(t)<q\le a.
$$

This date is sharp. Start any earlier and the supplier attaining
the maximum will still be at equality somewhere ahead.

**Can we spend the difference?** In the first ledger $w(2)=4/3$
and $w(3)=5/3$. Between those two dates Alice receives **zero**.
She delivers one. To get exact change for Alice we had to circle
her first.

The date answers a question about a film we have seen through $b$.
It identifies no parcel of energy. [Continuation](../APulso/TerminalJoin.lean)
would supply a motion through $T$ agreeing with the whole earlier
one. If we reach $T$ and [switch off the force](../APulso/ForcedValue.lean),
will the unforced motion last forever? That is a separate question.

## Move the pencil

Try one more ledger. Start Alice and Bob empty. In order, send

1. 2 from an outsider to Alice,
2. 1 from Alice to the company,
3. 1 from Alice to Bob,
4. 1 from Bob to the company.

Circle Alice, then move the circle to Bob halfway through step 3.
Count signed imports across the current circle, leaving trades
with the company out of that counter. You get 2. So does someone
who circles both throughout.

Move the pencil a little earlier. What must you write down just
because you moved it?

<details>
<summary>Try the switch after a fraction x of step 3.</summary>

Alice's counter contributes $2-x$. Bob's contributes $1-x$.
At the switch Bob brings $x$ into the circle and Alice takes
$1-x$ out. Including that change of stock gives

$$
 (2-x)+(1-x)+x-(1-x)=2.
$$

At halfway the missing entry was zero. Both ledgers here are hand
calculations. The fluid [also pays for heat and accounts for
forcing](fixed-suppliers.md#why-the-equation-matters).

</details>

In the theorem you can choose any circle on **one** fixed list.
A new search can change the list, the sample and the window.
[The sample's net receipt can be small](fixed-suppliers.md#how-much-can-they-deliver).
What would you like to be able to carry from one search to the next?

If you want the next reader to have another turn, [can you still
take exact change?](last-reader.md) What if the reader has to
[stop after finitely many questions?](mark-the-reader.md)

## Check the statements

After `lake build` the following Lean client checks the three
steps from a missed endpoint to an exact payment or a common date.

```lean
import APulso
open APulso.CutFlow

#check missed_fixed_suppliers
#check Trade.FixedSupply.cover
#check Trade.FixedSupply.deadline
#print axioms Trade.FixedSupply.deadline
```
