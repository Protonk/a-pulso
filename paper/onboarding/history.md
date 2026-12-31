# Half a movie and one height

## §1.9.11

### One lifted period

The label is $r\in I=[-\pi/2,3\pi/2]$ with endpoints identified.
The two horizontal coordinates are known. We record a real lifted
height $Z_r(t)$, so the instrument counts complete vertical turns.
Its time derivative is the vertical speed $U_r(t)$. Both are continuous
in the label. A movie records all clocks from the push at $s=1/2$
through a fixed $T>s$.

[Read §1.9.11](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-recover-one-half-moving-thread-from-other)

### What does half mean?

1. At one clock a reader has heights throughout $B=[-\pi/2,\pi/2]$.
   Another has them throughout $A=[0,\pi]$. Using just the height
   symmetry, continuity and endpoint identification, which reader
   can fill in the frame? Exhibit two indistinguishable continuous
   records for any failure. No fluid realization is required here.
2. Remove both endpoints from $B$. Now remove also the entire open
   middle third of that window. What changes at each step?
   Give a criterion for an arbitrary observed set $S$ and justify it.

## §1.10.1

[Read §1.10.1](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-which-labels-suffice-by-reflection)

### A different instrument

Use the same clock interval and horizontal motion. Keep the opposite,
continuous speeds at $r$ and $\pi-r$. Allow arbitrary continuous push
heights for the moment. Their values never enter the speed law.

1. What replaces the height reflection identity? If heights are observed
   on $B$ for all times, what else is needed to recover the hidden half?
2. Now observe only the vertical speeds on $B$ for all times. You are
   told the push heights were opposite at each reflected pair. You
   may also read the height of label $0$ once, at a time of your choice.
   Does that suffice for the entire movie of heights? Certify your
   answer within these assumptions.

## §1.10.2

[Read §1.10.2](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-opposite-speeds-leave-free)

### The actual prehistory

Return to the blue experiment and the speed instrument. Start each
particle at $(r,r,0)$ at time zero. The original velocity is
$b(t)e_z\cos x$, sustained by $(b'+b)e_z\cos x$, with $b$ a signed
$C^1$ profile on the line. The kick is $4e_x\cos y$ at $s=1/2$.
The profile is unknown. The replay from the push depends only on
$b(s)$ and the force from then on. Each
such replay exists through $T$. Its vertical speeds are independent
of height and have the symmetry in §1.9.11.

1. You have all speeds on $B$ from the push through $T$, plus one
   lifted height at label $q$ and time $\tau$ in the movie. For which
   choices can you recover every height from the push onward?
   Give a reconstruction rule. If only the measured height is in error
   by $\delta$, how large can the resulting height error get?
2. For any claimed failure, produce two actual profiles witnessing
   it. Preserve both the initial velocity and all velocities from the
   push onward. Check the force at the join. What changes if the
   original profile is known exactly?

## §1.10.3

[Read §1.10.3](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-single-unknown-in-blue-movie)

### How much can the drive hide?

In one comparison the two profiles have the same integral before
the push. In another the two profiles have the same value and
derivative at the push. Assume that their speed movies on $B$ agree.
Which condition forces the same post-push positions? Show your reasoning.

## §1.10.4

### The pulse used in this step

In §1.9.1 the function $P$ is $-\tfrac85\sin^4(\pi t)$ on
$[0,1]$ and zero elsewhere. Its first two derivatives vanish
at both endpoints.

[Read §1.10.4](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-change-past-and-keep-replay)

### An instrument with no turn count

Assume two real heights look identical to the instrument exactly
when their difference is an integer multiple of $2\pi$. You still
have all the exact speeds on $B$ throughout the movie. Would
recording the **entire height trace** of label zero with this
instrument suffice to recover all particle positions, even just
modulo $2\pi$? An example must be a pair of actual profiles.

## §1.10.5

[Read §1.10.5](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-one-lifted-height-at-any-clock)

### Choose a second label

Keep the exact speeds on $B$. In this question **every height
reading is modulo $2\pi$**, even when exact. The goal is to recover
the entire movie of **lifted heights**, including all turns.

Can any single choice of label succeed if you get all its readings?
If you can pick two labels, can one exact reading at each recover
every lifted height? Choose your labels, check your claim and
distinguish exact recovery from stability if you can.

## §1.10.6

[Read §1.10.6](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-two-positions-without-turn-count)

### Ninety-nine turns

Both markers measure modulo $2\pi$. A visitor claims to have two
blue drives with the same initial velocity, identical replay velocities
and the following properties at **every** replay time.

- The circular readings at $0$ agree exactly.
- The circular readings at $\pi/4$ differ by less than $1/40$ radian.
- The lifted heights at $0$ differ by more than $600$.

Can you supply such drives and certify the numbers without rounding?
You may use $99^2-2\cdot70^2=1$ and $31/10<\pi<22/7$.
Does the claim conflict with the uniqueness in §1.10.6?

## §1.10.7

[Read §1.10.7](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-how-close-two-different-records)

### Set the marker before the replay

Now suppose $|C_b|\le M$ for a given $M>0$. You may place one
marker at a label of your choice. It measures height **modulo**
$2\pi$ at one clock. The speeds on $B$ are still exact.

1. Can you recover every lifted height? Choose the label using only
   $M$ and give a rule for recovery.
2. For two possible movies with the same observed speeds, write $d$
   for the shorter arc distance between their readings. Can you
   bound the largest lifted height difference by $K d$, uniformly in
   the two movies? How small can you make $K$ by placing the marker?
   Justify any claim of optimality using actual profiles.

### Check your distance

Keep your first answer. Put $M=3\pi/4$ and place the marker at
$q=0$. Compare the two extremes $C_b=\pm M$. Write down the lengths
of **both** arcs between the readings and take the smaller one.
For this marker, does exact recovery work? Is there a finite uniform
factor? What is its best value and is this the best marker?
