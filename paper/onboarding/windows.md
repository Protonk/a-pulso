# Two windows on a moving thread

## §1.9.9

### From a Fourier row to a moving particle

A label $r$ on the thread has horizontal position $(r+d\cos r,r)$
at the instant of observation. Labels differing by $2\pi$ coincide.
The vertical velocity is independent of height. The speed recorded
at the label is the vertical velocity at this **current** position.
In the four-unit replay, §1.7.7 gives
$z_{-m}=z_m=(-1)^m\overline{z_m}$. The Fourier coefficients are
absolutely summable.

[Read §1.9.9](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-thread-miss-field)

### Two windows of the same length

Here is a question about the sampling argument by itself. Fix any
known real $d$. Allow **every** continuous $2\pi$-periodic complex
function $L$ with the two symmetries in §1.9.9. Make no assumption
that such a function is produced by a flow. The measured vertical
speed is

$$
 U(r)=2\operatorname{Re}\big(e^{i(r+d\cos r)}L(r)\big).
$$

One observer sees all labels in $A=[0,\pi]$. Another sees all
labels in $B=[-\pi/2,\pi/2]$. Each is given only their own window.

For each observer separately, does $U=0$ throughout that window
force $L=0$ everywhere? Prove your answers. For any implication
that fails, exhibit a nonzero $L$ and check its symmetries and the
recorded speeds.

In your argument for $B$, account for the two reflections separately.

1. Which pair of labels gives independent equations for the real
   and imaginary parts of $L(r)$? Where does independence fail,
   and how do you handle those labels?
2. Write down the images of $B$ under $r\mapsto-r$ and
   $r\mapsto\pi-r$. Which identity lets you determine $L$ on the
   other half of the period?

## §1.9.10

### The total vertical field

Return to an attained transverse replay. The unedited vertical wave
is $a(t)e_z\cos x$. For a kick $\varepsilon e_x\cos y$ at time $s$,
the common horizontal shear is
$h(t)=\varepsilon e^{s-t} e_x\cos y$.
The vertical velocity is real, with absolutely summable Fourier
coefficients and only longitudinal frequencies $\pm1$.
At $(1,m,0)$ write $c_m$ for its **total** coefficient at $H$.
Section 1.7.7 gives $c_{-m}=c_m=(-1)^m\overline{c_m}$, including
at zero kick. For a kick of four, the coefficient of the excess
over the unedited wave at this key is $4z_m(H)$.

[Read §1.9.10](https://protonk.github.io/a-pulso/paper/A-PULSO.pdf#nameddest=ap-three-tests-for-return-to-shear)

### What did the observer actually learn?

A kick of four was given and $a(H)=2$. The observer with window
$B$ reports zero vertical speed at every label in the window.
Work conditionally on this report. You need not construct such a replay.

1. Write the Fourier series for the amplitude sampled by the
   observer. What changes in the formula in §1.9.9? Before
   invoking the tests in §1.9.10, show how the report on $B$
   gives the speeds on the entire diagonal.
2. What must $c_0$, $z_0(H)$ and the fresh reading be? Does the
   report establish that all the particles are back at their
   original heights?
3. Keep $a(H)=2$ and instead give a kick of zero. What are the
   excess field, the speed of label $0$ and the relation of the fresh
   reading to $G(h(H))$? Explain which parts of the calculation
   remain meaningful.
