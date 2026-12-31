import Water

/-! Translation of a periodic row profile. Lengths and times are in
cell widths and row crossings. Momentum is divided by the common
depth and velocity scale. This experiment assumes constant through
speed, with no pressure gradient or source after release. -/

namespace Water.Stripes

section Arithmetic
variable {R : Type} [Add R] [Sub R] [Mul R] [Div R]

/-- Transport between successive rows. Both face amounts have
already been integrated over the chosen part of the crossing. -/
def row (m outgoing incoming : R) := m - outgoing + incoming

def reading (even odd count : R) := (even - odd) / count

variable [OfNat R 2]

def crossed (total cut : R) := total - 2*cut

/-- The left and right traces at one face, in flow order. -/
def flux (d l r : R) := (l + r + d*(l - r))/2

/-- Mean and slope rates for the line a + b ξ, with ξ in [-1,1].
Here l and r are incoming and outgoing fluxes. -/
def rates [OfNat R 3] (a l r : R) := (l-r, 3*(2*a-(l+r)))

/-- Reconstruct from the two neighbouring means. -/
def slope [OfNat R 4] (l r : R) := (r-l)/4
end Arithmetic

noncomputable section

/-- At displacement r the row starting at y receives a strip from
the previous row and gives up the leading strip of its own water.
Use the periodic extension of the profile to read across a seam. -/
theorem split (f : ℝ → ℝ) (hf : Continuous f) (y r : ℝ) :
    (∫ t in y-r..y+1-r, f t) =
      row (∫ t in y..y+1, f t) (∫ t in y+1-r..y+1, f t) (∫ t in y-r..y, f t) := by
  have add (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)
  unfold row
  rw [← add (y-r) y (y+1-r), ← add y (y+1-r) (y+1)]
  ring

section Periodic
variable {ι : Type} [Fintype ι]

/-- The permutation p takes each receiving row to its predecessor.
After k whole rows the same two fractional strips meet at the
shifted address. -/
def translate (p : Equiv.Perm ι) (k : ℕ) (m cut : ι → ℝ) (j : ι) :=
  let i := (p^k) j
  row (m i) (cut i) (cut (p i))

theorem balance (p : Equiv.Perm ι) (k : ℕ) (m cut : ι → ℝ) :
    ∑ j, translate p k m cut j = ∑ i, m i := by
  calc
    _ = ∑ i, row (m i) (cut i) (cut (p i)) :=
      Equiv.sum_comp (p^k) (fun i => row (m i) (cut i) (cut (p i)))
    _ = _ := by
      simp only [row, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Equiv.sum_comp p cut, sub_add_cancel]

/-- Keep the sign convention separate from the number of rows. -/
def tally (sign f : ι → ℝ) := ∑ i, sign i * f i

theorem reading_eq (even : ι → Bool) (f : ι → ℝ) (count : ℝ) :
    reading (∑ i, if even i then f i else 0)
      (∑ i, if even i then 0 else f i) count =
    tally (fun i => if even i then 1 else -1) f / count := by
  rw [reading, tally, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by cases even i <;> simp

variable {p : Equiv.Perm ι} {sign : ι → ℝ}
  (flip : ∀ i, sign (p i) = -sign i)
include flip

private theorem shift (f : ι → ℝ) : tally sign (fun i => f (p i)) = -tally sign f := by
  have e := Equiv.sum_comp p (fun i => sign i * f i)
  simp only [flip, neg_mul, Finset.sum_neg_distrib] at e
  exact neg_eq_iff_eq_neg.mp e

private theorem shifted (k : ℕ) (f : ι → ℝ) :
    tally sign (fun i => f ((p^k) i)) = (-1)^k * tally sign f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change tally sign (fun i => f ((p^k) (p i))) = _
    rw [shift flip (fun i => f ((p^k) i)), ih]
    ring

/-- Every amount that crosses contributes once with each sign.
Every whole crossing reverses the alternating reading. -/
theorem alternating (k : ℕ) (m cut : ι → ℝ) :
    tally sign (translate p k m cut) = (-1)^k * crossed (tally sign m) (tally sign cut) := by
  unfold translate
  rw [shifted flip k (fun i => row (m i) (cut i) (cut (p i)))]
  have h := shift flip cut
  simp only [tally, row, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, crossed] at h ⊢
  rw [h]
  ring

end Periodic

theorem departing (l r : ℝ) : flux 1 l r = l := by
  unfold flux
  ring

section Transport
variable {ι : Type} [Fintype ι]

private theorem tally_flux (sign l r : ι → ℝ) (d : ℝ) :
    tally sign (fun i => flux d (l i) (r i)) = flux d (tally sign l) (tally sign r) := by
  simp only [tally, flux, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem tally_rates (sign a l r : ι → ℝ) :
    (tally sign (fun i => (rates (a i) (l i) (r i)).1),
      tally sign (fun i => (rates (a i) (l i) (r i)).2)) =
      rates (tally sign a) (tally sign l) (tally sign r) := by
  simp only [tally, rates, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Prod.ext (Finset.sum_congr rfl fun _ _ => by ring)
    (Finset.sum_congr rfl fun _ _ => by ring)

variable {p : Equiv.Perm ι} {sign : ι → ℝ}
  (flip : ∀ i, sign (p i) = -sign i)
include flip

omit [Fintype ι] in
private theorem reverse (i : ι) : sign (p.symm i) = -sign i := by
  simpa using (congrArg Neg.neg (flip (p.symm i))).symm

/-- The alternating coefficient closes even when other modes are
present. Here d scales the jump in the two face traces. -/
theorem mode (a b : ι → ℝ) (d : ℝ) :
    let f := fun i => flux d (a i + b i) (a (p.symm i) - b (p.symm i))
    (tally sign (fun i => (rates (a i) (f (p i)) (f i)).1),
      tally sign (fun i => (rates (a i) (f (p i)) (f i)).2)) =
      (-2*(d*tally sign a + tally sign b), 6*tally sign a) := by
  intro f
  rw [tally_rates sign a (fun i => f (p i)) f, shift flip f]
  have outgoing : tally sign f = d*tally sign a + tally sign b := by
    unfold f
    rw [tally_flux sign (fun i => a i + b i) (fun i => a (p.symm i) - b (p.symm i)),
      shift (reverse flip) (fun i => a i - b i)]
    simp only [tally, flux, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [outgoing]
  unfold rates
  exact Prod.ext (by ring) (by ring)

/-- Resetting every slope from its neighbours kills the alternating
slope even if the mean still carries a signal. -/
theorem reset (a : ι → ℝ) :
    tally sign (fun i => slope (a (p i)) (a (p.symm i))) = 0 := by
  have h := (shift (reverse flip) a).trans (shift flip a).symm
  simp only [tally, slope, ← mul_div_assoc, mul_sub,
    ← Finset.sum_div, Finset.sum_sub_distrib] at h ⊢
  rw [h, sub_self, zero_div]

end Transport

/-! The preparation has nine identical symmetric bumps of unit
integral in strip coordinates. Only the signs vary. Count each
half-strip as one integer unit, i.e. 1/18 in row coordinates. -/

inductive Preparation where
  | P | Q | R
open Preparation

def strips : Preparation → List ℤ
  | P => [1,1,-1,1,1,1,-1,1,1]
  | Q => [1,-1,1,1,1,1,1,-1,1]
  | R => [1,1,1,-1,1,-1,1,1,1]

/-- Sum and centred first moment, in strip units from the exit.
Each symmetric bump has its centroid at the centre of its strip. -/
def initial (s : Preparation) :=
  ((strips s).sum, (List.zipWith (· * ·) (strips s) [-4,-3,-2,-1,0,1,2,3,4]).sum)

def cut (s : Preparation) (n : ℕ) :=
  (((strips s).flatMap fun z => [z,z]).take n).sum

/-- Three signed parcel totals with cuts after a and b half-strips. -/
def parcels (a b : ℕ) (s : Preparation) :=
  (cut s a, cut s b - cut s a, cut s 18 - cut s b)

theorem same_start (s : Preparation) : initial s = (5,0) := by
  cases s <;> decide

theorem scheduled :
    parcels 4 9 P = (4,1,5) ∧ parcels 4 9 Q = (0,5,5) ∧ parcels 4 9 R = (4,1,5) := by
  decide

theorem thirds :
    parcels 6 12 P = (2,6,2) ∧ parcels 6 12 Q = (2,6,2) ∧ parcels 6 12 R = (6,-2,6) := by
  decide

private def previous : Equiv.Perm (Fin 8) := Equiv.subRight 1
private def even (i : Fin 8) := i.val % 2 == 0
private def weight (i : Fin 8) : ℝ := if even i then 1 else -1

private theorem changes (i : Fin 8) : weight (previous i) = -weight i := by
  have h : ∀ j, even (previous j) = !even j := by decide
  simp only [weight, h]
  cases even i <;> simp

private def pulse (z : ℝ) (i : Fin 8) := if i = 0 then z else 0

private theorem single (z : ℝ) : tally weight (pulse z) = z := by
  have : weight 0 = 1 := by rfl
  simp [tally, pulse, mul_ite, this]

/-- Translate only row zero's initial profile. The displacement is k
whole crossings followed by up to eighteen half-strips. Read the
alternating mean of the eight rows. -/
def score (s : Preparation) (k n : ℕ) :=
  let a := translate previous k (pulse ((strips s).sum / 9)) (pulse (cut s n / 18))
  reading (∑ i, if even i then a i else 0) (∑ i, if even i then 0 else a i) 8

def count (s : Preparation) (k n : ℕ) : ℤ :=
  (-1)^k * ((strips s).sum - cut s n)

/-- The signed count equals 72 times the reading. -/
theorem score_eq (s : Preparation) (k n : ℕ) : score s k n = count s k n / 72 := by
  dsimp only [score]
  rw [reading_eq]
  erw [alternating changes, single, single]
  unfold count crossed
  push_cast
  ring

/-- The integer control measures each stored amount in half-strips.
Subtracting twice the amount sent always leaves an even difference. -/
theorem normalized (s : Preparation) (k n : ℕ) :
    (count s k n : ℝ) =
      (-1)^k * reading (crossed (cut s 18 : ℝ) (cut s n)) 0 2 := by
  have h : cut s 18 = 2*(strips s).sum := by cases s <;> decide
  rw [h]
  unfold count reading crossed
  push_cast
  ring

/-- Release, 10/9 s, 5/3 s, 2.50 s and 7.50 s on a five-second crossing. -/
def readings (s : Preparation) :=
  [count s 0 0, count s 0 4, count s 0 6, count s 0 9, count s 1 9]

theorem table :
    readings P = [5,1,3,0,0] ∧ readings Q = [5,5,3,0,0] ∧ readings R = [5,1,-1,0,0] := by
  decide

/-- The error already follows from the observation map. For example,
P and Q give identical `initial` data and identical `parcels 6 12`. -/
theorem error {α : Type} (record : Preparation → α) (same : record P = record Q)
    (predict : α → ℝ) :
    2/72 ≤ |predict (record P) - score P 0 4| ∨
    2/72 ≤ |predict (record Q) - score Q 0 4| := by
  rw [same, score_eq, score_eq, show count P 0 4 = 1 by decide, show count Q 0 4 = 5 by decide]
  push_cast
  by_contra! h
  linarith [(abs_lt.mp h.1).2, (abs_lt.mp h.2).1]

/-- P and R give identical `parcels 4 9` yet require opposite answers.
No choice of deterministic evolution from those data can fix this. -/
theorem sign_obstruction {α : Type} (record : Preparation → α) (same : record P = record R)
    (positive : α → Prop) :
    ¬ ∀ s, positive (record s) ↔ 0 < score s 0 6 := by
  intro correct
  have h := (correct P).mpr (by rw [score_eq, show count P 0 6 = 3 by decide]; norm_num)
  rw [same] at h
  have r := (correct R).mp h
  rw [score_eq, show count R 0 6 = -1 by decide] at r
  norm_num at r

def thirdReading (z : ℝ) (s : Preparation) :=
  score s 0 4 + z*(score s 0 6 - score s 0 4)

/-- At tick 33, 97% of the third strip's width has crossed.
Use its actual fraction of bump area z. Only the lower bound z > 1/2
from symmetry and strict positivity is needed for the sign. -/
theorem third_strip (z : ℝ) (hz : 1/2 < z) :
    0 < thirdReading z P ∧ thirdReading z R < 0 := by
  simp only [thirdReading, score_eq, show count P 0 4 = 1 by decide, show count P 0 6 = 3 by decide,
    show count R 0 4 = 1 by decide, show count R 0 6 = -1 by decide]
  push_cast
  constructor <;> linarith

/-- For the smooth primitive used by the numerical reference,
read the actual 20 Hz clock with no rounding to a strip edge. -/
theorem tick33 :
    let t : ℝ := 9*(33/100) - 2
    let z := 1/(1 + Real.exp (1/t - 1/(1-t)))
    0 < thirdReading z P ∧ thirdReading z R < 0 := by
  intro t z
  apply third_strip
  unfold z
  apply one_div_lt_one_div_of_lt (by positivity)
  have h := Real.exp_lt_one_iff.mpr (show 1/t - 1/(1-t) < 0 by norm_num [t])
  linarith

end
end Water.Stripes
