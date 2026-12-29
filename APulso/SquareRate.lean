import APulso.CyclicSheets
import APulso.RelayPositive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Read four positive splits at the same time on one forced arc.
The heat rates of the rows held in common cancel from the ratio.
The other terms of the row equations still use the full velocity. -/

namespace APulso.SquareRate
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot FourierProducts RelayPositive SupplyBound Set
open scoped InnerProductSpace
noncomputable section

/-- Rows of the square are signed inputs, columns are signed outputs. -/
def mark (p p' k k' : Lattice) : ℤ := -2 * CyclicSheets.dot (p-p') (k-k')

theorem partners (p p' k k' : Lattice) :
    (k-p) + (k'-p') = (k'-p) + (k-p') := by abel

private theorem length_sq (q : Lattice) :
    length q ^ 2 = (q.1 : ℝ)^2 + (q.2.1 : ℝ)^2 + (q.2.2 : ℝ)^2 := by
  norm_num [length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three, Matrix.cons_val_two]

/-- The partners return to the same sum. The alternating difference
of their squared lengths is a signed even integer. -/
theorem mark_eq (p p' k k' : Lattice) :
    (mark p p' k k' : ℝ) =
      length (k-p)^2 + length (k'-p')^2 - length (k'-p)^2 - length (k-p')^2 := by
  simp only [length_sq, mark, CyclicSheets.dot, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

theorem decay_difference (p p' k k' : Lattice) :
    incomingDecay k p + incomingDecay k' p' - incomingDecay k' p - incomingDecay k p' =
      (mark p p' k k' : ℝ) := by
  rw [mark_eq]
  unfold incomingDecay
  ring

/-- Replace each of the three rows in one tested order by its
nonlinear and forced part, one at a time. -/
def orderedDrive (u : State) (g : Coeffs) (k q : Lattice) : ℝ :=
  along (drive u g k) (incoming u k q) + along (u.val k) (correction u g k q)

/-- Both orders are tested against the same moving output row. -/
def adjustment (u : State) (g : Coeffs) (k p : Lattice) : ℝ :=
  length k * (orderedDrive u g k p + orderedDrive u g k (k-p))

variable {u : ℝ → State} {f : ℝ → Coeffs} {s b t : ℝ}

private theorem ordered_rate (arc : Arc u f s b) (ht : t ∈ Ico s b) (k q : Lattice) :
    HasDerivWithinAt (fun r => along ((u r).val k) (incoming (u r) k q))
      (orderedDrive (u t) (f t) k q -
        (length k^2 + incomingDecay k q) * along ((u t).val k) (incoming (u t) k q))
      (Ici t) t := by
  have d := (arc.equation t ht k).inner ℂ (incoming_rate arc ht k q)
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t d).congr_deriv
  have eq : vectorField 1 (u t).val k + f t k =
      drive (u t) (f t) k - length k^2 • (u t).val k := by
    simp only [drive, vectorField, PeriodicStability.laplacian, Pi.add_apply, one_smul]
    module
  rw [eq, Complex.reCLM_apply, inner_sub_left, inner_sub_right]
  simp only [orderedDrive, along, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
  ring

/-- The derivative of the actual contribution in (59) has all
three heat rates, including the one at the output. -/
theorem contribution_rate (arc : Arc u f s b) (ht : t ∈ Ico s b) (k p : Lattice) :
    HasDerivWithinAt (fun r => c (u r) (k,p))
      (adjustment (u t) (f t) k p - (length k^2 + incomingDecay k p) * c (u t) (k,p))
      (Ici t) t := by
  apply (((ordered_rate arc ht k p).add (ordered_rate arc ht k (k-p))).const_mul
    (length k)).congr_deriv
  rw [reversed]
  simp only [adjustment, c]
  ring

theorem contribution_reversed (v : State) (k p : Lattice) :
    c v (k,k-p) = c v (k,p) := by
  simp [c, add_comm]

/-- R_c of §1.34.8. Input rows come first in the arguments of ratio,
while RelayPositive.c takes the output first in each ordered pair. -/
def ratio (v : State) (p p' k k' : Lattice) : ℝ :=
  c v (k,p) * c v (k',p') / (c v (k',p) * c v (k,p'))

/-- The alternating sum [J/c] in (68), with the same diagonal as ratio. -/
def balance (v : State) (g : Coeffs) (p p' k k' : Lattice) : ℝ :=
  adjustment v g k p / c v (k,p) + adjustment v g k' p' / c v (k',p') -
    adjustment v g k' p / c v (k',p) - adjustment v g k p' / c v (k,p')

/-- The order of the rows fixes the sign in (68). Reversing it changes
both signs, leaving the stationarity condition unchanged. -/
theorem swap_rows (v : State) (g : Coeffs) (p p' k k' : Lattice) :
    mark p' p k k' = -mark p p' k k' ∧
    ratio v p' p k k' = (ratio v p p' k k')⁻¹ ∧
    balance v g p' p k k' = -balance v g p p' k k' := by
  refine ⟨?_,?_,?_⟩
  · simp only [mark, CyclicSheets.dot, Prod.fst_sub, Prod.snd_sub]
    ring
  · rw [ratio, ratio, inv_div]
    congr 1 <;> exact mul_comm _ _
  · unfold balance
    ring

theorem compensation_swap (v : State) (g : Coeffs) (p p' k k' : Lattice) :
    balance v g p' p k k' = (mark p' p k k' : ℝ) ↔
      balance v g p p' k k' = (mark p p' k k' : ℝ) := by
  obtain ⟨hm,_,hb⟩ := swap_rows v g p p' k k'
  rw [hm,hb,Int.cast_neg,neg_inj]

private theorem log_quotient {a b c d : ℝ → ℝ} {A B C D : ℝ}
    (ha : HasDerivWithinAt a A (Ici t) t) (hb : HasDerivWithinAt b B (Ici t) t)
    (hc : HasDerivWithinAt c C (Ici t) t) (hd : HasDerivWithinAt d D (Ici t) t)
    (pa : 0 < a t) (pb : 0 < b t) (pc : 0 < c t) (pd : 0 < d t) :
    HasDerivWithinAt (fun r => Real.log (a r * b r / (c r * d r)))
      (A / a t + B / b t - C / c t - D / d t) (Ici t) t := by
  have den := (mul_pos pc pd).ne'
  have nz := (div_pos (mul_pos pa pb) (mul_pos pc pd)).ne'
  apply (((ha.mul hb).div (hc.mul hd) den).log nz).congr_deriv
  simp only [Pi.div_apply, Pi.mul_apply]
  field_simp
  ring

variable {p p' k k' : Lattice}

/-- The signed integer is the entire heat contribution with a minus
sign. The four corrections all use the same motion and the same force. -/
theorem log_ratio_rate (arc : Arc u f s b) (ht : t ∈ Ico s b)
    (h11 : 0 < c (u t) (k,p)) (h22 : 0 < c (u t) (k',p'))
    (h12 : 0 < c (u t) (k',p)) (h21 : 0 < c (u t) (k,p')) :
    HasDerivWithinAt (fun r => Real.log (ratio (u r) p p' k k'))
      (-(mark p p' k k' : ℝ) + balance (u t) (f t) p p' k k') (Ici t) t := by
  apply (log_quotient (contribution_rate arc ht k p) (contribution_rate arc ht k' p')
    (contribution_rate arc ht k' p) (contribution_rate arc ht k p') h11 h22 h12 h21).congr_deriv
  rw [← decay_difference]
  simp only [balance, sub_div, mul_div_cancel_right₀ _ h11.ne', mul_div_cancel_right₀ _ h22.ne',
    mul_div_cancel_right₀ _ h12.ne', mul_div_cancel_right₀ _ h21.ne']
  ring

/-- Exact compensation is required only at a stationary reading. -/
theorem stationary_iff (arc : Arc u f s b) (ht : t ∈ Ico s b)
    (h11 : 0 < c (u t) (k,p)) (h22 : 0 < c (u t) (k',p'))
    (h12 : 0 < c (u t) (k',p)) (h21 : 0 < c (u t) (k,p')) :
    derivWithin (fun r => Real.log (ratio (u r) p p' k k')) (Ici t) t = 0 ↔
      balance (u t) (f t) p p' k k' = (mark p p' k k' : ℝ) := by
  rw [(log_ratio_rate arc ht h11 h22 h12 h21).derivWithin (uniqueDiffWithinAt_Ici t)]
  constructor <;> intro h <;> linarith

end
end APulso.SquareRate
