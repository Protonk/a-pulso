import APulso.VerticalAlgebra

/-! The complementary projection retains all rows off the horizontal
plane and the first two velocity components on it. It commutes with
Sobolev weighting and preserves divergence and Fourier reality. -/

namespace APulso.Vertical
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.Lifetime Set
noncomputable section

private def trim (k : Lattice) (v : CVec) : CVec :=
  if k.2.2 = 0 then WithLp.toLp 2 ![v 0, v 1, 0] else v

private def trimLinear (k : Lattice) : CVec →ₗ[ℝ] CVec where
  toFun := trim k
  map_add' := by
    intro v w
    by_cases h : k.2.2 = 0
    · ext i; fin_cases i <;> simp [trim, h]
    · simp [trim, h]
  map_smul' := by
    intro r v
    by_cases h : k.2.2 = 0
    · ext i; fin_cases i <;> simp [trim, h]
    · simp [trim, h]

private theorem trim_bound (k : Lattice) (v : CVec) : ‖trimLinear k v‖ ≤ 1 * ‖v‖ := by
  change ‖trim k v‖ ≤ _
  rw [one_mul]
  by_cases h : k.2.2 = 0
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    simp [trim, h, Fin.sum_univ_three]
  · simp [trim, h]

/-- The component orthogonal to the vertical velocities at key k. -/
def remainder (k : Lattice) : CVec →L[ℝ] CVec :=
  (trimLinear k).mkContinuous 1 (trim_bound k)

theorem remainder_norm (k : Lattice) (v : CVec) : ‖remainder k v‖ ≤ ‖v‖ :=
  (trim_bound k v).trans_eq (one_mul _)

theorem remainder_zero {a : Coeffs} (h : Vertical a) (k : Lattice) :
    remainder k (a k) = 0 := by
  by_cases hk : k.2.2 = 0
  · change trim k (a k) = 0
    ext i
    fin_cases i <;> simp [trim, hk, h.first, h.second]
  · rw [h.plane k hk, map_zero]

def residual (a : State) : State := by
  refine ⟨fun k => remainder k (a.val k), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [a.property.1.1, map_zero]
  · intro k
    change trim (-k) (a.val (-k)) = conjVec (trim k (a.val k))
    rw [a.property.1.2.1]
    by_cases h : k.2.2 = 0
    · ext i; fin_cases i <;> simp [trim, conjVec, h]
    · simp [trim, h]
  · intro k
    change inner ℂ (freq k) (trim k (a.val k)) = 0
    have div := a.property.1.2.2 k
    by_cases h : k.2.2 = 0
    · simpa [trim, h, PiLp.inner_apply, freq, Fin.sum_univ_three] using div
    · simpa only [trim, if_neg h] using div
  · apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ a.property.2
    intro k
    unfold profile
    exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (remainder_norm k _) (pow_nonneg (norm_nonneg _) _)) _

theorem residual_cont {u : ℝ → State} {I : Set ℝ}
    (cu : ContinuousOn (fun t => hilbert3 (u t)) I) :
    ContinuousOn (fun t => hilbert3 (residual (u t))) I := by
  let R : Hilbert →L[ℝ] Hilbert := lp.mapCLM 2 remainder zero_le_one
    (fun k => (trimLinear k).mkContinuous_norm_le zero_le_one (trim_bound k))
  apply (R.continuous.comp_continuousOn cu).congr
  intro t _
  apply lp.ext
  funext k
  exact ((remainder k).map_smul (length k ^ 3) ((u t).val k)).symm

/-- Discard the complement in the difference between the two fields. -/
def adjust (u h : State) : State :=
  stateDifference u (residual (stateDifference u h))

theorem adjusted (u h : State) : Vertical ((adjust u h).val - h.val) := by
  have eq (k : Lattice) :
      ((adjust u h).val - h.val) k = (u.val k - h.val k) - trim k (u.val k - h.val k) :=
    sub_right_comm _ _ _
  constructor
  · intro k hk
    rw [eq, trim, if_neg hk, sub_self]
  · intro k
    rw [eq]
    by_cases hk : k.2.2 = 0 <;> simp [trim, hk]
  · intro k
    rw [eq]
    by_cases hk : k.2.2 = 0 <;> simp [trim, hk]

theorem adjust_diff (u h : State) :
    u.val - (adjust u h).val = (residual (stateDifference u h)).val :=
  sub_sub_cancel _ _

end
end APulso.Vertical
