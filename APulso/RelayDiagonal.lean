import APulso.RelayArray
import APulso.RelayRank

/-! At each frequency take the iterate at its own rank cap.
A finite set of frequencies admits a single comparison index
independent of the date. Exhaustion then gives (48) for the
diagonal array in §1.33.6. -/

namespace APulso.RelayDiagonal
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime RelayArray RelayRank
open Set Filter MeasureTheory
open scoped Classical
noncomputable section

variable {s b : ℝ} {u : ℝ → State} {f : ℝ → Coeffs}

/-- Integrate the interpolation inequality for the intermediate mass. -/
theorem fourth (arc : Arc u f s b) (sb : s ≤ b) {r : Arr} {C : ℝ}
    (cr : Controlled u s b r) (hc : 0 ≤ C)
    (sup : ∀ t ∈ Icc s b, mass length r t ≤ C)
    (total : (∫ t in s..b, mass (top length) r t) ≤ C) :
    (∫ t in s..b, mass (mid length) r t ^ 2) ≤ C ^ 2 := by
  rw [sq C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total hc)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on sb (cr.square arc sb strong_weight.half)
    ((cr.integrable arc sb strong_weight.full).const_mul C) ?_
  intro t ht
  exact (cr.interpolate strong_weight ht).trans
    (mul_le_mul_of_nonneg_right (sup t ht) (mass_nn strong_weight.full r t))

private theorem one {k : Lattice} {v w : ℝ}
    (hv : 0 ≤ v) (h : (32 : ℝ) ^ cap (length k) * v ≤ w) :
    length k * v ^ 2 ≤ weak k * w ^ 2 ∧
      top length k * v ^ 2 ≤ top weak k * w ^ 2 := by
  have base : length k * v ^ 2 ≤ weak k * w ^ 2 := by
    by_cases z : length k = 0
    · simp [weak, z]
    rw [weak, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_ne_zero z)]
    exact (show length k * v ^ 2 * length k ^ 2 = length k ^ 3 * v ^ 2 by ring).trans_le
      (shift hv h)
  refine ⟨base, ?_⟩
  unfold top
  simpa only [mul_right_comm _ (length k ^ 2)] using
    mul_le_mul_of_nonneg_right base (sq_nonneg (length k))

/-- The comparison may be with any controlled family. Each finite
set uses the maximal rank on that set, before passing to the limit. -/
theorem bound (arc : Arc u f s b) (sb : s ≤ b) {r : Arr} {V : ℕ → Arr} {C : ℝ}
    (cr : Controlled u s b r) (cv : ∀ m, Controlled u s b (V m))
    (diag : ∀ t ∈ Icc s b, ∀ k m, cap (length k) ≤ m →
      (32 : ℝ) ^ cap (length k) * r t k ≤ V m t k)
    (hc : 0 ≤ C)
    (cost : ∀ m, (∀ t ∈ Icc s b, mass weak (V m) t ≤ C) ∧
      (∫ t in s..b, mass (top weak) (V m) t) ≤ C) :
    (∀ t ∈ Icc s b, mass length r t ≤ C) ∧
      (∫ t in s..b, mass (top length) r t) ≤ C ∧
      (∫ t in s..b, mass (mid length) r t ^ 2) ≤ C ^ 2 := by
  let m (S : Finset Lattice) := S.sup fun k => cap (length k)
  have each (S : Finset Lattice) t (ht : t ∈ Icc s b) k (hk : k ∈ S) :=
    one (cr.nn t ht k) (diag t ht k (m S) (Finset.le_sup (f := fun j => cap (length j)) hk))
  have sup t (ht : t ∈ Icc s b) : mass length r t ≤ C := by
    refine le_of_tendsto (cr.sum strong_weight.base ht) (Eventually.of_forall fun S => ?_)
    exact (Finset.sum_le_sum fun k hk => (each S t ht k hk).1).trans
      (((cv (m S)).partial_le weak_weight.base ht S).trans ((cost (m S)).1 t ht))
  have total : (∫ t in s..b, mass (top length) r t) ≤ C := by
    refine le_of_tendsto (cr.limit arc sb strong_weight.full) (Eventually.of_forall fun S => ?_)
    refine le_trans ?_ (cost (m S)).2
    refine intervalIntegral.integral_mono_on sb (cr.part arc sb strong_weight.full S)
      ((cv (m S)).integrable arc sb weak_weight.full) ?_
    intro t ht
    exact (Finset.sum_le_sum fun k hk => (each S t ht k hk).2).trans
      ((cv (m S)).partial_le weak_weight.full ht S)
  exact ⟨sup, total, fourth arc sb cr hc sup total⟩

end
end APulso.RelayDiagonal
