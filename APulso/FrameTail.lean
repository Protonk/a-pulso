import APulso.Primitive
import Toromi.LifetimeLatticeBound

/-! Uniform control of the first Wiener moment from bounded H⁵ primitives. -/

namespace APulso.Frame
open Toromi Toromi.SuccessorProcedure Toromi.GlobalControl Toromi.Sobolev Toromi.MildState Set Filter
open scoped Topology
noncomputable section

theorem uniform_moment {T M : ℝ} (hT : 0 ≤ T) (P : ℝ → ℝ → MildState.State)
    (bound : ∀ L t, t ∈ Icc 0 T → ‖P L t‖ ≤ M)
    (modes : ∀ k : Lattice, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L in atTop, ∀ t ∈ Icc 0 T, ‖(P L t).val k‖ < ε)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ t ∈ Icc 0 T, plusOne (Primitive.decode (P L t)).val < ε := by
  let A (L : ℝ) (k : Lattice) := (1 / length k ^ 4) *
    ⨆ t : Icc (0:ℝ) T, ‖(P L t).val k‖
  have : Nonempty (Icc (0:ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  have small (k : Lattice) : Tendsto (fun L => A L k) atTop (𝓝 0) := by
    have lim : Tendsto (fun L => ⨆ t : Icc (0:ℝ) T, ‖(P L t).val k‖) atTop (𝓝 0) := by
      apply tendsto_order.mpr
      constructor
      · intro a ha
        exact Eventually.of_forall fun _ => ha.trans_le (Real.iSup_nonneg fun _ => norm_nonneg _)
      · intro a ha
        filter_upwards [modes k (a/2) (by positivity)] with L h
        exact (ciSup_le fun t : Icc (0:ℝ) T => (h t t.property).le).trans_lt (half_lt_self ha)
    simpa only [A, mul_zero] using lim.const_mul (1 / length k ^ 4)
  have maj := Lifetime.LatticeBound.summable_inverse_fourth.mul_right M
  have dom (L : ℝ) (k : Lattice) : ‖A L k‖ ≤ (1 / length k ^ 4) * M := by
    have h : 0 ≤ ⨆ t : Icc (0:ℝ) T, ‖(P L t).val k‖ :=
      Real.iSup_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg (show 0 ≤ A L k by unfold A; positivity)]
    exact mul_le_mul_of_nonneg_left (ciSup_le fun t =>
      (lp.norm_apply_le_norm (by norm_num) (P L t).val k).trans (bound L t t.property))
      (by positivity)
  have lim := tendsto_tsum_of_dominated_convergence (f := A) (g := fun _ => 0)
    maj small (Eventually.of_forall dom)
  rw [tsum_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds he)] with L hL
  intro t ht
  have sm := Summable.of_norm_bounded maj (dom L)
  apply lt_of_le_of_lt _ hL
  unfold plusOne
  apply Summable.tsum_le_tsum _ _ sm
  · intro k
    rw [profile, pow_one]
    change length k * ‖(length k ^ 5)⁻¹ • (P L t).val k‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (show 0 ≤ length k from norm_nonneg _) 5)), ← mul_assoc,
      show length k * (length k ^ 5)⁻¹ = 1 / length k ^ 4 by
        by_cases hk : length k = 0
        · simp [hk]
        field_simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_ciSup (f := fun s : Icc (0:ℝ) T => ‖(P L s).val k‖)
      ⟨M, forall_mem_range.mpr fun s =>
        (lp.norm_apply_le_norm (by norm_num) (P L s).val k).trans (bound L s s.property)⟩
      ⟨t, ht⟩
  · exact (summable_masses (Primitive.decode (P L t)).property.1.1
      (PeriodicStability.lower_order (Primitive.decode (P L t)).property.1.1 (by decide : 3 ≤ 5) (Primitive.decode (P L t)).property.2)).2.2

end
end APulso.Frame
