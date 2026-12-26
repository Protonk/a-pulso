import APulso.StillJet
import Mathlib.Analysis.Normed.Group.Tannery

/-! Differentiation at the beginning of a coast. A summable bound on
right derivatives controls all forward difference quotients. -/

namespace APulso.Slice
open Set Filter
open scoped Topology
noncomputable section

theorem increment_bound {a b M : ℝ} {f d : ℝ → ℂ} (ab : a ≤ b)
    (c : ContinuousOn f (Icc a b))
    (der : ∀ t ∈ Ico a b, HasDerivWithinAt f (d t) (Ici t) t)
    (cap : ∀ t ∈ Ico a b, ‖d t‖ ≤ M) :
    ‖f b - f a‖ ≤ M * (b-a) := by
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (c.sub continuousOn_const) (fun t ht => (der t ht).sub_const (f a))
    (B := fun t => M * (t-a)) (B' := fun _ => M) (by simp) (by fun_prop)
    (fun t _ => by simpa using
      (((hasDerivAt_id' t).sub_const a).const_mul M).hasDerivWithinAt)
    cap (right_mem_Icc.mpr ab)

/-- Only continuity on the closed interval and derivatives from the
right are required. The bound can depend on the chosen interval. -/
theorem series_right {ι : Type*} {g d : ι → ℝ → ℂ} {a b : ℝ} {M : ι → ℝ}
    (ab : a < b) (c : ∀ i, ContinuousOn (g i) (Icc a b))
    (der : ∀ i, ∀ t ∈ Ico a b, HasDerivWithinAt (g i) (d i t) (Ici t) t)
    (s : ∀ t ∈ Icc a b, Summable (fun i => g i t))
    (sm : Summable M) (cap : ∀ i, ∀ t ∈ Ico a b, ‖d i t‖ ≤ M i) :
    HasDerivWithinAt (fun t => ∑' i, g i t) (∑' i, d i a) (Ici a) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ev : ∀ᶠ t in 𝓝[Ici a \ {a}] a, t ∈ Ioc a b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ab)]
      with t ht h using ⟨lt_of_le_of_ne ht.1 (Ne.symm ht.2),le_of_lt h⟩
  have limit := tendsto_tsum_of_dominated_convergence
    (f := fun t i => slope (g i) a t) (g := fun i => d i a) sm
    (fun i => hasDerivWithinAt_iff_tendsto_slope.mp (der i a ⟨le_rfl,ab⟩))
  refine (limit ?_).congr' ?_
  · filter_upwards [ev] with t ht i
    have sub : Ico a t ⊆ Ico a b := Ico_subset_Ico_right ht.2
    have e := increment_bound ht.1.le ((c i).mono (Icc_subset_Icc_right ht.2))
      (fun _ h => der i _ (sub h)) (fun _ h => cap i _ (sub h))
    rw [slope_def_module,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (sub_pos.mpr ht.1)]
    exact (inv_mul_le_iff₀ (sub_pos.mpr ht.1)).mpr (by rwa [mul_comm])
  filter_upwards [ev] with t ht
  simp only [slope_def_module,Complex.real_smul,tsum_mul_left,
    (s t ⟨ht.1.le,ht.2⟩).tsum_sub (s a ⟨le_rfl,ab.le⟩)]

/-- A one-dimensional Fourier sequence with all absolute moments. -/
def Rapid (f : ℤ → ℂ) : Prop :=
  ∀ d : ℕ, Summable (fun p => ‖f p‖ * (1 + |(p:ℝ)|)^d)

theorem Rapid.mass {f : ℤ → ℂ} (hf : Rapid f) : Summable (fun p => ‖f p‖) := by
  simpa using hf 0

theorem Rapid.scale {f : ℤ → ℂ} (hf : Rapid f) (r : ℂ) : Rapid (fun p => r * f p) := by
  intro d
  simpa only [norm_mul,mul_assoc] using (hf d).mul_left ‖r‖

end
end APulso.Slice
