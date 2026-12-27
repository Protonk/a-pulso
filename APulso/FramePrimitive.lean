import APulso.FrameTail
import APulso.FrameShift
import APulso.Quadratic

/-! One direction works simultaneously for all wavevectors. The
speed parameter may depend on the horizon and on the force. -/

namespace APulso.Frame
open Toromi Toromi.Sobolev Toromi.MildState Toromi.GlobalControl Set Filter
noncomputable section

def drive (e : Fin 3 → ℝ) (g : ℝ → State) (L s : ℝ) : State :=
  shift ((L * s^2) • e) (g s)

def impulse (e : Fin 3 → ℝ) (g : ℝ → State) (L t : ℝ) : State :=
  ∫ s in (0:ℝ)..t, drive e g L s

theorem continuousOn_drive (e : Fin 3 → ℝ) {g : ℝ → State} {T : ℝ}
    (cg : ContinuousOn g (Icc 0 T)) (L : ℝ) :
    ContinuousOn (drive e g L) (Icc 0 T) :=
  continuousOn_shift (by fun_prop) cg

theorem impulse_small {T : ℝ} (hT : 0 ≤ T)
    (e : Fin 3 → ℝ) (hne : ∀ k : Lattice, k ≠ 0 → rate e k ≠ 0)
    {g : ℝ → State} (cg : ContinuousOn g (Icc 0 T)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ t ∈ Icc 0 T,
      plusOne (Primitive.decode (impulse e g L t)).val < ε := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cg
  refine uniform_moment (M := M * T) hT (impulse e g) ?_ ?_ ε he
  · intro L t ht
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans
    · rw [sub_zero, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 ((norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hT)))
    rw [uIoc_of_le ht.1]
    exact fun s hs => (shift_bound _ _).trans (hM s ⟨hs.1.le, hs.2.trans ht.2⟩)
  intro k δ hd
  by_cases hk : k = 0
  · subst k
    exact Eventually.of_forall fun L t _ => by
      rw [show (impulse e g L t).val 0 = 0 from (impulse e g L t).property.1, norm_zero]
      exact hd
  filter_upwards [quadratic_uniform (fun s => (g s).val k)
    ((MildEquation.evaluation k).continuous.comp_continuousOn cg) (rate e k) (hne k hk) δ hd]
    with L h
  intro t ht
  change ‖MildEquation.evaluation k (∫ s in (0:ℝ)..t, drive e g L s)‖ < _
  rw [← (MildEquation.evaluation k).intervalIntegral_comp_comm
    (((continuousOn_drive e cg L).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)]
  simp_rw [show ∀ s, MildEquation.evaluation k (drive e g L s) =
    Complex.exp (Complex.I * (L * s^2 * rate e k : ℝ)) • (g s).val k from
      fun s => shift_mode e _ (g s) k]
  exact h t ht

end
end APulso.Frame
