import APulso.Crossing
import APulso.DrivenRows

/-! The normalized vertical change solves a bounded linear system on all
integer rows. At a fixed kick its source is linear in the background profile. -/

namespace APulso.Nine
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set MeasureTheory DrivenRows
noncomputable section

variable {u : ℝ → State} {a g : ℝ → ℝ} {s H ε : ℝ}

theorem row_cont {f : ℝ → Coeffs} (hu : Arc u f s H) (m : ℤ) :
    ContinuousOn (fun t => row (u t) m) (Icc s H) := by
  let read := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 (key m)).comp PeriodicL2.unweight
  have h : ContinuousOn (fun t => (u t).val (key m)) (Icc s H) := by
    apply (read.continuous.comp_continuousOn hu.regular).congr
    exact fun y _ => (PeriodicL2.unweight_modes (u y).property.1.1 (fun _ => rfl) _).symm
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2).continuous.comp_continuousOn h

private theorem row_le (v : State) (m : ℤ) : ‖row v m‖ ≤ wiener v.val := by
  have h := (summable_masses v.property.1.1
    (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)).2.1
  exact (PiLp.norm_apply_le (v.val (key m)) 2).trans (h.le_tsum _ (fun _ _ => norm_nonneg _))

theorem feed_bound {z : ℤ → ℝ → ℂ} (M : ℝ)
    (bound : ∀ i, ∀ x ∈ Icc s H, ‖z i x‖ ≤ M) (m : ℤ) (x : ℝ) (hx : x ∈ Icc s H) :
    ‖feed z ε s m x‖ ≤ |ε| * M := by
  have speed_le : |speed ε s x| ≤ |ε| := by
    rw [speed, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hx.1]))
  have nb := (norm_add_le _ _).trans (add_le_add (bound (m-1) x hx) (bound (m+1) x hx))
  simp only [feed, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
  exact (mul_le_mul (by gcongr : |speed ε s x| / 2 ≤ |ε| / 2) nb (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

/-- The heat and transport equations, including the two driven rows. -/
structure RowSystem (z : ℤ → ℝ → ℂ) (a : ℝ → ℝ) (ε s H : ℝ) : Prop where
  cont : ∀ m, ContinuousOn (z m) (Icc s H)
  bounded : ∃ M : ℝ, ∀ m, ∀ x ∈ Icc s H, ‖z m x‖ ≤ M
  init : ∀ m, z m s = 0
  law : ∀ m, ∀ x ∈ Ico s H, HasDerivWithinAt (z m)
    ((-(length (key m))^2) • z m x + input a s x • direction m +
      feed z ε s m x) (Ici x) x

theorem change_system (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0) :
    RowSystem (change u a ε) a ε s H := by
  have cz (i : ℤ) : ContinuousOn (change u a ε i) (Icc s H) :=
    ((row_cont hu i).sub (row_cont base i)).div_const _
  have bound : ∃ B : ℝ, ∀ i, ∀ x ∈ Icc s H, ‖change u a ε i x‖ ≤ B := by
    obtain ⟨M,_,hm⟩ := hu.mass_bound
    obtain ⟨N,_,hn⟩ := base.mass_bound
    refine ⟨(M+N)/‖(ε:ℂ)‖, fun i x hx => ?_⟩
    rw [change, norm_div]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add ((row_le _ _).trans (hm x hx)) ((row_le _ _).trans (hn x hx)))) (norm_nonneg _)
  have init (i : ℤ) : change u a ε i s = 0 := by
    simp only [change, jump, row, addKick, Pi.add_apply, PiLp.add_apply, kick_flat,
      add_zero, sub_self, zero_div]
  exact ⟨cz,bound,init,change_law base hu jump ne⟩

namespace RowSystem
variable {z w : ℤ → ℝ → ℂ} {b : ℝ → ℝ}

theorem feed_cont (hz : RowSystem z a ε s H) (i : ℤ) :
    ContinuousOn (feed z ε s i) (Icc s H) := by
  unfold feed speed
  exact ContinuousOn.mul (by fun_prop) ((hz.cont _).add (hz.cont _))

end RowSystem
end
end APulso.Nine
