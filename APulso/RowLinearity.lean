import APulso.RowSystem

/-! Fix the kick, vary the vertical background. The projected dynamics
are linear in the background even though the underlying equation is
nonlinear. A bounded system with no source has zero response. -/

namespace APulso.Nine
open Toromi Toromi.Sobolev Toromi.PeriodicStability Set MeasureTheory DrivenRows
noncomputable section

/-- A signed combination of background profiles. -/
def mix (p q : ℝ) (a b : ℝ → ℝ) (t : ℝ) := p * a t + q * b t

namespace RowSystem
variable {z w : ℤ → ℝ → ℂ} {a b : ℝ → ℝ} {ε s H : ℝ}

theorem combine (hz : RowSystem z a ε s H) (hw : RowSystem w b ε s H) (p q : ℝ) :
    RowSystem (fun i t => p • z i t + q • w i t) (mix p q a b) ε s H := by
  constructor
  · exact fun i => ((hz.cont i).const_smul p).add ((hw.cont i).const_smul q)
  · obtain ⟨X,hX⟩ := hz.bounded
    obtain ⟨Y,hY⟩ := hw.bounded
    refine ⟨‖p‖ * X + ‖q‖ * Y, fun i x hx => (norm_add_le _ _).trans ?_⟩
    rw [norm_smul,norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hX i x hx) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hY i x hx) (norm_nonneg _))
  · intro i; simp only [hz.init, hw.init, smul_zero, add_zero]
  · intro i x hx
    apply (((hz.law i x hx).const_smul p).add ((hw.law i x hx).const_smul q)).congr_deriv
    simp only [feed, input, mix, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

/-- Uniqueness also holds for a subsystem with some incoming couplings
removed. The same bound on feedback suffices. -/
theorem closed_zero {e : ℤ → ℝ → ℂ}
    (st : s ≤ H) (small : |ε| * (H-s) < 1)
    (cz : ∀ i, ContinuousOn (z i) (Icc s H)) (ce : ∀ i, ContinuousOn (e i) (Icc s H))
    (bounded : ∃ M : ℝ, ∀ i, ∀ t ∈ Icc s H, ‖z i t‖ ≤ M)
    (init : ∀ i, z i s = 0)
    (law : ∀ i, ∀ t ∈ Ico s H, HasDerivWithinAt (z i)
      ((-(length (key i))^2) • z i t + e i t) (Ici t) t)
    (bound : ∀ M : ℝ, (∀ i, ∀ t ∈ Icc s H, ‖z i t‖ ≤ M) →
      ∀ i, ∀ t ∈ Icc s H, ‖e i t‖ ≤ |ε| * M) (i : ℤ) : z i H = 0 := by
  have err := feedback_error (rate := fun j => length (key j)^2)
    (c := fun _ => (0:ℂ)) (b := fun _ => (0:ℝ)) st (abs_nonneg ε) small continuousOn_const
    (fun _ => sq_nonneg _) (by simp) cz ce bounded init
    (by simpa only [zero_smul, add_zero] using law) bound i
  simpa using err

theorem unique (hz : RowSystem z a ε s H) (hw : RowSystem w a ε s H)
    (st : s ≤ H) (small : |ε| * (H-s) < 1) (i : ℤ) : z i H = w i H := by
  have d := hz.combine hw 1 (-1)
  have eq : mix 1 (-1) a a = 0 := funext fun x => by simp [mix]
  rw [eq] at d
  have zero := closed_zero st small d.cont d.feed_cont d.bounded d.init
    (by simpa [input] using d.law) feed_bound i
  simpa [← sub_eq_add_neg, sub_eq_zero] using zero

end RowSystem
end
end APulso.Nine
