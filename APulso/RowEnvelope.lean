import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A forward estimate for bounded families of damped rows. The accumulated
coupling gives one comparison function for all the rows, even when the
heat rates have no common upper bound. -/

namespace APulso.RowEnvelope
open Set Real
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z F : ι → ℝ → E} {h : ι → ℝ} {σ q : ℝ → ℝ} {s T t B : ℝ}

/-- Apply the heat factor to just one row. The assumed bound for the
whole family pays for its input, regardless of which rows supply it. -/
private theorem step (cont : ∀ i, ContinuousOn (z i) (Icc s T))
    (heat : ∀ i, 0 ≤ h i)
    (law : ∀ i, ∀ x ∈ Ico s T, HasDerivWithinAt (z i)
      (-(h i) • z i x + F i x) (Ici x) x)
    (feed : ∀ i, ∀ x ∈ Ico s T, ∀ M, (∀ j, ‖z j x‖ ≤ M) → ‖F i x‖ ≤ q x * M)
    (start : σ s = 0) (clock : ContinuousOn σ (Icc s T))
    (rate : ∀ x ∈ Ico s T, HasDerivWithinAt σ (q x) (Ici x) x)
    (bound : ∀ j, ∀ x ∈ Icc s T, ‖z j x‖ ≤ exp (σ x) * B)
    (i : ι) (ht : t ∈ Icc s T) :
    ‖z i t‖ ≤ ‖z i s‖ + (exp (σ t) - 1) * B := by
  let p (x : ℝ) := exp (h i * (x - t))
  have sub : Icc s t ⊆ Icc s T := Icc_subset_Icc_right ht.2
  have c : ContinuousOn (fun x => p x • z i x) (Icc s t) :=
    (show Continuous p by unfold p; fun_prop).continuousOn.smul ((cont i).mono sub)
  have d (x) (hx : x ∈ Ico s t) :
      HasDerivWithinAt (fun y => p y • z i y) (p x • F i x) (Ici x) x := by
    have dp : HasDerivAt p (p x * h i) x := by
      simpa [p] using ((((hasDerivAt_id' x).sub_const t).const_mul (h i)).exp)
    apply (dp.hasDerivWithinAt.smul (law i x ⟨hx.1,hx.2.trans_le ht.2⟩)).congr_deriv
    rw [smul_add, ← mul_smul, mul_neg, neg_smul]
    abel
  have small (x) (hx : x ≤ t) (v : E) : ‖p x • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (heat i) (sub_nonpos.mpr hx)))
  have cmp := image_norm_le_of_norm_deriv_right_le_deriv_boundary' c d
    (B := fun x => ‖z i s‖ + (exp (σ x) - 1) * B)
    (B' := fun x => q x * (exp (σ x) * B))
    (by simpa [start] using small s ht.1 (z i s))
    (continuousOn_const.add (((continuous_exp.comp_continuousOn
      (clock.mono sub)).sub continuousOn_const).mul continuousOn_const))
    (fun x hx => by
      apply ((((rate x ⟨hx.1,hx.2.trans_le ht.2⟩).exp.sub_const 1).mul_const B).const_add
        ‖z i s‖).congr_deriv
      ring)
    (fun x hx => (small _ hx.2.le _).trans
      (feed i x ⟨hx.1,hx.2.trans_le ht.2⟩ _ (fun j => bound j x (sub ⟨hx.1,hx.2.le⟩))))
    (right_mem_Icc.mpr ht.1)
  simpa [p] using cmp

/-- Measure every row against the exponential of the same accumulated
coupling. A bound is needed only on the compact interval being tested.
With zero initial bound this proves uniqueness for a difference. -/
theorem bound (cont : ∀ i, ContinuousOn (z i) (Icc s T))
    (heat : ∀ i, 0 ≤ h i)
    (law : ∀ i, ∀ x ∈ Ico s T, HasDerivWithinAt (z i)
      (-(h i) • z i x + F i x) (Ici x) x)
    (feed : ∀ i, ∀ x ∈ Ico s T, ∀ M, (∀ j, ‖z j x‖ ≤ M) → ‖F i x‖ ≤ q x * M)
    (start : σ s = 0) (clock : ContinuousOn σ (Icc s T)) (inc : MonotoneOn σ (Icc s T))
    (rate : ∀ x ∈ Ico s T, HasDerivWithinAt σ (q x) (Ici x) x)
    (cap : ∃ C, ∀ j, ∀ x ∈ Icc s T, ‖z j x‖ ≤ C)
    (initial : ∀ j, ‖z j s‖ ≤ B) (i : ι) (ht : t ∈ Icc s T) :
    ‖z i t‖ ≤ exp (σ t) * B := by
  let S := {y | ∃ j, ∃ x ∈ Icc s T, ‖z j x‖ / exp (σ x) = y}
  have ne : S.Nonempty := ⟨_,i,t,ht,rfl⟩
  have st := ht.1.trans ht.2
  have bdd : BddAbove S := by
    obtain ⟨C,d⟩ := cap
    refine ⟨C,?_⟩
    rintro _ ⟨j,x,hx,rfl⟩
    have low : 0 ≤ σ x := start ▸ inc (left_mem_Icc.mpr st) hx hx.1
    exact (div_le_self (norm_nonneg _) (one_le_exp_iff.mpr low)).trans (d j x hx)
  have b (j) (x) (hx : x ∈ Icc s T) : ‖z j x‖ ≤ exp (σ x) * sSup S := by
    rw [mul_comm,← div_le_iff₀ (exp_pos _)]
    exact le_csSup bdd ⟨j,x,hx,rfl⟩
  have all : sSup S ≤ B := by
    by_contra! more
    let δ := (sSup S - B) / exp (σ T)
    have pos : 0 < δ := div_pos (sub_pos.mpr more) (exp_pos _)
    have better : sSup S ≤ sSup S - δ := by
      apply csSup_le ne
      rintro _ ⟨j,x,hx,rfl⟩
      rw [div_le_iff₀ (exp_pos _)]
      have gap : δ * exp (σ x) ≤ sSup S - B :=
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (inc hx (right_mem_Icc.mpr st) hx.2)) pos.le).trans_eq
            (div_mul_cancel₀ _ (exp_pos _).ne')
      linarith only [gap, initial j, step cont heat law feed start clock rate b j hx]
    linarith only [pos,better]
  exact (b _ _ ht).trans (mul_le_mul_of_nonneg_left all (exp_pos _).le)

end
end APulso.RowEnvelope
