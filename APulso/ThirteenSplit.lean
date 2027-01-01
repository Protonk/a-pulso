import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A score with a linear upper bound near the end must fall by a
fixed fraction of the square-root scale on an interval with room
for another of the same duration. No continuity is required. -/

namespace APulso.CutFlow
open Set Real

/-- Take a point near the supremum of the dates still above a
square-root threshold. The constant part of the threshold keeps the
point away from b. Halfway to b the test must fail. -/
theorem thirteen_split {κ M : ℝ} (kp : 0 < κ) (mp : 0 < M) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {L h t b : ℝ} {f : ℝ → ℝ}, 1 ≤ L → 0 < h → t < b →
      b-t ≤ 6*h → κ/32*(L*√h) < f t →
      (∀ y ∈ Ico t b, f y ≤ M*L*√L/√h*(b-y)) →
      ∃ y z, t ≤ y ∧ y < z ∧ z < b ∧ z-y ≤ b-z ∧ γ*h ≤ √L*(z-y) ∧
        γ*(L*√(z-y)) < f y - f z := by
  let γ := min (κ/(128*M)) (κ/1024)
  have gp : 0 < γ := by unfold γ; positivity
  refine ⟨γ,gp,?_⟩
  intro L h t b f lo hp tb span start cap
  have lp := zero_lt_one.trans_le lo
  let S := {y ∈ Ico t b | κ/64*(L*√h) + κ/256*(L*√(b-y)) ≤ f y}
  have init : t ∈ S := by
    have wide : √(b-t) ≤ 4*√h := by
      apply sqrt_le_iff.mpr
      rw [mul_pow,sq_sqrt hp.le]
      exact ⟨by positivity,by linarith only [span,hp]⟩
    refine ⟨left_mem_Ico.mpr tb,?_⟩
    linarith only [start,mul_le_mul_of_nonneg_left wide (mul_pos kp lp).le]
  have bounded : BddAbove S := ⟨b,fun _ hy => hy.1.2.le⟩
  obtain ⟨y,hy,near⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨t,init⟩)
    (sub_lt_self _ (by positivity : 0 < γ*h/√L))
  let z := (b+y)/2
  have yz : y < z := by unfold z; linarith only [hy.1.2]
  have zb : z < b := by unfold z; linarith only [hy.1.2]
  have half : b-z = z-y := by unfold z; ring
  have long : γ*h ≤ √L*(z-y) := by
    have pay := (le_add_of_nonneg_right
      (by positivity : 0 ≤ κ/256*(L*√(b-y)))).trans (hy.2.trans (cap y hy.1))
    rw [div_mul_eq_mul_div (M*L*√L)] at pay
    have bill := (le_div_iff₀ (sqrt_pos.mpr hp)).mp pay
    rw [← mul_assoc,mul_assoc (κ/64*L),mul_self_sqrt hp.le] at bill
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans ?_
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 128*M)).mpr
    apply le_of_mul_le_mul_left _ lp
    unfold z
    linarith only [bill]
  refine ⟨y,z,hy.1.1,yz,zb,half.ge,long,?_⟩
  have out : f z < κ/64*(L*√h) + κ/256*(L*√(b-z)) := by
    apply lt_of_not_ge
    intro pass
    have top := le_csSup bounded (show z ∈ S from ⟨⟨hy.1.1.trans yz.le,zb⟩,pass⟩)
    linarith only [near,top,(div_le_iff₀' (sqrt_pos.mpr lp)).mpr long]
  rw [half] at out
  have gap : 5/4*√(z-y) ≤ √(b-y) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (sub_nonneg.mpr yz.le)]
    linarith only [half,yz]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (by positivity : 0 ≤ L*√(z-y))) ?_
  linarith only [hy.2,out,mul_le_mul_of_nonneg_left gap (mul_pos kp lp).le]

end APulso.CutFlow
