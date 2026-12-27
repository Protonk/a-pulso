import APulso.Impulse

namespace APulso
open Toromi Toromi.Lifetime Set
noncomputable section

private theorem discount_side {m M : ℝ → ℝ} {H δ : ℝ} (hH : 0 ≤ H)
    (hd : 0 ≤ δ) (hd2 : δ ≤ 2) (cm : ContinuousOn m (Icc 0 H))
    (cM : ContinuousOn M (Icc 0 H)) (_nm : ∀ x, 0 ≤ m x) (nM : ∀ x, 0 ≤ M x)
    (gap : ∀ x ∈ Icc 0 H, M x - m x ≤ δ) :
    pathWeight m H - pathWeight M H ≤ δ * ((2 + δ/2)*H + 1) := by
  let r := fun x => impulseRate δ (m x)
  have cr : ContinuousOn r (Icc 0 H) := by unfold r impulseRate; fun_prop
  have price : (∫ x in (0:ℝ)..H, M x ^ 2) - (∫ x in (0:ℝ)..H, m x ^ 2) ≤
      ∫ x in (0:ℝ)..H, r x := by
    have a : IntervalIntegrable (fun x => M x ^ 2) MeasureTheory.volume 0 H := (cM.pow (2 : ℕ)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hH
    have b : IntervalIntegrable (fun x => m x ^ 2) MeasureTheory.volume 0 H := (cm.pow (2 : ℕ)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hH
    rw [← intervalIntegral.integral_sub a b]
    apply intervalIntegral.integral_mono_on hH (a.sub b) (cr.intervalIntegrable_of_Icc hH)
    intro x hx
    have sq := pow_le_pow_left₀ (nM x) (show M x ≤ m x + δ by linarith [gap x hx]) 2
    unfold r impulseRate
    linarith only [sq, mul_nonneg hd (sq_nonneg (m x - 1)),
      mul_le_mul_of_nonneg_left hd2 hd]
  have cp := (pathWeight_regular hH cm).1
  calc
    _ ≤ pathWeight m H * (∫ x in (0:ℝ)..H, M x ^ 2) -
        pathWeight m H * (∫ x in (0:ℝ)..H, m x ^ 2) := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
        ((∫ x in (0:ℝ)..H, m x ^ 2) - (∫ x in (0:ℝ)..H, M x ^ 2))) (pathWeight_pos m H).le
      unfold pathWeight at *
      rw [← Real.exp_add, sub_eq_add_neg, neg_add_cancel_left] at h
      linarith only [h]
    _ ≤ pathWeight m H * (∫ x in (0:ℝ)..H, r x) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left price (pathWeight_pos _ _).le
    _ ≤ ∫ x in (0:ℝ)..H, pathWeight m x * r x := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hH
        ((continuousOn_const.mul cr).intervalIntegrable_of_Icc hH)
        ((cp.mul cr).intervalIntegrable_of_Icc hH)
      intro x hx
      exact mul_le_mul_of_nonneg_right (pathWeight_antitone cm hx (right_mem_Icc.mpr hH) hx.2)
        (by unfold r impulseRate; positivity)
    _ ≤ _ := impulse_integral cm hH hd

theorem impulse_discount {m M : ℝ → ℝ} {H δ : ℝ} (hH : 0 ≤ H)
    (hd : 0 ≤ δ) (hd2 : δ ≤ 2) (cm : ContinuousOn m (Icc 0 H))
    (cM : ContinuousOn M (Icc 0 H)) (nm : ∀ x, 0 ≤ m x) (nM : ∀ x, 0 ≤ M x)
    (gap : ∀ x ∈ Icc 0 H, |M x - m x| ≤ δ) :
    |pathWeight M H - pathWeight m H| ≤ δ * ((2 + δ/2)*H + 1) := by
  apply abs_sub_le_iff.mpr
  exact ⟨discount_side hH hd hd2 cM cm nM nm fun x hx => by
    rw [← neg_sub]; exact neg_le.mp (abs_le.mp (gap x hx)).1,
    discount_side hH hd hd2 cm cM nm nM fun x hx => (abs_le.mp (gap x hx)).2⟩
