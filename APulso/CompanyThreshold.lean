import APulso.HistorySelect

/-! Thresholds for the rates on the common rows. Write β = Z/(L√h)
and ξ = N√h. The scaled thresholds are proportional to β³/ξ and ξ³β⁴.
The fourth power of the first times the second thus costs β¹⁶/ξ. -/

namespace APulso.CutFlow
open Toromi.Sobolev Toromi.SuccessorProcedure Real
noncomputable section

variable {α σ C m N L Z D : ℝ}

private def receiptFactor (C m : ℝ) := 5/(128*C^2*m^2)
private def givingFactor (σ C m : ℝ) := σ/((1+C)*64^3*C^4*m^2)

/-- Write x and y for the square roots of the interval lengths.
Use the delay bound once for receipts and twice for gifts. -/
private theorem threshold_cost (sp : 0 < σ) (cp : 0 < C) (mp : 0 < m)
    {x y : ℝ} (xp : 0 < x) (yp : 0 < y) (np : 0 < N) (lp : 0 < L)
    (zp : 0 < Z) (coarse : D ≤ 2*Z) (delay : x*N^2*Z ≤ 64*C*L/σ) :
    let β := Z/(L*y)
    let ξ := N*y
    let X := receiptFactor C m * (β^3/ξ) / x
    let Y := givingFactor σ C m * (ξ^3*β^4) / y
    X * (x^2*y^2) * (σ/10 * (y^2*(4*C*L^2*N^3))) ≤ (Z/m)^2 ∧
    Y * ((1+C)*x^2*y^2) * (σ/4*(32*(D/Z))*(4*C^2*L^2*N)) ≤ (Z/m)^2 := by
  intro β ξ X Y
  have pos : 0 < receiptFactor C m := by unfold receiptFactor; positivity
  have good : 0 < givingFactor σ C m := by unfold givingFactor; positivity
  constructor
  · calc
      _ = receiptFactor C m * (σ/10*(4*C)) * Z^2/L * (x*N^2*Z) := by
        unfold X β ξ
        field_simp
      _ ≤ receiptFactor C m * (σ/10*(4*C)) * Z^2/L * (64*C*L/σ) := by gcongr
      _ = _ := by unfold receiptFactor; field_simp; norm_num
  have ratio := (div_le_iff₀ zp).mpr coarse
  have posY : 0 < Y := by unfold Y β ξ; positivity
  let F := givingFactor σ C m * (1+C) * (σ/4*64*(4*C^2)) * Z^2/L^2
  have fp : 0 < F := by unfold F; positivity
  calc
    _ ≤ Y * ((1+C)*x^2*y^2) * (σ/4*(32*2)*(4*C^2*L^2*N)) := by gcongr
    _ = F * (x*N^2*Z)^2 := by unfold F Y β ξ; field_simp; norm_num
    _ ≤ F * (64*C*L/σ)^2 := by gcongr
    _ = _ := by unfold F givingFactor; field_simp

/-- The same c works for all choices of the band and dates. The
individual unscaled thresholds may depend on the block. -/
theorem company_threshold (ap : 0 < α) (sp : 0 < σ) (cp : 1 ≤ C) (mp : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {u g : ℝ → State} {r a t b T L K N Z D : ℝ}
      {R : Lattice → ℝ → ℝ} {l : ℝ} {F : Finset Lattice},
      GuardedBand u g r a t b T σ L C K α N Z D R l F →
      ∃ X Y : ℝ, 0 < X ∧ 0 < Y ∧
        X * ((t-a)*(b-t)) * (σ/10 * ((b-t)*(4*C*L^2*N^3))) ≤ (Z/m)^2 ∧
        Y * ((1+C)*(t-a)*(b-t)) * (σ/4*(32*(D/Z))*(4*C^2*L^2*N)) ≤ (Z/m)^2 ∧
        c ≤ √(t-a)*X ∧ c ≤ (√(t-a)*X)^4 * (√(b-t)*Y) := by
  have pos := zero_lt_one.trans_le cp
  let A := receiptFactor C m
  let B := givingFactor σ C m
  have pa : 0 < A := by unfold A receiptFactor; positivity
  have pb : 0 < B := by unfold B givingFactor; positivity
  refine ⟨min (A*α^16) (A^4*B*α^16),by positivity,?_⟩
  intro u g r a t b T L K N Z D R l F h
  have dp := sub_pos.mpr h.early
  have hp := sub_pos.mpr h.late
  have lp := zero_lt_one.trans_le h.cap.scale
  have np := zero_lt_one.trans_le h.np
  have zp := h.zp
  have xp := sqrt_pos.mpr dp
  have yp := sqrt_pos.mpr hp
  let β := Z/(L*√(b-t))
  let ξ := N*√(b-t)
  have bp : 0 < β := by unfold β; positivity
  have ip : 0 < ξ := mul_pos np yp
  have delay : √(t-a)*N^2*Z ≤ 64*C*L/σ := by
    apply le_of_mul_le_mul_right _ zp
    have time : √(t-a)*N^2*Z^2 ≤ 32*C*L*D/σ := by
      have := h.dp
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,sq_sqrt dp.le,← pow_mul,← pow_mul]
      exact h.delay
    rw [mul_assoc,← sq]
    refine time.trans ?_
    calc
      _ ≤ 32*C*L*(2*Z)/σ := by gcongr; exact h.coarse
      _ = _ := by ring
  have costs := threshold_cost sp pos mp xp yp np lp zp h.coarse delay
  rw [sq_sqrt dp.le,sq_sqrt hp.le] at costs
  refine ⟨A*(β^3/ξ)/√(t-a),B*(ξ^3*β^4)/√(b-t),by positivity,by positivity,
    costs.1,costs.2,?_⟩
  have lower : α^16 ≤ β^16/ξ := (le_div_iff₀ ip).mpr h.narrow
  have bo : β ≤ 1 := (div_le_one (mul_pos lp yp)).mpr h.zq
  rw [mul_div_cancel₀ _ xp.ne',mul_div_cancel₀ _ yp.ne']
  constructor
  · refine (min_le_left ..).trans (mul_le_mul_of_nonneg_left (lower.trans ?_) pa.le)
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one bp.le bo (by decide)) ip.le
  refine (min_le_right ..).trans ((mul_le_mul_of_nonneg_left lower
    (by positivity : 0 ≤ A^4*B)).trans_eq ?_)
  field_simp

end
end APulso.CutFlow
