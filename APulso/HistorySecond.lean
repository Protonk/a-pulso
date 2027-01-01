import APulso.HistoryOrders

/-! Charge one more generation on chosen outputs. The threshold E is
in units of squared amplitude. Its sum with one frequency weight is
finite, so the total cost on a high band can be compared with losses
there. All three keys of a surviving earlier order exceed A times B. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open TerminalRows Set MeasureTheory
noncomputable section

variable {u g : ℝ → State} {V B : Lattice → ℝ} {s b₀ T l A ε : ℝ} {k : ℕ}

/-- One power of the output frequency fits the square of B with its
slope weight and the unweighted input error. -/
private theorem second_weight {N : ℝ} (hn : 1 ≤ N) (hl : 0 < l)
    (b m d : ℝ) (dn : 0 ≤ d) (k : ℕ) :
    N * (3*b^2 + 6/l^2*m + 2*k/(l^2*N^2)*d) ≤
      3*(N*b)^2 + 6/l^2*(N*m) + 2*k/l^2*d := by
  have np := zero_lt_one.trans_le hn
  calc
    _ = 3*(N*b^2) + 6/l^2*(N*m) + (2*k/l^2*d)/N := by field_simp
    _ ≤ _ := by
      refine add_le_add (add_le_add ?_ le_rfl) (div_le_self (by positivity) hn)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_self_pow₀ hn (by decide)) (sq_nonneg _)) (by norm_num)

/-- A key above its own threshold has an earlier receipt using the
larger allowance B. Each participant there therefore has a further
earlier receipt using V, by `Orders.participants`. -/
theorem Orders.second_reserve (orders : Orders u g s b₀ T V B A l ε k) :
    ∃ E : Lattice → ℝ, (∀ i, 0 ≤ E i) ∧ Summable (fun i => length i * E i) ∧
      ∀ {i z}, z ∈ Ioo b₀ T → E i < ‖(u z).val i‖^2 →
        EarlierOrder u g s b₀ z B A l ε k i := by
  let M (i) := ∫ w in b₀..T, mixCost B (u w) i ^ 2
  let I (i) := ∫ w in b₀..T, Brocot.inputSquares (u w) i
  let R (i) := 3*B i^2 + 6/l^2*M i + 2*k/(l^2*length i^2)*I i
  let E (i : Lattice) := if i = 0 then 0 else A^2/ε * R i
  have hb := orders.cutoff
  have hl := orders.fraction.1
  have he := orders.accuracy.1
  have mn (i) : 0 ≤ M i := intervalIntegral.integral_nonneg hb.2.le fun _ _ => sq_nonneg _
  have dn (i) : 0 ≤ I i :=
    intervalIntegral.integral_nonneg hb.2.le fun _ _ => Brocot.inputSquares_nn ..
  have nn (i) : 0 ≤ E i := by
    have mp := mn i
    have ip := dn i
    unfold E R
    split <;> positivity
  refine ⟨E,nn,?_,?_⟩
  · have sm : Summable (fun i => length i * M i) :=
      (orders.allowance.mix_integrals orders.run hb).2
    have si : Summable I := (input_integrals orders.run hb).2
    have major := (((orders.allowance.slope.mul_left 3).add (sm.mul_left (6/l^2))).add
      (si.mul_left (2*k/l^2))).mul_left (A^2/ε)
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (nn i)) ?_ major
    intro i
    by_cases iz : i = 0
    · rw [show E i = 0 by simp [E,iz],mul_zero]
      have mp := mn i
      have ip := dn i
      have lp : 0 ≤ length i := norm_nonneg _
      positivity
    rw [show E i = _ from if_neg iz,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (second_weight (frequency_gap iz) hl (B i) (M i) (I i)
      (dn i) k) (by positivity)
  intro i z hz high
  have ne : i ≠ 0 := by
    rintro rfl
    simp [E,(u z).property.1.1] at high
  rw [show E i = _ from if_neg ne,div_mul_eq_mul_div] at high
  have cap := (orders.inventory.covers i b₀ (right_mem_Icc.mpr hb.1)).trans
    (pow_le_pow_left₀ (orders.inventory.nn i) (orders.covers i) 2)
  obtain ⟨τ,hτ,above,paid,w,hw,up,guard⟩ :=
    earlier_receipt_of_bill orders.run hb orders.allowance orders.factor hl orders.accuracy.2
      cap hz ((div_lt_iff₀' he).mp high)
  have live : w ∈ Ioo b₀ T := ⟨hτ.1.trans_lt hw.1,hw.2.trans hz.2⟩
  have current := above w ⟨hw.1,hw.2.le⟩
  exact ⟨τ,hτ,above,paid,w,hw,up,guard,earlier_order_of_gain orders.allowance
    (fun _ ht => (orders.old live current ht).2)
    orders.factor hl orders.fraction.2.le current up guard⟩

end
end APulso.CutFlow
