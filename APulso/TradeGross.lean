import APulso.TradeHeat
import APulso.TradeStock

/-! Compare the stock and all the work exchanged with a finite
list to the signed work imported from outside both lists. The
supplier group can be arbitrarily large. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory Finset
noncomputable section

variable {u g : ℝ → State} {s T b₀ z A l ε m : ℝ} {k : ℕ}
    {L F : Finset Lattice} {V B C : Lattice → ℝ}

theorem heat_list (run : Run u g s T) (hb : b₀ ∈ Ico s T) (hz : z ∈ Ico b₀ T)
    (reserve : InputReserve u b₀ T B l k) (lp : 0 < l) (mp : 0 ≤ m)
    (size : l^2*m^2*(F.card:ℝ) ≤ k) (nz : ∀ p ∈ L, p ≠ 0) :
    m * (∫ q in b₀..z, traffic (u q) L F) ≤
      (∫ q in b₀..z, ∑ p ∈ L, profile 1 (u q).val p^2) + ∑ p ∈ L, B p^2 := by
  have arc := (run.arc z ⟨hb.1.trans hz.1,hz.2⟩).restrict hb.1 le_rfl
  have heat (p) (_ : p ∈ L) :
      IntervalIntegrable (fun q => profile 1 (u q).val p ^ 2) volume b₀ z :=
    (((OutputMass.row_cont arc.regular p).norm.const_mul (length p ^ 1)).pow 2).intervalIntegrable_of_Icc
      hz.1
  have work (p) (_ : p ∈ L) :
      IntervalIntegrable (fun q => ∑ i ∈ F, |edge (u q) p i|) volume b₀ z := by
    simpa only [traffic,sum_singleton] using
      (traffic_cont run hb.1 hz.1 hz.2 {p} F).intervalIntegrable_of_Icc (μ := volume) hz.1
  unfold traffic
  rw [intervalIntegral.integral_finsetSum work,mul_sum,intervalIntegral.integral_finsetSum heat,
    ← sum_add_distrib]
  exact sum_le_sum fun p hp => heat_row run hb hz reserve lp mp size (nz p hp)

/-- The opening inventory and input charges remain explicit. No common
threshold test is needed for this form. -/
theorem boundary_cost (orders : Orders u g s b₀ T V B A l ε k)
    (reserve : InputReserve u b₀ T B l k) (hz : z ∈ Ico b₀ T) (mp : 0 ≤ m)
    (size : l^2*(m+1)^2*(F.card:ℝ) ≤ k) (nz : ∀ p ∈ L, p ≠ 0) (off : Disjoint L F) :
    (∑ p ∈ L, ‖(u z).val p‖^2) - (∑ p ∈ L, V p^2) - (∑ p ∈ L, B p^2) +
      m * (∫ q in b₀..z, traffic (u q) L F) ≤ ∫ q in b₀..z, boundaryIn (u q) L F := by
  have run := orders.run
  have hb := orders.cutoff
  have stock := orders.inventory.stock_heat_boundary run hb hz off
  have heat := heat_list run hb hz reserve orders.fraction.1 (by positivity : 0 ≤ m+1) size nz
  have cost := intervalIntegral.integral_mono_on hz.1
    ((flow_cont run hb.1 hz.1 hz.2 L F).neg.intervalIntegrable_of_Icc (μ := volume) hz.1)
    ((traffic_cont run hb.1 hz.1 hz.2 L F).intervalIntegrable_of_Icc hz.1)
    (fun q _ => neg_flow_le (u q))
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at cost
  linarith only [stock,heat,cost]

theorem stock_fraction (orders : Orders u g s b₀ T V B A l ε k)
    (covers : ∀ p, B p ≤ C p) (high : ∀ p ∈ L, Above C A (u z) p) :
    (∀ p ∈ L, p ≠ 0) ∧
    (1-2/A^2) * (∑ p ∈ L, ‖(u z).val p‖^2) ≤
      (∑ p ∈ L, ‖(u z).val p‖^2) - (∑ p ∈ L, V p^2) - (∑ p ∈ L, B p^2) := by
  have ap := zero_lt_one.trans_le orders.factor
  have rich (p) (hp : p ∈ L) : A * B p < ‖(u z).val p‖ :=
    (mul_le_mul_of_nonneg_left (covers p) ap.le).trans_lt (high p hp)
  have nz (p) (hp : p ∈ L) : p ≠ 0 := by
    rintro rfl
    simpa only [orders.allowance.zero,mul_zero,(u z).property.1.1,norm_zero,lt_self_iff_false]
      using rich 0 hp
  refine ⟨nz,?_⟩
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  have big := pow_le_pow_left₀ (mul_nonneg ap.le (orders.allowance.nn p)) (rich p hp).le 2
  rw [mul_pow] at big
  have cost := (le_div_iff₀' (sq_pos_of_pos ap)).mpr big
  have old := pow_le_pow_left₀ (orders.inventory.nn p) (orders.covers p) 2
  rw [sub_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
  linarith only [cost,old]

/-- At a common high date the opening charges fit in a small fraction
of the closing stock. Internal transfers of L cancel at every date. -/
theorem boundary_high (orders : Orders u g s b₀ T V B A l ε k)
    (reserve : InputReserve u b₀ T B l k) (covers : ∀ p, B p ≤ C p)
    (hz : z ∈ Ico b₀ T) (mp : 0 ≤ m) (size : l^2*(m+1)^2*(F.card:ℝ) ≤ k)
    (off : Disjoint L F) (high : ∀ p ∈ L, Above C A (u z) p) :
    (1-2/A^2) * (∑ p ∈ L, ‖(u z).val p‖^2) +
      m * (∫ q in b₀..z, traffic (u q) L F) ≤ ∫ q in b₀..z, boundaryIn (u q) L F := by
  obtain ⟨nz,stock⟩ := stock_fraction orders covers high
  exact (add_le_add stock le_rfl).trans (boundary_cost orders reserve hz mp size nz off)

end
end APulso.CutFlow.Trade
