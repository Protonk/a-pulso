import APulso.HistoryOrders
import APulso.TradeBoundary

/-! Keep the same list from the inventory date to the closing date.
The stock and one copy of the heat give a lower bound on signed work,
before taking any positive parts. -/

namespace APulso.CutFlow.Inventory
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set Filter MeasureTheory Finset
noncomputable section

variable {u g : ℝ → State} {s b₀ z T : ℝ} {V : Lattice → ℝ} {L F : Finset Lattice}
    (hv : Inventory u g s b₀ T V) (run : Run u g s T)
    (hb : b₀ ∈ Ico s T) (hz : z ∈ Ico b₀ T)

include hv run hb hz

/-- The inventory already covers the force through T. Retain the
heat left over after charging the force. -/
theorem stock_row (p : Lattice) :
    ‖(u z).val p‖^2 - V p^2 + (∫ q in b₀..z, profile 1 (u q).val p ^ 2) ≤
      ∫ q in b₀..z, LineWork.work (u q) p := by
  have old := hv.covers p b₀ (right_mem_Icc.mpr hb.1)
  rcases hz.1.eq_or_lt with eq|lt
  · subst z
    rw [intervalIntegral.integral_same,intervalIntegral.integral_same,add_zero]
    have nn := intervalIntegral.integral_nonneg (μ := volume)
      (f := fun q => ‖(g q).val p‖^2 / length p^2) run.lt.le (fun _ _ => by positivity)
    exact sub_nonpos.mpr ((le_add_of_nonneg_right nn).trans old)
  by_cases zero : p = 0
  · have mean (q) : (u q).val 0 = 0 := (u q).property.1.1
    simp [zero,mean,hv.zero,profile,LineWork.work]
  have pos := sq_pos_of_pos (zero_lt_one.trans_le (frequency_gap zero))
  have past := attained_prefix run ⟨hb.1.trans_lt lt,hz.2⟩
  have bound := signed_gain_row past ⟨hb.1,lt⟩ p pos.le le_rfl
  rw [past.trace_eq (v := u) (fun _ _ => rfl) (run.arc z ⟨hb.1.trans lt.le,hz.2⟩),
    intervalIntegral.integral_const_mul] at bound
  simp only [out,sum_singleton,intervalIntegral.integral_neg,neg_neg] at bound
  have force := intervalIntegral.integral_mono_interval hb.1 lt.le hz.2.le
    (Eventually.of_forall fun _ => sq_nonneg _)
    (((OutputMass.row_cont run.force3 p).norm.pow 2).intervalIntegrable_of_Icc (μ := volume) run.lt.le)
  rw [intervalIntegral.integral_div] at old
  have cap := mul_le_mul_of_nonneg_left old pos.le
  rw [mul_add,mul_div_cancel₀ _ pos.ne'] at cap
  apply le_of_mul_le_mul_left _ pos
  linarith only [bound,force,cap]

theorem stock_heat_work (L : Finset Lattice) :
    (∑ p ∈ L, ‖(u z).val p‖^2) - (∑ p ∈ L, V p^2) +
      (∫ q in b₀..z, ∑ p ∈ L, profile 1 (u q).val p ^ 2) ≤
      ∫ q in b₀..z, ∑ p ∈ L, LineWork.work (u q) p := by
  have arc := (run.arc z ⟨hb.1.trans hz.1,hz.2⟩).restrict hb.1 le_rfl
  have heat (p) (_ : p ∈ L) :
      IntervalIntegrable (fun q => profile 1 (u q).val p ^ 2) volume b₀ z :=
    (((OutputMass.row_cont arc.regular p).norm.const_mul (length p ^ 1)).pow 2).intervalIntegrable_of_Icc
      hz.1
  have work (p) (_ : p ∈ L) :
      IntervalIntegrable (fun q => LineWork.work (u q) p) volume b₀ z :=
    (((OutputMass.row_cont arc.regular p).inner (𝕜 := ℝ)
      (PairDuhamel.nonlinear_cont arc p)).const_mul 2).intervalIntegrable_of_Icc hz.1
  rw [← sum_sub_distrib,intervalIntegral.integral_finsetSum heat,← sum_add_distrib,
    intervalIntegral.integral_finsetSum work]
  exact sum_le_sum fun p _ => hv.stock_row run hb hz p

theorem stock_work (L : Finset Lattice) :
    (∑ p ∈ L, ‖(u z).val p‖^2) - (∑ p ∈ L, V p^2) ≤
      ∫ q in b₀..z, ∑ p ∈ L, LineWork.work (u q) p := by
  refine le_trans (le_add_of_nonneg_right ?_) (hv.stock_heat_work run hb hz L)
  exact intervalIntegral.integral_nonneg hz.1 fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem stock_out (L : Finset Lattice) :
    (∑ p ∈ L, ‖(u z).val p‖^2) - (∑ p ∈ L, V p^2) ≤
      -(∫ q in b₀..z, out (u q) L) := by
  simpa only [out,intervalIntegral.integral_neg,neg_neg] using hv.stock_work run hb hz L

/-- Count all work between the list and the company from the
inventory date onward, including any early transfers from F to L. -/
theorem stock_heat_boundary (off : Disjoint L F) :
    (∑ p ∈ L, ‖(u z).val p‖^2) - (∑ p ∈ L, V p^2) +
      (∫ q in b₀..z, ∑ p ∈ L, profile 1 (u q).val p ^ 2) +
      (∫ q in b₀..z, Trade.flow (u q) L F) ≤
      ∫ q in b₀..z, Trade.boundaryIn (u q) L F := by
  rw [Trade.boundaryIn_integral run hb.1 hz.1 hz.2 off,add_comm]
  simp only [out,intervalIntegral.integral_neg,sub_neg_eq_add]
  exact add_le_add le_rfl (hv.stock_heat_work run hb hz L)

theorem stock_boundary (off : Disjoint L F) :
    (∑ p ∈ L, ‖(u z).val p‖^2) - (∑ p ∈ L, V p^2) +
      (∫ q in b₀..z, Trade.flow (u q) L F) ≤
      ∫ q in b₀..z, Trade.boundaryIn (u q) L F := by
  rw [Trade.boundaryIn_integral run hb.1 hz.1 hz.2 off,add_comm]
  exact add_le_add le_rfl (hv.stock_out run hb hz L)

end
end APulso.CutFlow.Inventory
