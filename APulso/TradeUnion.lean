import APulso.TradeGross

/-! Put the company and its suppliers inside one fixed cut. The
internal signed transfers cancel. Charge their absolute values once,
at the supplier end, and charge both groups for the retired list. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory Finset
noncomputable section

variable {u g : ℝ → State} {s T b₀ z A l ε m : ℝ} {k : ℕ}
    {D F U : Finset Lattice} {V B C : Lattice → ℝ}

private theorem traffic_split (v : State) (df : Disjoint D F) (fu : Disjoint F U) :
    traffic v D (F ∪ U) + traffic v F U = traffic v D F + traffic v (D ∪ F) U := by
  simp only [traffic,sum_union df,sum_union fu,sum_add_distrib,add_assoc]

/-- Suppliers D pay for F and U. The company F pays only for U.
The size bound does not depend on the number of suppliers. -/
theorem boundary_union_cost (orders : Orders u g s b₀ T V B A l ε k)
    (reserve : InputReserve u b₀ T B l k) (hz : z ∈ Ico b₀ T) (mp : 0 ≤ m)
    (size : l^2*(m+1)^2*((F ∪ U).card:ℝ) ≤ k)
    (off : Disjoint D (F ∪ U)) (free : Disjoint F U) (nz : ∀ p ∈ D ∪ F, p ≠ 0) :
    (∑ p ∈ D ∪ F, ‖(u z).val p‖^2) - (∑ p ∈ D ∪ F, V p^2) - (∑ p ∈ D ∪ F, B p^2) +
      (m+1) * (∫ q in b₀..z, traffic (u q) D F) +
      m * (∫ q in b₀..z, traffic (u q) (D ∪ F) U) ≤
        ∫ q in b₀..z, boundaryIn (u q) (D ∪ F) U := by
  have run := orders.run
  have hb := orders.cutoff
  obtain ⟨df,du⟩ := disjoint_union_right.mp off
  have apart := disjoint_union_left.mpr ⟨du,free⟩
  have stock := orders.inventory.stock_heat_boundary run hb hz apart
  have sub : (U.card:ℝ) ≤ (F ∪ U).card :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)
  have small : l^2*(m+1)^2*(U.card:ℝ) ≤ k :=
    (mul_le_mul_of_nonneg_left sub (by positivity : 0 ≤ l^2*(m+1)^2)).trans size
  have cp : 0 ≤ m+1 := by positivity
  have left := heat_list run hb hz reserve orders.fraction.1 cp size
    (L := D) (fun p hp => nz p (mem_union_left _ hp))
  have right := heat_list run hb hz reserve orders.fraction.1 cp small
    (L := F) (fun p hp => nz p (mem_union_right _ hp))
  have bills := add_le_add left right
  have cont (X Y) := (traffic_cont run hb.1 hz.1 hz.2 X Y).intervalIntegrable_of_Icc
    (μ := volume) hz.1
  have split : (∫ q in b₀..z, traffic (u q) D (F ∪ U)) + (∫ q in b₀..z, traffic (u q) F U) =
      (∫ q in b₀..z, traffic (u q) D F) + ∫ q in b₀..z, traffic (u q) (D ∪ F) U := by
    rw [← intervalIntegral.integral_add (cont D _) (cont F _),
      ← intervalIntegral.integral_add (cont D _) (cont _ _)]
    simp only [traffic_split _ df free]
  rw [← mul_add,split] at bills
  have cost := intervalIntegral.integral_mono_on hz.1
    ((flow_cont run hb.1 hz.1 hz.2 (D ∪ F) U).neg.intervalIntegrable_of_Icc hz.1)
    (cont (D ∪ F) U) (fun q _ => neg_flow_le (u q))
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at cost
  have arc := (run.arc z ⟨hb.1.trans hz.1,hz.2⟩).restrict hb.1 le_rfl
  have heat (X : Finset Lattice) (p) (_ : p ∈ X) :
      IntervalIntegrable (fun q => profile 1 (u q).val p^2) volume b₀ z :=
    (((OutputMass.row_cont arc.regular p).norm.const_mul (length p ^ 1)).pow 2).intervalIntegrable_of_Icc
      hz.1
  rw [intervalIntegral.integral_finsetSum (heat (D ∪ F))] at stock
  rw [intervalIntegral.integral_finsetSum (heat D),intervalIntegral.integral_finsetSum (heat F)] at bills
  simp only [sum_union df] at stock ⊢
  linarith only [stock,bills,cost]

/-- At a common high date the joint stock and the two traffic
charges fit inside one signed import from outside D, F and U. -/
theorem boundary_union_high (orders : Orders u g s b₀ T V B A l ε k)
    (reserve : InputReserve u b₀ T B l k) (covers : ∀ p, B p ≤ C p)
    (hz : z ∈ Ico b₀ T) (mp : 0 ≤ m) (size : l^2*(m+1)^2*((F ∪ U).card:ℝ) ≤ k)
    (off : Disjoint D (F ∪ U)) (free : Disjoint F U)
    (suppliers : ∀ p ∈ D, Above C A (u z) p) (company : ∀ p ∈ F, Above C A (u z) p) :
    (1-2/A^2) * ((∑ p ∈ D, ‖(u z).val p‖^2) + ∑ p ∈ F, ‖(u z).val p‖^2) +
      (m+1) * (∫ q in b₀..z, traffic (u q) D F) +
      m * (∫ q in b₀..z, traffic (u q) (D ∪ F) U) ≤
        ∫ q in b₀..z, boundaryIn (u q) (D ∪ F) U := by
  have high (p) (hp : p ∈ D ∪ F) : Above C A (u z) p :=
    (mem_union.mp hp).elim (suppliers p) (company p)
  obtain ⟨nz,stock⟩ := stock_fraction orders covers high
  rw [← sum_union (disjoint_union_right.mp off).1]
  exact (add_le_add (add_le_add stock le_rfl) le_rfl).trans
    (boundary_union_cost orders reserve hz mp size off free nz)

end
end APulso.CutFlow.Trade
