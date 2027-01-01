import APulso.TradeBacking
import APulso.TradeDates
import APulso.TradeSources

/-! For a supplier with positive credit, realize every interior
amount by two ordered dates. Consecutive amounts use consecutive
pieces of the same supplier's record. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory
noncomputable section

variable {u g : ℝ → State} {s T b₀ A ε l : ℝ} {k : ℕ}
    {V C D : Lattice → ℝ} {F H : Finset Lattice} (I : Trade u s T F 1)
    (top : Orders u g s b₀ T V C A l ε k)
    (start : b₀ < I.a) (size : l^2 * (F.card : ℝ) ≤ k)

/-- Return to work units for the dates on a single supplier. -/
def dates (b₀ : ℝ) (p : Lattice) (m : ℝ) : Prop :=
  OrderedMatch (fun q => outsideIn (u q) F p) (fun q => exteriorWork (u q) F 1 p)
    b₀ I.a I.b (m * I.total)

include top start size in
theorem funded_dates (nn : ∀ p, 0 ≤ D p) (p : Lattice) (pos : 0 < I.funded C A ε D p) :
    p ∉ F ∧ I.dates b₀ p (I.funded C A ε D p) := by
  have off : p ∉ F := by
    intro mem
    have h := pos.trans_le ((I.funded_le top start size nn p).trans (I.backed_le top.run nn p))
    exact (I.paid_inside mem).not_gt h
  have pp := price_gt_one top.factor top.accuracy
  have h := zero_lt_one.trans pp
  have charge := intervalIntegral.integral_nonneg (μ := volume)
    (f := fun q => idleCharge C A F (u q) p) I.span.le
    (fun q _ => idleCharge_nn top.allowance top.factor F (u q) p)
  refine ⟨off,ordered_match start I.span
    (outsideIn_cont top.run top.cutoff.1 (start.le.trans I.span.le) I.stop F p)
    (I.continuous top.run p) (fun _ _ => outsideIn_nn ..) pp charge ?_
    (I.supply_prefix top start size off)⟩
  have total : 0 < I.total := I.pos
  have eq : price A ε * I.funded C A ε D p =
      I.net p - D p - I.read (fun v => idleCharge C A F v p) := by
    unfold funded at pos ⊢
    rw [max_eq_left (lt_of_not_ge (fun h' => pos.not_ge (max_le h' le_rfl))).le,
      mul_div_cancel₀ _ h.ne']
  rw [← mul_assoc,eq,net,read,read,sub_mul,sub_mul,
    div_mul_cancel₀ _ total.ne',div_mul_cancel₀ _ total.ne']
  linarith only [mul_nonneg (nn p) total.le]

variable (guards : ∀ q ∈ Icc I.a I.b, ∀ i ∈ F,
      historyCost C A k (u q) i < l * LineWork.work (u q) i)
    (J : Trade u s T F (-1))

include top start size guards in
/-- The very same finite list that separates the two intervals has
outside receipts. Debit *all* of its positive later trade first. -/
theorem funded_division (fc : ∀ p, -p ∈ F ↔ p ∈ F) (hc : ∀ p, -p ∈ H ↔ p ∈ H)
    {r : ℝ} (small : I.restricted J H < r) :
    ∃ L : Finset Lattice, Disjoint L (F ∪ H) ∧ (∀ p, -p ∈ L ↔ p ∈ L) ∧
      (∑' p, I.error J L p) < r ∧
      1-r < I.U J (fun v => flow v L F) ∧
      1-r < price A ε * (∑ p ∈ L, I.funded C A ε J.paid p) + l/2 ∧
      ∀ p ∈ L, 0 < I.funded C A ε J.paid p → I.dates b₀ p (I.funded C A ε J.paid p) := by
  obtain ⟨L,off,mirror,err,near,big⟩ := I.pass_of_small J top.run fc hc small
  exact ⟨L,off,mirror,err,big,near.trans_le (I.funded_finite top guards L),
    fun p _ pos => (I.funded_dates top start size J.paid_nn p pos).2⟩

end
end APulso.CutFlow.Trade
