import APulso.HistoryEarlier
import APulso.HistoryBand
import APulso.HistoryBudget

/-! A later order uses three keys. Each of them has its own earlier
receipt. The date of that receipt precedes the choice of which extra
orders to erase. All tests refer to the recorded motion. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set
open scoped InnerProductSpace
noncomputable section

/-- A single earlier receipt. The lower bound charges for every possible
erasure, and one contributing date works for all lists of size at most k. -/
def EarlierOrder (u g : ℝ → State) (s b₀ z : ℝ) (V : Lattice → ℝ)
    (A l ε : ℝ) (k : ℕ) (i : Lattice) : Prop :=
  ∃ τ ∈ Ico b₀ z, (∀ w ∈ Ioc τ z, Above V A (u w) i) ∧
    (1-ε)*‖(u z).val i‖^2 < (∫ w in τ..z, max (min (rowRate u g w i)
      (LineWork.work (u w) i - inputCost V A k (u w) i/l)) 0) ∧
    ∃ w ∈ Ioo τ z, 0 < rowRate u g w i ∧
      inputCost V A k (u w) i < l * LineWork.work (u w) i ∧
      (∀ t ∈ Icc s b₀, 0 < receiving u g t w i) ∧
      ∀ S : Finset Lattice, S.card ≤ k → 0 < keptWork V A (u w) S i ∧
        ∃ p, Present V A (u w) p i ∧ p ∉ S ∧ 0 < edge (u w) p i

/-- V covers the old prefix. The larger allowance B pays for an
earlier receipt by any key exceeding A times B. -/
structure Orders (u g : ℝ → State) (s b₀ T : ℝ) (V B : Lattice → ℝ)
    (A l ε : ℝ) (k : ℕ) : Prop where
  run : Run u g s T
  cutoff : b₀ ∈ Ico s T
  inventory : Inventory u g s b₀ T V
  allowance : Allowance B
  factor : 1 ≤ A
  fraction : l ∈ Ioo 0 1
  accuracy : ε ∈ Ioo 0 1
  covers : ∀ i, V i ≤ B i
  earlier : ∀ {z i}, z ∈ Ioo b₀ T → Above B A (u z) i → EarlierOrder u g s b₀ z V A l ε k i

variable {u g : ℝ → State} {V B : Lattice → ℝ} {s b₀ T r z A l ε : ℝ} {k : ℕ}
    {i p : Lattice} {S : Finset Lattice}

theorem Orders.above (h : Orders u g s b₀ T V B A l ε k) {v : State}
    (high : Above B A v i) : Above V A v i :=
  (mul_le_mul_of_nonneg_left (h.covers i) (zero_le_one.trans h.factor)).trans_lt high

theorem Orders.old (h : Orders u g s b₀ T V B A l ε k) (hz : z ∈ Ioo b₀ T)
    (high : Above B A (u z) i) (hr : r ∈ Icc s b₀) :
    ‖(u z).val i‖^2 - V i^2 ≤ gain u r z i ∧ 0 < gain u r z i ∧
      0 < ‖(u z).val i‖^2 - ‖(u r).val i‖^2 :=
  h.inventory.old h.run hz h.factor (h.above high) hr

/-- Apply the receipt test to the output, the transported key and
the transporter separately. Their earlier dates can differ. -/
theorem Orders.participants (h : Orders u g s b₀ T V B A l ε k) (hz : z ∈ Ioo b₀ T)
    (hit : Present B A (u z) p i) :
    EarlierOrder u g s b₀ z V A l ε k i ∧ EarlierOrder u g s b₀ z V A l ε k p ∧
      EarlierOrder u g s b₀ z V A l ε k (i-p) :=
  ⟨h.earlier hz hit.1,h.earlier hz hit.2.1,h.earlier hz hit.2.2⟩

theorem Orders.bandError (h : Orders u g s b₀ T V B A l ε k) :
    BandError u s T (fun i z => historyCost B A k (u z) i) :=
  ⟨fun i z => historyCost_nn h.allowance h.factor k (u z) i,
    fun _ hb i => historyCost_cont h.run hb h.allowance A k i,
    historyCost_band h.run h.allowance h.factor k⟩

/-- The old inventory may already include extra retired keys. -/
theorem orders_with_budget (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    (hv : Inventory u g s b₀ T V) (ha : 1 ≤ A) (hl : 0 < l) (lt : l < 1)
    (he : 0 < ε) (small : ε < 1) (k : ℕ) :
    ∃ B, Orders u g s b₀ T V B A l ε k ∧
      ∀ i ≠ 0, 2*k/(l^2*length i^2) * (∫ w in b₀..T, Brocot.inputSquares (u w) i) ≤ B i^2 := by
  obtain ⟨B,hB,pay⟩ := historyReserve run hb hv hl he k
  have budget : ∀ i ≠ 0, 2*k/(l^2*length i^2) * (∫ w in b₀..T, Brocot.inputSquares (u w) i) ≤ B i^2 := by
    intro i hi
    have mn := intervalIntegral.integral_nonneg hb.2.le (μ := MeasureTheory.volume)
      (f := fun w => mixCost V (u w) i^2) (fun _ _ => sq_nonneg _)
    exact le_trans (le_add_of_nonneg_left (by positivity))
      ((pay i hi).trans (mul_le_of_le_one_left (sq_nonneg _) small.le))
  refine ⟨B,⟨run,hb,hv,hB,ha,⟨hl,lt⟩,⟨he,small⟩,?_,?_⟩,budget⟩
  · intro i
    by_cases iz : i = 0
    · rw [iz,hv.zero,hB.zero]
    apply (sq_le_sq₀ (hv.nn i) (hB.nn i)).mp
    have mn := intervalIntegral.integral_nonneg hb.2.le (μ := MeasureTheory.volume)
      (f := fun w => mixCost V (u w) i^2) (fun _ _ => sq_nonneg _)
    have dn := intervalIntegral.integral_nonneg hb.2.le (μ := MeasureTheory.volume)
      (f := fun w => Brocot.inputSquares (u w) i) (fun _ _ => Brocot.inputSquares_nn ..)
    refine le_trans ?_ ((pay i iz).trans (mul_le_of_le_one_left (sq_nonneg _) small.le))
    exact ((le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 3)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  intro z i hz high
  obtain ⟨τ,hτ,above,paid,w,hw,up,guard⟩ :=
    earlier_receipt run hb hv hB ha hl he small pay hz high
  have live : w ∈ Ioo b₀ T := ⟨hτ.1.trans_lt hw.1,hw.2.trans hz.2⟩
  exact ⟨τ,hτ,above,paid,w,hw,up,guard,hv.earlier_order run live ha hl lt.le
    (above w ⟨hw.1,hw.2.le⟩) up guard⟩

theorem orders_of_inventory (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    (hv : Inventory u g s b₀ T V) (ha : 1 ≤ A) (hl : 0 < l) (lt : l < 1)
    (he : 0 < ε) (small : ε < 1) (k : ℕ) :
    ∃ B, Orders u g s b₀ T V B A l ε k := by
  obtain ⟨B,h,_⟩ := orders_with_budget run hb hv ha hl lt he small k
  exact ⟨B,h⟩

/-- Choose both allowances before choosing the late band or the dates. -/
theorem history_orders (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    (ha : 1 ≤ A) (hl : 0 < l) (lt : l < 1) (he : 0 < ε) (small : ε < 1) (k : ℕ) :
    ∃ V B, Orders u g s b₀ T V B A l ε k ∧
      BandError u s T (fun i z => historyCost B A k (u z) i) := by
  obtain ⟨V,hv⟩ := inventory run hb
  obtain ⟨B,h⟩ := orders_of_inventory run hb hv ha hl lt he small k
  exact ⟨V,B,h,h.bandError⟩

/-- Recompute the instantaneous rate with the remaining work, keeping
the recorded heat, forcing and velocity. -/
def keptRate (u g : ℝ → State) (B : Lattice → ℝ) (A z : ℝ) (S : Finset Lattice)
    (i : Lattice) :=
  rowRate u g z i - LineWork.work (u z) i + keptWork B A (u z) S i

theorem keptRate_eq (u g : ℝ → State) (B : Lattice → ℝ) (A z : ℝ) (S : Finset Lattice)
    (i : Lattice) :
    keptRate u g B A z S i = -2 * length i ^ 2 * ‖(u z).val i‖^2 + keptWork B A (u z) S i
      + 2 * inner ℝ ((u z).val i) ((g z).val i) := by
  rw [keptRate,rowRate_eq]
  ring

private theorem margin {w d w' d' R : ℝ} (low : l < 1) (pos : 0 < R)
    (read : R = max (min w d) 0) (loss : w - w' < l * R) (adj : d' = d - w + w') :
    0 < (1-l)*R ∧ (1-l)*R < w' ∧ (1-l)*R < d' := by
  have both := (lt_max_iff.mp (pos.trans_eq read)).resolve_right (lt_irrefl _)
  rw [max_eq_left both.le] at read
  have ⟨work,rate⟩ := le_min_iff.mp read.le
  exact ⟨mul_pos (sub_pos.mpr low) pos,by linarith only [loss,work],
    by linarith only [loss,rate,adj]⟩

/-- Every permitted deletion leaves more than 1−l times the receipt
in each of the two positive readings. -/
theorem Orders.receiving_margin (h : Orders u g s b₀ T V B A l ε k)
    (guard : historyCost B A k (u z) i < l * receiving u g r z i) (size : S.card ≤ k) :
    0 < (1-l)*receiving u g r z i ∧
    (1-l)*receiving u g r z i < keptWork B A (u z) S i ∧
    (1-l)*receiving u g r z i < keptRate u g B A z S i := by
  have pos := pos_of_mul_pos_right
    ((historyCost_nn h.allowance h.factor k (u z) i).trans_lt guard) h.fraction.1.le
  have test := (receiving_pos ..).mp pos
  have lost := (le_abs_self _).trans_lt
    ((keptWork_le_history h.allowance h.factor size (u z) i).trans_lt guard)
  refine margin (d := rowRate u g z i) h.fraction.2 pos ?_ lost rfl
  exact if_pos ⟨test.1,sub_pos.mpr test.2.1⟩

/-- The same margin holds on the giving side with both signs reversed. -/
theorem Orders.matched_margin (h : Orders u g s b₀ T V B A l ε k)
    (guard : historyCost B A k (u z) i < l * matched u g r z i) (size : S.card ≤ k) :
    0 < (1-l)*matched u g r z i ∧
    (1-l)*matched u g r z i < -keptWork B A (u z) S i ∧
    (1-l)*matched u g r z i < -keptRate u g B A z S i := by
  have pos := pos_of_mul_pos_right
    ((historyCost_nn h.allowance h.factor k (u z) i).trans_lt guard) h.fraction.1.le
  have test := (matched_pos ..).mp pos
  have lost := (neg_le_abs _).trans_lt
    ((keptWork_le_history h.allowance h.factor size (u z) i).trans_lt guard)
  refine margin (w := -LineWork.work (u z) i) (d := -rowRate u g z i)
    h.fraction.2 pos (if_pos ⟨test.1,sub_pos.mpr test.2.1⟩) ?_ ?_
  · linarith only [lost]
  · unfold keptRate
    ring

theorem Orders.receiving_order (h : Orders u g s b₀ T V B A l ε k)
    (guard : historyCost B A k (u z) i < l * receiving u g r z i) (size : S.card ≤ k) :
    0 < keptWork B A (u z) S i ∧ 0 < keptRate u g B A z S i ∧
      ∃ p, Present B A (u z) p i ∧ p ∉ S ∧ 0 < edge (u z) p i := by
  obtain ⟨pos,work,rate⟩ := h.receiving_margin guard size
  exact ⟨pos.trans work,pos.trans rate,keptWork_pos (pos.trans work)⟩

theorem Orders.matched_order (h : Orders u g s b₀ T V B A l ε k)
    (guard : historyCost B A k (u z) i < l * matched u g r z i) (size : S.card ≤ k) :
    keptWork B A (u z) S i < 0 ∧ keptRate u g B A z S i < 0 ∧
      ∃ p, Present B A (u z) p i ∧ p ∉ S ∧ edge (u z) p i < 0 := by
  obtain ⟨pos,work,rate⟩ := h.matched_margin guard size
  have out := neg_pos.mp (pos.trans work)
  exact ⟨out,neg_pos.mp (pos.trans rate),keptWork_neg out⟩

end
end APulso.CutFlow
