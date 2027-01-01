import APulso.HistoryRelative
import APulso.CompanyRead

/-! A repeated output has two deadlines. Give the second request only
the portion it can obtain strictly after the first. Neither input
freshness nor independence of the two histories is assumed. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory
noncomputable section

variable {u g : ℝ → State} {s r b₀ a t b T x y A l ε L δ M : ℝ}
    {V B C E : Lattice → ℝ} {i : Lattice} {k : ℕ} {S : Finset Lattice} {z : ℝ × ℝ}

/-- Restart a receipt at x using its actual energy plus the unpaid
part of the same charge. If the original opening was later, keep it. -/
theorem EarlierOrder.levels_after (order : EarlierOrder u g s b₀ y B A l ε k i)
    (run : Run u g s T) (hb : b₀ ∈ Ico s T) (bx : b₀ ≤ x) (xy : x < y) (yt : y < T)
    (hv : Allowance B) (ha : 1 ≤ A) (hl : l ∈ Ioo (0:ℝ) 1) (he : 0 < ε)
    {q : ℝ} (qp : 0 ≤ q)
    (early : ‖(u x).val i‖^2 ≤ q * ‖(u y).val i‖^2) :
    ReceiptLevels u g x y B A l (q+ε) k i := by
  obtain ⟨τ,hτ,above,low⟩ := order.opening run hb yt hv
  have live : x ∈ Ico s T := ⟨hb.1.trans bx,xy.trans yt⟩
  have pos := add_pos_of_nonneg_of_pos qp he
  rcases le_total x τ with after|before
  · have pay := low.trans_le
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left qp) (sq_nonneg _))
    exact Receipt.levels_of_opening run live yt hv ha hl pos ⟨after,hτ.2⟩ above pay
  have st := hb.1.trans hτ.1
  have ci : IntervalIntegrable (Receipt.charge u g B A l k i) volume τ y :=
    ((rowRate_cont run st hτ.2.le yt i).intervalIntegrable_of_Icc hτ.2.le).sub
      (earlierSigned_integrable run hv st hτ.2.le yt A l k i)
  have rest := intervalIntegral.integral_mono_interval before xy.le le_rfl
    (Filter.Eventually.of_forall fun w => Receipt.charge_nn u g B A l k i w) ci
  refine Receipt.levels_of_opening run live yt hv ha hl pos ⟨le_rfl,xy⟩
    (fun w hw => above w ⟨before.trans_lt hw.1,hw.2⟩) ?_
  unfold Receipt.stock at low ⊢
  linarith only [rest,low,early,sq_nonneg ‖(u τ).val i‖]

/-- Each member can pay a full earlier receipt leading up to x, then
a second one entirely between x and y. The second starts at a higher
fraction. It retains every comparison above that fraction. -/
theorem CompanyReading.separate_levels (read : CompanyReading u g r a t b L δ M E
    (fun i w => historyCost C A k (u w) i) l z S)
    (orders : Orders u g s b₀ T V B A l ε k) (top : Orders u g s b₀ T V C A l ε k)
    (prior : ∀ {i w}, w ∈ Ioo a b → Above C A (u w) i → EarlierOrder u g s b₀ w B A l ε k i)
    (start : b₀ ≤ a) (stop : b ≤ T) (small : ε < 99/200) :
    101/200 + ε < 1 ∧
    ∃ d e d' e', z.1 ∈ Ioo d e ∧ z.2 ∈ Ioo d' e' ∧
      Ioo d e ⊆ Ioo a t ∧ Ioo d' e' ⊆ Ioo t b ∧
      ∀ i ∈ S, ∀ x ∈ Ioo d e, ∀ y ∈ Ioo d' e',
        ReceiptLevels u g b₀ x B A l ε k i ∧
        ReceiptLevels u g x y B A l (101/200+ε) k i := by
  obtain ⟨d,e,d',e',left,right,lo,hi,shared⟩ := read.shared
  refine ⟨by linarith only [small],d,e,d',e',left,right,lo,hi,?_⟩
  intro i mem x hx y hy
  have ax := lo hx
  have yb := hi hy
  have xy := ax.2.trans yb.1
  have yt := yb.2.trans_le stop
  obtain ⟨rx,ry,_,_,_,margin⟩ := shared i mem x hx y hy
  have room : (∅ : Finset Lattice).card ≤ k := by simp
  obtain ⟨_,_,p,hp,_,_⟩ := top.receiving_order rx room
  obtain ⟨_,_,q,hq,_,_⟩ := top.matched_order ry room
  have first := prior ⟨ax.1,xy.trans yb.2⟩ hp.1
  have second := prior ⟨ax.1.trans xy,yb.2⟩ hq.1
  have nn := intervalIntegral.integral_nonneg xy.le (μ := volume)
    (fun w _ => top.bandError.nn i w)
  have energy : ‖(u x).val i‖^2 ≤ 101/200 * ‖(u y).val i‖^2 := by
    linarith only [margin,div_nonneg nn orders.fraction.1.le,rowError_nn u g xy.le i]
  exact ⟨first.levels orders.run orders.cutoff (xy.trans yt) orders.allowance
    orders.factor orders.fraction orders.accuracy.1,
    second.levels_after orders.run orders.cutoff (start.trans ax.1.le) xy yt
      orders.allowance orders.factor orders.fraction orders.accuracy.1 (by norm_num) energy⟩

end
end APulso.CutFlow
