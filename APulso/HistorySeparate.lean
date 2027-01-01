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
    {q : ℝ} (eq : ε ≤ q)
    (early : Receipt.stock u g B A l k i y x < q * ‖(u y).val i‖^2) :
    ReceiptLevels u g x y B A l q k i := by
  obtain ⟨τ,hτ,above,low⟩ := order.opening run hb yt hv
  have live : x ∈ Ico s T := ⟨hb.1.trans bx,xy.trans yt⟩
  have pos := he.trans_le eq
  rcases le_total x τ with after|before
  · have pay := low.trans_le (mul_le_mul_of_nonneg_right eq (sq_nonneg _))
    exact Receipt.levels_of_opening run live yt hv ha hl pos ⟨after,hτ.2⟩ above pay
  exact Receipt.levels_of_opening run live yt hv ha hl pos ⟨le_rfl,xy⟩
    (fun w hw => above w ⟨before.trans_lt hw.1,hw.2⟩) early

/-- The two input slots paid for at B are already included in the
charge for all three slots at C. -/
theorem inputCost_le_historyCost (hb : Allowance B) (hc : Allowance C)
    (covers : ∀ i, B i ≤ C i) (ha : 1 ≤ A) (k : ℕ) (v : State) (i : Lattice) :
    inputCost B A k v i ≤ historyCost C A k v i := by
  have zero : ‖v.val 0‖ = 0 := by simp [v.property.1.1]
  have sm {V} (hv : Allowance V) := SupplyConvolution.converges hv.zero zero
    hv.slope (amplitude_slope v).summable i
  have mix : mixCost B v i ≤ mixCost C v i :=
    (sm hb).tsum_le_tsum (fun p => mul_le_mul_of_nonneg_right (covers p) (norm_nonneg _)) (sm hc)
  have hn : 0 ≤ length i := norm_nonneg _
  have an := zero_le_one.trans ha
  have self := selfMixCost_nn v i
  have cn := hc.nn i
  unfold historyCost inputCost
  exact (add_le_add (mul_le_mul_of_nonneg_left mix (by positivity)) le_rfl).trans
    (le_add_of_nonneg_right (by positivity))

/-- At any restart, charge only the outstanding shortfall. The force
and scaled omissions on this very stretch already cover it. -/
theorem Receipt.stock_le (orders : Orders u g s b₀ T V B A l ε k)
    (top : Orders u g s b₀ T V C A l ε k) (covers : ∀ i, B i ≤ C i)
    (sx : s ≤ x) (xy : x ≤ y) (yt : y < T) (i : Lattice) :
    Receipt.stock u g B A l k i y x ≤ ‖(u x).val i‖^2 + rowError u g x y i +
      (∫ q in x..y, historyCost C A k (u q) i)/l := by
  have xt := xy.trans_lt yt
  have sub : uIcc x y ⊆ uIcc x T := by
    rw [uIcc_of_le xy,uIcc_of_le xt.le]
    exact Icc_subset_Icc_right yt.le
  have force := (rowError_integrable orders.run ⟨sx,xt⟩ i).mono_set sub
  have scaled := (top.bandError.integrable sx xy yt i).div_const l
  have ci : IntervalIntegrable (Receipt.charge u g B A l k i) volume x y :=
    ((rowRate_cont orders.run sx xy yt i).intervalIntegrable_of_Icc xy).sub
      (earlierSigned_integrable orders.run orders.allowance sx xy yt A l k i)
  have bound := intervalIntegral.integral_mono_on xy ci (force.add scaled) (by
    intro q _
    change rowRate u g q i - min _ _ ≤ _ + historyCost C A k (u q) i/l
    rw [sub_le_comm]
    refine le_min (sub_le_self _ (add_nonneg (abs_nonneg _) (div_nonneg
      (top.bandError.nn i q) orders.fraction.1.le))) ?_
    rw [rowRate_eq]
    have cost := div_le_div_of_nonneg_right (inputCost_le_historyCost orders.allowance
      top.allowance covers orders.factor k (u q) i) orders.fraction.1.le
    linarith only [cost,le_abs_self (2 * inner ℝ ((u q).val i) ((g q).val i)),
      mul_nonneg (sq_nonneg (length i)) (sq_nonneg ‖(u q).val i‖)])
  rw [intervalIntegral.integral_add force scaled,intervalIntegral.integral_div] at bound
  rw [add_assoc]
  exact add_le_add le_rfl bound

/-- Each member can pay a full earlier receipt leading up to x, then
a second one entirely between x and y. The second starts at a higher
fraction. It retains every comparison above that fraction. -/
theorem CompanyReading.separate_levels (read : CompanyReading u g r a t b L δ M E
    (fun i w => historyCost C A k (u w) i) l z S)
    (orders : Orders u g s b₀ T V B A l ε k) (top : Orders u g s b₀ T V C A l ε k)
    (covers : ∀ i, B i ≤ C i)
    (prior : ∀ {i w}, w ∈ Ioo a b → Above C A (u w) i → EarlierOrder u g s b₀ w B A l ε k i)
    (start : b₀ ≤ a) (stop : b ≤ T) :
    max ε (101/200) < 1 ∧
    ∃ d e d' e', z.1 ∈ Ioo d e ∧ z.2 ∈ Ioo d' e' ∧
      Ioo d e ⊆ Ioo a t ∧ Ioo d' e' ⊆ Ioo t b ∧
      ∀ i ∈ S, ∀ x ∈ Ioo d e, ∀ y ∈ Ioo d' e',
        ReceiptLevels u g b₀ x B A l ε k i ∧
        ReceiptLevels u g x y B A l (max ε (101/200)) k i := by
  obtain ⟨d,e,d',e',left,right,lo,hi,shared⟩ := read.shared
  refine ⟨max_lt orders.accuracy.2 (by norm_num),d,e,d',e',left,right,lo,hi,?_⟩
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
  have bx := start.trans ax.1.le
  have stock := Receipt.stock_le orders top covers (orders.cutoff.1.trans bx) xy.le yt i
  have enough : Receipt.stock u g B A l k i y x < 101/200 * ‖(u y).val i‖^2 := by
    linarith only [stock,margin]
  exact ⟨first.levels orders.run orders.cutoff (xy.trans yt) orders.allowance
    orders.factor orders.fraction orders.accuracy.1,
    second.levels_after orders.run orders.cutoff bx xy yt
      orders.allowance orders.factor orders.fraction orders.accuracy.1 (le_max_left ..)
      (enough.trans_le (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))⟩

end
end APulso.CutFlow
