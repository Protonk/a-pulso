import APulso.TradeCount
import APulso.TradeSelect
import APulso.TradeNear
import APulso.TradePrepay
import APulso.TradeOutput

/-! Choose a single list of suppliers before either closed interval.
It carries over 99 percent of the net at each date of a common open
window. Charge even earlier exchanges with the company and retired
keys against the signed import from outside all three lists. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Real
noncomputable section

/-- L is the supplier list, F the sampled company and U the retired
keys including their reflections. Each sublist has its own boundary.
The test on L itself cancels all trade among the suppliers. -/
structure FixedSupply (u : ℝ → State) (b₀ d e m : ℝ) (C : Lattice → ℝ)
    (L F U : Finset Lattice) : Prop where
  off : Disjoint L (F ∪ U)
  mirror : ∀ p, -p ∈ L ↔ p ∈ L
  many : 103890600 < (L.image fun p => ({p,-p} : Finset Lattice)).card
  budget : ∃ (k : ℕ) (n : ℝ → ℝ), 21200 ≤ k ∧
    ∀ q ∈ Ioo d e, ShareBound (u q) F 1 (1/100) k (n q)
  company : ∀ q ∈ Ioo d e, ∀ i ∈ F, Above C 1000000 (u q) i
  live : ∀ q ∈ Ioo d e, (∀ p ∈ L, Above C 1000000 (u q) p ∧ 0 < exteriorWork (u q) F 1 p) ∧
    99/100 * signedCut (u q) F 1 < ∑ p ∈ L, exteriorWork (u q) F 1 p
  gap : ∀ q ∈ Ioo d e, (∑' p, max (exteriorWork (u q) F 1 p) 0) <
    (∑ p ∈ L, exteriorWork (u q) F 1 p) + 1/100 * signedCut (u q) F 1
  paid : ∀ y ∈ Ioo d e, ∀ z ∈ Ioo d e, ∀ D ⊆ L, D.Nonempty →
    bill u b₀ z m D (F ∪ U) < ∫ q in b₀..y, boundaryIn (u q) D (F ∪ U)

variable {u g : ℝ → State} {s T b₀ d e a b x m n : ℝ} {k : ℕ}
    {L F U H : Finset Lattice} {V B C : Lattice → ℝ} {v : State}

private theorem count_active (share : ShareBound v F 1 (1/100) k n) (big : 21200 ≤ k)
    (enough : 99/100 * signedCut v F 1 < ∑ p ∈ L, exteriorWork v F 1 p) :
    103890600 < (L.image fun p => ({p,-p} : Finset Lattice)).card := by
  have pos := share.cut_pos
  have ne : L.Nonempty := by
    by_contra! h
    rw [h,Finset.sum_empty] at enough
    exact enough.not_ge (by positivity)
  apply lt_of_not_ge
  intro small
  have price := class_cap share.capacity (d := (L.image fun p => ({p,-p} : Finset Lattice)).card)
    (by omega)
  have cap := (share.named ne).trans_le (mul_le_mul_of_nonneg_right price pos.le)
  exact cap.not_ge (enough.le.trans ((Finset.sum_le_sum fun p _ => le_abs_self
    (exteriorWork v F 1 p)).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (show L ⊆ withReflections L from Finset.subset_union_left) (fun _ _ _ => abs_nonneg _))))

private theorem retire (share : ShareBound v F 1 (1/100) k n) (size : 8*H.card ≤ k) :
    (∑ p ∈ withReflections H, |exteriorWork v F 1 p|) < 1/200 * signedCut v F 1 := by
  have pos := share.cut_pos
  rcases H.eq_empty_or_nonempty with h|h
  · simp only [h,withReflections,Finset.image_empty,Finset.union_empty,Finset.sum_empty]
    positivity
  apply (share.named h).trans_le
  refine mul_le_mul_of_nonneg_right ?_ pos.le
  have kp : (0:ℝ) < k := by exact_mod_cast share.capacity
  let j := (H.image fun p => ({p,-p} : Finset Lattice)).card
  have le : 8*(j:ℝ) ≤ k := by
    exact_mod_cast (Nat.mul_le_mul_left 8 (show j ≤ H.card from Finset.card_image_le)).trans size
  have root : √(2*(j:ℝ)/k) ≤ 1/2 := by
    refine sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ kp).mpr ?_⟩
    linarith only [le]
  change (1/100:ℝ)*√(2*(j:ℝ)/k) ≤ 1/200
  linarith only [root]

theorem choose_fixed (orders : Orders u g s b₀ T V B 1000000 (1/100) (1/200) k)
    (reserve : InputReserve u b₀ T B (1/100) k) (covers : ∀ p, B p ≤ C p) (allow : Allowance C)
    (hx : x ∈ Ioo a b) (ba : b₀ ≤ a) (bt : b ≤ T) (fc : ∀ p, -p ∈ F ↔ p ∈ F)
    {N : ℝ → ℝ} (share : ∀ q ∈ Ioo a b, ShareBound (u q) F 1 (1/100) k (N q))
    (guards : ∀ q ∈ Ioo a b, ∀ i ∈ F,
      historyCost C 1000000 k (u q) i < 1/100 * LineWork.work (u q) i)
    (mp : 0 ≤ m) (big : 21200 ≤ k) (cost : 8*H.card ≤ k)
    (size : (1/100:ℝ)^2*(m+1)^2*((F ∪ withReflections H).card:ℝ) ≤ k) :
    ∃ L : Finset Lattice, ∃ d e, x ∈ Ioo d e ∧ Ioo d e ⊆ Ioo a b ∧
      FixedSupply u b₀ d e m C L F (withReflections H) := by
  obtain ⟨L,off,mirror,active,enough,gap⟩ := select_active fc (reflected_mem H) (share x hx) allow
    orders.factor (guards x hx) (retire (share x hx) cost)
  rw [show (1:ℝ)-1/200-1/100/2 = 99/100 by norm_num] at enough
  rw [show (1:ℝ)/200+1/100/2 = 1/100 by norm_num] at gap
  obtain ⟨i,j,center,inside,live⟩ := supply_near orders.run hx (orders.cutoff.1.trans ba) bt
    active enough gap
  have window : x ∈ Ioo b₀ T := ⟨ba.trans_lt hx.1,hx.2.trans_le bt⟩
  obtain ⟨r,t,mid,paid⟩ := bill_near orders reserve covers window mp size off
    (fun p hp => (active p hp).1)
  have left : Ioo (max i r) (min j t) ⊆ Ioo i j :=
    Ioo_subset_Ioo (le_max_left ..) (min_le_left ..)
  have right : Ioo (max i r) (min j t) ⊆ Ioo r t :=
    Ioo_subset_Ioo (le_max_right ..) (min_le_right ..)
  exact ⟨L,max i r,min j t,⟨max_lt center.1 mid.1,lt_min center.2 mid.2⟩,left.trans inside,
    off,mirror,count_active (share x hx) big enough,
    ⟨k,N,big,fun q hq => share q (inside (left hq))⟩,
    fun q hq => high_company allow orders.factor orders.fraction (guards q (inside (left hq))),
    fun q hq => (live q (left hq)).1,fun q hq => (live q (left hq)).2,
    fun y hy z hz => paid y (right hy) z (right hz)⟩

theorem FixedSupply.positive (h : FixedSupply u b₀ d e m C L F U) (q) (hq : q ∈ Ioo d e) :
    0 < signedCut (u q) F 1 := by
  obtain ⟨_,_,_,share⟩ := h.budget
  exact (share q hq).cut_pos

theorem FixedSupply.cover (h : FixedSupply u b₀ d e m C L F U) (run : Run u g s T)
    (sb : s ≤ b₀) (bd : b₀ ≤ d) (et : e ≤ T) (mp : 0 < m)
    {D : Finset Lattice} (sub : D ⊆ L) (ne : D.Nonempty)
    (ab : a < b) (inside : Icc a b ⊆ Ioo d e) :
    PriorCover (fun q => boundaryIn (u q) D (F ∪ U)) (fun q => m * traffic (u q) D (F ∪ U))
      b₀ a b (99/100 * (∑ p ∈ D, ‖(u b).val p‖^2) +
        m * ∫ q in b₀..a, traffic (u q) D (F ∪ U)) := by
  have ha := inside (left_mem_Icc.mpr ab.le)
  have hb := inside (right_mem_Icc.mpr ab.le)
  refine bill_cover run sb (bd.trans_lt ha.1) ab (hb.2.trans_le et) mp
    (h.off.mono_left sub) ?_ (h.paid a ha b hb D sub ne)
  intro q hq
  refine lt_of_lt_of_le ?_ (traffic_mono (u q) (G := F) Finset.subset_union_left)
  refine Finset.sum_pos (fun p hp => ?_) ne
  have pos := ((h.live q (inside hq)).1 p (sub hp)).2
  have off := (Finset.disjoint_union_right.mp h.off).1
  simpa only [exteriorWork,if_neg (Finset.disjoint_left.mp off (sub hp)),one_mul] using pos

end
end APulso.CutFlow.Trade
