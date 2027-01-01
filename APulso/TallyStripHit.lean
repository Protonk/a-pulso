import APulso.TallyStrip

/-! Only the open passage between two hits is charged. No condition
on the time spent at the levels or on the number of returns is needed. -/

namespace APulso.CutFlow
open Set

variable {a b lo hi : ℝ} {e : ℝ → ℝ}

/-- After the last visit, the reading stays strictly above the level. -/
theorem strip_last (ab : a ≤ b) (c : ContinuousOn e (Icc a b))
    (start : e a ≤ lo) (finish : lo < e b) :
    ∃ x, a ≤ x ∧ x < b ∧ e x = lo ∧ ∀ q ∈ Ioo x b, lo < e q := by
  have compact := c.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc lo
  obtain ⟨x,last⟩ := compact.exists_isGreatest ⟨a,left_mem_Icc.mpr ab,start⟩
  obtain ⟨⟨ax,xb⟩,low⟩ := last.1
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc xb (c.mono (Icc_subset_Icc_left ax))
    (show lo ∈ Icc (e x) (e b) from ⟨low,finish.le⟩)
  have zx := last.2 ⟨⟨ax.trans hz.1,hz.2⟩,eq.le⟩
  rw [le_antisymm zx hz.1] at eq
  refine ⟨x,ax,xb.lt_of_ne (fun h => finish.ne (eq.symm.trans (congrArg e h))),eq,?_⟩
  exact fun q hq => lt_of_not_ge (fun le =>
    hq.1.not_ge (last.2 ⟨⟨ax.trans hq.1.le,hq.2.le⟩,le⟩))

/-- Stop at the first upper visit and start at the last preceding lower visit. -/
theorem strip_climb (ab : a ≤ b) (c : ContinuousOn e (Icc a b))
    (start : e a ≤ lo) (sep : lo < hi) (finish : hi ≤ e b) :
    ∃ x y, a ≤ x ∧ x < y ∧ y ≤ b ∧ e x = lo ∧ e y = hi ∧
      ∀ q ∈ Ioo x y, lo < e q ∧ e q < hi := by
  have compact := c.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc hi
  obtain ⟨y,first⟩ := compact.exists_isLeast ⟨b,right_mem_Icc.mpr ab,finish⟩
  obtain ⟨⟨ay,yb⟩,high⟩ := first.1
  have cy := c.mono (Icc_subset_Icc_right yb)
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc ay cy
    (show hi ∈ Icc (e a) (e y) from ⟨start.trans sep.le,high⟩)
  have yz := first.2 ⟨⟨hz.1,hz.2.trans yb⟩,eq.ge⟩
  rw [le_antisymm hz.2 yz] at eq
  obtain ⟨x,ax,xy,hit,above⟩ := strip_last ay cy start (sep.trans_le eq.ge)
  refine ⟨x,y,ax,xy,yb,hit,eq,fun q hq => ⟨above q hq,?_⟩⟩
  exact lt_of_not_ge (fun le =>
    hq.2.not_ge (first.2 ⟨⟨ax.trans hq.1.le,hq.2.le.trans yb⟩,le⟩))

/-- Either descend to the lower level or stay in the open strip from
the last visit to the starting height until the closing date. -/
theorem strip_descent (ab : a ≤ b) (c : ContinuousOn e (Icc a b))
    (sep : lo < e a) (finish : e b < e a) :
    ∃ x y, a ≤ x ∧ x < y ∧ y ≤ b ∧ e x = e a ∧ (e y = lo ∨ y = b) ∧
      ∀ q ∈ Ioo x y, lo < e q ∧ e q < e a := by
  by_cases hit : ∃ z ∈ Icc a b, e z ≤ lo
  · obtain ⟨z,hz,low⟩ := hit
    obtain ⟨x,y,ax,xy,yz,top,bot,inward⟩ := strip_climb hz.1
      (c.neg.mono (Icc_subset_Icc_right hz.2)) le_rfl (neg_lt_neg sep) (neg_le_neg low)
    refine ⟨x,y,ax,xy,yz.trans hz.2,neg_injective top,Or.inl (neg_injective bot),?_⟩
    exact fun q hq => ⟨neg_lt_neg_iff.mp (inward q hq).2,neg_lt_neg_iff.mp (inward q hq).1⟩
  obtain ⟨x,ax,xb,top,below⟩ := strip_last ab c.neg le_rfl (neg_lt_neg finish)
  refine ⟨x,b,ax,xb,le_rfl,neg_injective top,Or.inr rfl,fun q hq => ⟨?_,neg_lt_neg_iff.mp (below q hq)⟩⟩
  exact lt_of_not_ge (fun le => hit ⟨q,⟨ax.trans hq.1.le,hq.2.le⟩,le⟩)

end APulso.CutFlow
