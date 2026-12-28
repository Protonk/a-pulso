import APulso.Arc

/-! A continuous reading that reaches a level has a last visit
before the endpoint at which it is known to be above the level. -/

namespace APulso.Brocot
open Set

variable {b t : ℝ}

theorem last_level {f : ℝ → ℝ} {L : ℝ} (bt : b ≤ t)
    (c : ContinuousOn f (Icc b t)) (low : f b ≤ L) (high : L ≤ f t) :
    ∃ r ∈ Icc b t, f r = L ∧ ∀ s ∈ Icc r t, L ≤ f s := by
  have closed := c.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc L
  obtain ⟨r,last⟩ := closed.exists_isGreatest ⟨b,left_mem_Icc.mpr bt,low⟩
  have hr := last.1.1
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc hr.2 (c.mono (Icc_subset_Icc_left hr.1))
    (show L ∈ Icc (f r) (f t) from ⟨last.1.2,high⟩)
  have sr := last.2 ⟨⟨hr.1.trans hs.1,hs.2⟩,eq.le⟩
  have hit : f r = L := (hs.1.antisymm sr).symm ▸ eq
  refine ⟨r,hr,hit,fun x hx => ?_⟩
  by_contra! lt
  have xr : x = r := le_antisymm (last.2 ⟨⟨hr.1.trans hx.1,hx.2⟩,lt.le⟩) hx.1
  exact lt.ne (xr ▸ hit)

end APulso.Brocot
