import APulso.SlopeBand

/-! A gain of order N in the finite band while the full squared slope
is comparable to N. The two rates need not be positive together. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter Topology MeasureTheory
noncomputable section

variable {a : State} {b t H : ℝ} {N : ℕ}

private theorem last_level {f : ℝ → ℝ} {L : ℝ} (bt : b ≤ t)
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

theorem band_crossing (stop : PeriodicIVP.flow.limit a = some H) :
    ∀ᶠ N : ℕ in atTop, ∃ r t, opening H N ≤ r ∧ r ≤ t ∧ t < start H N ∧
      bandSlope N (PeriodicIVP.flow.value a r) ≤ (N:ℝ)/131072 ∧
      (N:ℝ)/65536 ≤ bandSlope N (PeriodicIVP.flow.value a t) ∧
      ∀ s ∈ Icc r t, (N:ℝ)/131072 ≤ slopeSize (PeriodicIVP.flow.value a s) ∧
        slopeSize (PeriodicIVP.flow.value a s) < (N:ℝ)/16384 := by
  obtain ⟨hp,past,_⟩ := (endpoint_iff a H).mp stop
  filter_upwards [eventually_ge_atTop 4, opening_late hp,
    little_left past hp (show (0:ℝ) < 1/131072/2 by norm_num)] with n hn h0 p
  have pn : 0 < n := by omega
  have npos : 0 < (n:ℝ) := by positivity
  obtain ⟨lt,last,wide⟩ := span H hn
  have live := past (show start H n ∈ Ico 0 H from ⟨h0.trans lt.le,last⟩)
  have big := last_large stop pn live.1
  obtain ⟨b,hb,low⟩ := low_visit h0 lt.le live wide (1/131072) (by norm_num)
    (p _ ⟨le_rfl,lt.trans last⟩ _ ⟨lt.le,last⟩)
  let Y := fun s => slopeSize (PeriodicIVP.flow.value a s)
  have c : ContinuousOn Y (Icc b (start H n)) :=
    ((sobolev_path _ a (by decide : 1 ≤ 3) live.1 live.2).pow 2).mono
      (Icc_subset_Icc_left (h0.trans hb.1))
  have closed := c.upperSemicontinuousOn.isCompact_inter_preimage_Ici
    isCompact_Icc ((n:ℝ)/16384)
  obtain ⟨z,first⟩ := closed.exists_isLeast ⟨_,right_mem_Icc.mpr hb.2,big.le⟩
  obtain ⟨⟨bz,zs⟩,high⟩ := first.1
  change (n:ℝ)/16384 ≤ Y z at high
  have below (s) (hs : s ∈ Ico b z) : Y s < (n:ℝ)/16384 :=
    lt_of_not_ge fun h => hs.2.not_ge (first.2 ⟨⟨hs.1,hs.2.le.trans zs⟩,h⟩)
  have cz := c.mono (Icc_subset_Icc_right zs)
  obtain ⟨r,hr,atR,floor⟩ := last_level (L := (n:ℝ)/131072) bz cz
    (by unfold Y; linarith only [low]) (by linarith)
  obtain ⟨d,hd,atD,half⟩ := last_level (L := (n:ℝ)/32768) hr.2
    (cz.mono (Icc_subset_Icc_left hr.1)) (by linarith) (by linarith)
  have b0 := h0.trans hb.1
  have lz := past (show z ∈ Ico 0 H from ⟨b0.trans bz,zs.trans_lt last⟩)
  obtain ⟨t,ht,rise⟩ := rate_witness (b0.trans (hr.1.trans hd.1)) hd.2 lz 0
    (by unfold Y at high atD; linarith only [npos,high,atD])
  have rt := hd.1.trans ht.1
  have cap := below t ⟨hr.1.trans rt,ht.2⟩
  have gt : loss (PeriodicIVP.flow.value a t) < production (PeriodicIVP.flow.value a t) := by
    simpa only [zero_mul,sub_pos] using rise
  have band := rising_band pn gt cap.le
  refine ⟨r,t,hb.1.trans hr.1,rt,ht.2.trans_le zs,(bandSlope_le ..).trans atR.le,?_,?_⟩
  · have lb := half t ⟨ht.1,ht.2.le⟩
    unfold Y at lb
    linarith only [band,lb]
  · intro s hs
    exact ⟨floor s ⟨hs.1,hs.2.trans ht.2.le⟩,below s ⟨hr.1.trans hs.1,hs.2.trans_lt ht.2⟩⟩

end
end APulso.Brocot
