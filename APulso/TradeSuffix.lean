import APulso.TallyStripHit

/-! A bound tested only where E exceeds G controls the whole
integral. E may change sign and the comparison may reverse
arbitrarily often. -/

namespace APulso.CutFlow
open MeasureTheory Set

/-- Stop at the first date whose remaining integral fits in C.
Before that date E must be at most G. -/
theorem suffix_bound {x y C : ℝ} {E G : ℝ → ℝ} (xy : x ≤ y)
    (ep : ContinuousOn E (Icc x y)) (gp : ContinuousOn G (Icc x y))
    (nn : ∀ t ∈ Icc x y, 0 ≤ G t) (cn : 0 ≤ C)
    (pay : ∀ t ∈ Icc x y, G t < E t → (∫ q in t..y, E q) ≤ C) :
    (∫ q in x..y, E q) ≤ C + ∫ q in x..y, G q := by
  let H (t : ℝ) := ∫ q in x..t, E q
  have hc : ContinuousOn H (Icc x y) := by
    have cont := intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn E (uIcc x y) volume by rw [uIcc_of_le xy]; exact ep.integrableOn_Icc)
    rw [uIcc_of_le xy] at cont
    exact cont
  have split (t) (ht : t ∈ Icc x y) : H t + (∫ q in t..y, E q) = H y :=
    intervalIntegral.integral_add_adjacent_intervals
      ((ep.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      ((ep.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
  have compact := hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc (H y - C)
  obtain ⟨t,first⟩ := compact.exists_isLeast ⟨y,right_mem_Icc.mpr xy,sub_le_self _ cn⟩
  have ht : t ∈ Icc x y := first.1.1
  have paid : H y - C ≤ H t := first.1.2
  have early (q) (hq : q ∈ Ioo x t) : E q ≤ G q := by
    have mem : q ∈ Icc x y := ⟨hq.1.le,hq.2.le.trans ht.2⟩
    apply le_of_not_gt
    intro high
    apply hq.2.not_ge
    refine first.2 ⟨mem,show H y - C ≤ H q from ?_⟩
    linarith only [split q mem,pay q mem high]
  have left : Icc x t ⊆ Icc x y := Icc_subset_Icc_right ht.2
  have bound : H t ≤ ∫ q in x..t, G q := intervalIntegral.integral_mono_on_of_le_Ioo ht.1
    ((ep.mono left).intervalIntegrable_of_Icc ht.1)
    ((gp.mono left).intervalIntegrable_of_Icc ht.1) early
  have rest : 0 ≤ ∫ q in t..y, G q := intervalIntegral.integral_nonneg ht.2
    (fun q hq => nn q (Icc_subset_Icc_left ht.1 hq))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((gp.mono left).intervalIntegrable_of_Icc ht.1)
    ((gp.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)]
  change H y ≤ _
  linarith only [paid,bound,rest]

end APulso.CutFlow
