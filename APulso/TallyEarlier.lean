import APulso.TallyRows

/-! Choose one earlier date for a band of losses. The loss
moment is measured on the original list, before removing rows
whose energy is still too high at that date. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory
noncomputable section

variable {u g : ℝ → State} {s T r a₀ t b σ L C N : ℝ}

/-- Look in the first half of the available interval of length d².
Even its minimum is taken strictly before t. -/
private theorem earlier_slope (run : Run u g s T) (hr : r ∈ Ico s T) (ra₀ : r ≤ a₀)
    (tb : t < b) (bt : b < T) (cap : ClockEnergy u r b L C)
    {d : ℝ} (dp : 0 < d) (long : d^2 ≤ t-a₀) :
    ∃ a ∈ Ico a₀ t, t-a ≤ d^2 ∧ d * Brocot.slopeSize (u a) ≤ 2*C*L := by
  let x := t-d^2
  let y := t-d^2/2
  have start : a₀ ≤ x := by unfold x; linarith only [long]
  have xy : x < y := by unfold x y; linarith only [sq_pos_of_pos dp]
  have yt : y < t := sub_lt_self _ (by positivity)
  have rx := ra₀.trans start
  have sx := hr.1.trans rx
  have arc := run.arc t ⟨sx.trans (xy.trans yt).le,tb.trans bt⟩
  have cont := arc.slope_cont.mono (Icc_subset_Icc sx yt.le)
  obtain ⟨a,ha,low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr xy.le) cont
  refine ⟨a,⟨start.trans ha.1,ha.2.trans_lt yt⟩,?_,?_⟩
  · exact (sub_le_sub_left ha.1 _).trans_eq (sub_sub_cancel ..)
  have root : Real.sqrt (y-x) ≤ d :=
    Real.sqrt_le_iff.mpr ⟨dp.le,by unfold x y; linarith only [sq_nonneg d]⟩
  have cn := zero_le_one.trans cap.one
  have ln := zero_le_one.trans cap.scale
  have pay := (intervalIntegral.integral_mono_on xy.le
    (intervalIntegrable_const (μ := volume) (c := Brocot.slopeSize (u a)))
    (cont.intervalIntegrable_of_Icc xy.le) (fun _ hz => low hz)).trans
    ((cap.diss x y rx xy (yt.trans tb).le).trans
      (mul_le_mul_of_nonneg_left root (mul_nonneg cn ln)))
  rw [intervalIntegral.integral_const,smul_eq_mul,show y-x = d^2/2 by unfold x y; ring] at pay
  apply le_of_mul_le_mul_right _ dp
  linarith only [pay]

/-- Cauchy charges all discarded losses to the original loss
moment and just the energy of the discarded rows at a. -/
private theorem discarded_sq {a : ℝ} {F H : Finset Lattice}
    (sp : 0 < σ) (np : 1 ≤ N)
    (high : ∀ p ∈ F, N ≤ length p)
    (height : ∀ p ∈ F, 0 < ‖(u t).val p‖^2)
    (sub : H ⊆ F) (bad : ∀ p ∈ H, σ*‖(u t).val p‖^2/4 ≤ ‖(u a).val p‖^2) :
    σ*N^2*(∑ p ∈ H, loss u t b p)^2 ≤ lossMoment u t b F * (4*Brocot.slopeSize (u a)) := by
  have cs : (∑ p ∈ H, loss u t b p)^2 ≤ lossMoment u t b H * ∑ p ∈ H, ‖(u t).val p‖^2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul H
      (fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (fun _ _ => sq_nonneg _) ?_
    intro p hp
    exact (div_mul_cancel₀ _ (height p (sub hp)).ne').symm.le
  have mono : lossMoment u t b H ≤ lossMoment u t b F :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have nn : 0 ≤ lossMoment u t b F :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have cost : σ * (∑ p ∈ H, ‖(u t).val p‖^2) ≤ 4 * ∑ p ∈ H, ‖(u a).val p‖^2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => by linarith only [bad p hp])
  have slope := high_energy_le_slope (u a) (zero_le_one.trans np) H fun p hp => high p (sub hp)
  refine (mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul_of_nonneg_right mono
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (by positivity : 0 ≤ σ*N^2)).trans ?_
  rw [show σ*N^2* (lossMoment u t b F * ∑ p ∈ H, ‖(u t).val p‖^2) =
    lossMoment u t b F * (N^2 * (σ * ∑ p ∈ H, ‖(u t).val p‖^2)) by ring]
  apply mul_le_mul_of_nonneg_left _ nn
  linarith only [mul_le_mul_of_nonneg_left cost (sq_nonneg N),slope]

/-- At least half the losses keep one common earlier date at which
the receiving strip is still ahead. The moment and total loss in
the duration bound both come from the list before removal. -/
theorem earlier_list (run : Run u g s T) (hr : r ∈ Ico s T) (ra₀ : r ≤ a₀)
    (early : a₀ < t) (tb : t < b) (bt : b < T) (cap : ClockEnergy u r b L C)
    (sp : 0 < σ) (small : σ ≤ 1/4) (np : 1 ≤ N)
    (F : Finset Lattice) (rows : ∀ p ∈ F, ReadyRow u g r a₀ t b T σ p)
    (high : ∀ p ∈ F, N ≤ length p) (zp : 0 < ∑ p ∈ F, loss u t b p) :
    ∃ a ∈ Ico a₀ t, ∃ G ⊆ F,
      (∑ p ∈ F, loss u t b p)/2 ≤ ∑ p ∈ G, loss u t b p ∧
      (∀ p ∈ G, ‖(u a).val p‖^2 ≤ σ*‖(u t).val p‖^2/4) ∧
      (t-a)*N^4*(∑ p ∈ F, loss u t b p)^4 ≤ (32*C*L*lossMoment u t b F / σ)^2 := by
  let Z := ∑ p ∈ F, loss u t b p
  let D := lossMoment u t b F
  have height (p) (hp : p ∈ F) : 0 < ‖(u t).val p‖^2 :=
    (rows p hp).height run hr (ra₀.trans early.le) tb.le bt small
  have dp : 0 < D := Finset.sum_pos
    (fun p hp => div_pos (sq_pos_of_pos (rows p hp).lost) (height p hp))
    (Finset.nonempty_of_sum_ne_zero zp.ne')
  have cp := zero_lt_one.trans_le cap.one
  have lp := zero_lt_one.trans_le cap.scale
  have freq := zero_lt_one.trans_le np
  change 0 < Z at zp
  let d := 32*C*L*D / (σ*N^2*Z^2)
  have pos : 0 < d := by unfold d; positivity
  have duration (a : ℝ) (short : t-a ≤ d^2) :
      (t-a)*N^4*Z^4 ≤ (32*C*L*D / σ)^2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right short
      (by positivity : 0 ≤ N^4)) (by positivity : 0 ≤ Z^4)).trans_eq ?_
    unfold d
    field_simp
  rcases le_total (t-a₀) (d^2) with short|long
  · exact ⟨a₀,⟨le_rfl,early⟩,F,Finset.Subset.refl _,half_le_self zp.le,
      fun p hp => (rows p hp).low,duration a₀ short⟩
  obtain ⟨a,ha,time,low⟩ := earlier_slope run hr ra₀ tb bt cap pos long
  let G := F.filter fun p => ‖(u a).val p‖^2 ≤ σ*‖(u t).val p‖^2/4
  have sub : G ⊆ F := Finset.filter_subset _ _
  refine ⟨a,ha,G,sub,?_,fun p hp => (Finset.mem_filter.mp hp).2,duration a time⟩
  have bad (p) (hp : p ∈ F \ G) : σ*‖(u t).val p‖^2/4 ≤ ‖(u a).val p‖^2 := by
    obtain ⟨mem,outside⟩ := Finset.mem_sdiff.mp hp
    exact le_of_not_ge fun good => outside (Finset.mem_filter.mpr ⟨mem,good⟩)
  have cost := discarded_sq (b := b) sp np high height Finset.sdiff_subset bad
  have spent : (∑ p ∈ F \ G, loss u t b p) ≤ Z/2 := by
    apply le_of_sq_le_sq _ (half_pos zp).le
    apply le_of_mul_le_mul_left _ (by positivity : 0 < d*σ*N^2)
    calc
      _ = d * (σ*N^2*(∑ p ∈ F \ G, loss u t b p)^2) := by ring
      _ ≤ d * (D * (4*Brocot.slopeSize (u a))) := mul_le_mul_of_nonneg_left cost pos.le
      _ = 4*D * (d * Brocot.slopeSize (u a)) := by ring
      _ ≤ 4*D * (2*C*L) := mul_le_mul_of_nonneg_left low (by positivity)
      _ = _ := by unfold d; field_simp; ring
  rw [Finset.sum_sdiff_eq_sub sub] at spent
  change Z - _ ≤ Z/2 at spent
  change Z/2 ≤ _
  linarith only [spent]

end
end APulso.CutFlow
