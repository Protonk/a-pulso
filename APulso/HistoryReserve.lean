import APulso.HistoryMix

/-! Reserve the cost of bringing the old inventory to one earlier
transaction. Both squared input costs can be paid all the way to the
horizon, even when the motion has no value there. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set Brocot Filter MeasureTheory
noncomputable section

variable {u g : ℝ → State} {s b₀ T l ε : ℝ} {V : Lattice → ℝ}

/-- Integrate on finite lists first. Values assigned at T are immaterial. -/
private theorem cost_integrals (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    {f : Lattice → ℝ → ℝ} {w : Lattice → ℝ} {C : ℝ}
    (nn : ∀ i t, 0 ≤ f i t) (one : ∀ i, 1 ≤ w i)
    (cont : ∀ b ∈ Ico s T, ∀ i, ContinuousOn (f i) (Icc s b))
    (cap : ∀ t ∈ Ico s T, ∀ F : Finset Lattice,
      (∑ i ∈ F, w i * f i t) ≤ C * slopeSize (u t)) :
    (∀ i, IntervalIntegrable (f i) volume b₀ T) ∧
      Summable (fun i => w i * ∫ z in b₀..T, f i z) := by
  have major : IntervalIntegrable (fun z => C * slopeSize (u z)) volume b₀ T :=
    (run.slope_integrable.const_mul C).mono_set (by
      rw [uIcc_of_le hb.2.le,uIcc_of_le run.lt.le]
      exact Icc_subset_Icc_left hb.1)
  have sub : Ioo b₀ T ⊆ Ico s T := fun _ h => ⟨hb.1.trans h.1.le,h.2⟩
  have hi (i) : IntervalIntegrable (f i) volume b₀ T := by
    have ci : ContinuousOn (f i) (Ioo b₀ T) := by
      intro t ht
      obtain ⟨b,tb,bt⟩ := exists_between ht.2
      have st := hb.1.trans_lt ht.1
      exact ((cont b ⟨(st.trans tb).le,bt⟩ i).continuousAt
        (Icc_mem_nhds st tb)).continuousWithinAt
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hb.2.le] at major ⊢
    refine Integrable.mono' major (ci.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (nn i t)]
    refine (le_mul_of_one_le_left (nn i t) (one i)).trans ?_
    simpa only [Finset.sum_singleton] using cap t (sub ht) {i}
  refine ⟨hi,summable_of_sum_le (c := ∫ z in b₀..T, C * slopeSize (u z))
    (fun i => mul_nonneg (zero_le_one.trans (one i))
      (intervalIntegral.integral_nonneg hb.2.le fun t _ => nn i t)) ?_⟩
  intro F
  let row (i) (z : ℝ) := w i * f i z
  have each (i) (_ : i ∈ F) : IntervalIntegrable (row i) volume b₀ T :=
    (hi i).const_mul (w i)
  have sum : IntervalIntegrable (fun z => ∑ i ∈ F, row i z) volume b₀ T := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  have le := intervalIntegral.integral_mono_on_of_le_Ioo hb.2.le sum major
    (fun t ht => cap t (sub ht) F)
  rw [intervalIntegral.integral_finsetSum each] at le
  simpa only [row,intervalIntegral.integral_const_mul] using le

private theorem mix_integrals (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    (hv : Inventory u g s b₀ T V) :
    (∀ i, IntervalIntegrable (fun z => mixCost V (u z) i ^ 2) volume b₀ T) ∧
    Summable (fun i => (1+length i)^2 * ∫ z in b₀..T, mixCost V (u z) i ^ 2) := by
  obtain ⟨C,cap⟩ := hv.mix_bound
  refine cost_integrals run hb (C := C) (fun _ _ => sq_nonneg _) (fun i => ?_)
    (fun b h i => (mixCost_cont run h hv.toAllowance i).pow 2) (fun t _ => cap (u t))
  exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))

/-- A one-derivative allowance pays for half a derivative on the
convolution. At zero the weight vanishes, so only the other outputs
are asserted to have individually integrable squares. -/
theorem Allowance.mix_integrals (hv : Allowance V) (run : Run u g s T) (hb : b₀ ∈ Ico s T) :
    (∀ i ≠ 0, IntervalIntegrable (fun z => mixCost V (u z) i ^ 2) volume b₀ T) ∧
    Summable (fun i => length i * ∫ z in b₀..T, mixCost V (u z) i ^ 2) := by
  let H := ∑' i, (length i * V i)^2
  have cap (t) (_ : t ∈ Ico s T) (F : Finset Lattice) :
      (∑ i ∈ F, 1 * (length i * mixCost V (u t) i ^ 2)) ≤ 312 * H * slopeSize (u t) := by
    have amp : HasSum (fun p => (length p * ‖(u t).val p‖)^2) (slopeSize (u t)) := by
      simpa only [profile,pow_one,slopeSize] using squares (u t) 1 (by decide)
    have conv := SupplyConvolution.bound hv.zero (by simp [(u t).property.1.1]) hv.slope.hasSum amp
    rw [mul_assoc]
    refine le_trans (le_of_eq ?_) ((conv.1.sum_le_tsum F
      (fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _))).trans conv.2)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul]
    change length i * mixCost V (u t) i ^ 2 = (length i * mixCost V (u t) i)^2 / length i
    by_cases iz : i = 0
    · simp [iz,show length 0 = 0 by simp [length,vector]]
    have pos := zero_lt_one.trans_le (frequency_gap iz)
    field_simp
  obtain ⟨each,all⟩ := cost_integrals run hb
    (f := fun i z => length i * mixCost V (u z) i ^ 2) (w := fun _ => 1)
    (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) (fun _ => le_rfl)
    (fun _ h i => ((mixCost_cont run h hv i).pow 2).const_mul _) cap
  refine ⟨fun i hi => ?_,by simpa only [one_mul,intervalIntegral.integral_const_mul] using all⟩
  have pos := zero_lt_one.trans_le (frequency_gap hi)
  simpa only [mul_div_cancel_left₀ _ pos.ne'] using (each i).div_const (length i)

theorem input_integrals (run : Run u g s T) (hb : b₀ ∈ Ico s T) :
    (∀ i, IntervalIntegrable (fun z => inputSquares (u z) i) volume b₀ T) ∧
    Summable (fun i => ∫ z in b₀..T, inputSquares (u z) i) := by
  let M := RelayLate.reserve (u s) g s T
  have cap (t) (ht : t ∈ Ico s T) (F : Finset Lattice) :
      (∑ i ∈ F, 1 * inputSquares (u t) i) ≤ M * slopeSize (u t) := by
    simp only [one_mul]
    have hs := inputSquares_sum (u t)
    exact ((hs.summable.sum_le_tsum F (fun i _ => inputSquares_nn _ i)).trans_eq hs.tsum_eq).trans
      (mul_le_mul_of_nonneg_right (run.energy_le ht) (sq_nonneg _))
  simpa only [one_mul] using cost_integrals run hb
    (f := fun i z => inputSquares (u z) i) (w := fun _ => 1)
    (fun _ _ => inputSquares_nn ..) (fun _ => le_rfl) (fun _ h => inputSquares_cont run h) cap

theorem mixCost_sq_integrable (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    (hv : Inventory u g s b₀ T V) (i : Lattice) :
    IntervalIntegrable (fun z => mixCost V (u z) i ^ 2) volume b₀ T :=
  (mix_integrals run hb hv).1 i

theorem inputSquares_integrable (run : Run u g s T) (hb : b₀ ∈ Ico s T) (i : Lattice) :
    IntervalIntegrable (fun z => inputSquares (u z) i) volume b₀ T :=
  (input_integrals run hb).1 i

/-- A single even allowance pays for the earlier growth test at every
nonzero output, including any k additional ordered erasures there. -/
theorem historyReserve (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    (hv : Inventory u g s b₀ T V) (hl : 0 < l) (he : 0 < ε) (k : ℕ) :
    ∃ B, Allowance B ∧ ∀ i ≠ 0,
      3 * V i ^ 2 + 6 / l^2 * (∫ z in b₀..T, mixCost V (u z) i ^ 2) +
      2 * k / (l^2 * length i ^ 2) * (∫ z in b₀..T, inputSquares (u z) i) ≤ ε * B i ^ 2 := by
  let M (i) := ∫ z in b₀..T, mixCost V (u z) i ^ 2
  let I (i) := ∫ z in b₀..T, inputSquares (u z) i
  let R (i) := 3 * V i ^ 2 + 6 / l^2 * M i + 2 * k / (l^2 * length i ^ 2) * I i
  let B (i) := if i = 0 then 0 else Real.sqrt (R i / ε)
  have mn (i) : 0 ≤ M i := intervalIntegral.integral_nonneg hb.2.le fun _ _ => sq_nonneg _
  have inn (i) : 0 ≤ I i :=
    intervalIntegral.integral_nonneg hb.2.le fun _ _ => inputSquares_nn ..
  have eq (i) (hi : i ≠ 0) : B i ^ 2 = R i / ε := by
    have mp := mn i
    have ip := inn i
    rw [show B i = _ from if_neg hi,Real.sq_sqrt]
    unfold R
    positivity
  refine ⟨B,⟨if_pos rfl,fun i => ?_,fun i => ?_,?_⟩,fun i hi => ?_⟩
  · unfold B
    split <;> positivity
  · simp only [B,R,M,I,neg_eq_zero,hv.even,MildState.length_neg,
      mixCost_neg hv.toAllowance,inputSquares_neg]
  · have sm : Summable (fun i => (1+length i)^2 * M i) := (mix_integrals run hb hv).2
    have si : Summable I := (input_integrals run hb).2
    have major := (((hv.slope.mul_left 3).add (sm.mul_left (6 / l^2))).add
      (si.mul_left (2 * k / l^2))).div_const ε
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) major
    by_cases hi : i = 0
    · rw [show B i = 0 from if_pos hi,mul_zero,zero_pow (by decide : 2 ≠ 0)]
      have mp := mn i
      have ip := inn i
      positivity
    have lp := zero_lt_one.trans_le (frequency_gap hi)
    rw [mul_pow,eq i hi,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ he.le
    have step := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ lp.le (le_add_of_nonneg_left zero_le_one) 2) (mn i))
      (by positivity : 0 ≤ 6 / l^2)
    refine le_trans (le_of_eq ?_) (add_le_add (add_le_add le_rfl step) le_rfl)
    unfold R
    field_simp
  · rw [eq i hi,mul_div_cancel₀ _ he.ne']

end
end APulso.CutFlow
