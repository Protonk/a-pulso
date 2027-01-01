import APulso.HistoryMix
import APulso.HistoryWeighted

/-! For a fixed allowance the weighted convolution estimate gains a
factor tending to zero uniformly over states. Approximate the allowance
by a finite symmetric list before choosing the cutoff. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot Finset Filter
noncomputable section

variable {B U D : Lattice → ℝ} {P δ ε : ℝ}

private theorem split_allowance (hb : Allowance B) (dp : 0 < δ) :
    ∃ U D : Lattice → ℝ, Allowance U ∧ Summable (fun i => (length i ^ 2 * U i)^2) ∧
      Allowance D ∧ (∑' i, (length i * D i)^2) ≤ δ ∧ ∀ i, B i = U i + D i := by
  obtain ⟨F,near⟩ := (hb.slope.hasSum.eventually (lt_mem_nhds (sub_lt_self _ dp))).exists
  let U (i : Lattice) := if i ∈ F ∨ -i ∈ F then B i else 0
  let D (i : Lattice) := if i ∈ F ∨ -i ∈ F then 0 else B i
  have finite (f : Lattice → ℝ) : Summable (fun i => (f i * U i)^2) := by
    apply summable_of_ne_finset_zero (s := F ∪ F.image Neg.neg)
    intro i hi
    have out : ¬(i ∈ F ∨ -i ∈ F) := by
      rintro (h|h)
      · exact hi (mem_union_left _ h)
      · exact hi (mem_union_right _ (mem_image.mpr ⟨-i,h,neg_neg i⟩))
    simp [U,out]
  have su := finite length
  have sd : HasSum (fun i => (length i * D i)^2)
      ((∑' i, (length i * B i)^2) - ∑' i, (length i * U i)^2) := by
    refine (hb.slope.hasSum.sub su.hasSum).congr_fun fun i => ?_
    by_cases h : i ∈ F ∨ -i ∈ F <;> simp [D,U,h]
  have keep : Allowance U := by
    refine ⟨by simp [U,hb.zero], fun i => ite_nonneg (hb.nn i) le_rfl, ?_, su⟩
    intro i
    simp only [U,neg_neg,hb.even,or_comm]
  have rest : Allowance D := by
    refine ⟨by simp [D,hb.zero], fun i => ite_nonneg le_rfl (hb.nn i), ?_, sd.summable⟩
    intro i
    simp only [D,neg_neg,hb.even,or_comm]
  refine ⟨U,D,keep,finite _,rest,?_,?_⟩
  · have cap := su.sum_le_tsum F fun _ _ => sq_nonneg _
    rw [sum_congr rfl (fun i hi => show (length i * U i)^2 = (length i * B i)^2
      by simp [U,hi])] at cap
    rw [sd.tsum_eq]
    exact sub_le_comm.mp (near.le.trans cap)
  · intro i
    by_cases h : i ∈ F ∨ -i ∈ F <;> simp [U,D,h]

private theorem split_mix (hu : Allowance U) (hd : Allowance D)
    (split : ∀ i, B i = U i + D i) (v : State) (i : Lattice) :
    mixCost B v i = mixCost U v i + mixCost D v i := by
  have xz : ‖v.val 0‖ = 0 := by simp [v.property.1.1]
  have sm {V} (hv : Allowance V) := SupplyConvolution.converges hv.zero xz
    hv.slope (amplitude_slope v).summable i
  unfold mixCost
  rw [← (sm hu).tsum_add (sm hd)]
  exact tsum_congr fun p => by rw [split p,add_mul]

private theorem mix_tail (hd : Allowance D) (v : State) (F : Finset Lattice) (P : ℝ) :
    (∑ i ∈ F, (length i * mixCost D v i)^2 / max P (length i)) ≤
      312 * ((∑' i, (length i * D i)^2) * slopeSize v) := by
  have bound := SupplyConvolution.bound hd.zero (by simp [v.property.1.1]) hd.slope.hasSum
    (amplitude_slope v)
  refine le_trans (sum_le_sum ?_) ((bound.1.sum_le_tsum F fun _ _ =>
    div_nonneg (sq_nonneg _) (norm_nonneg _)).trans bound.2)
  intro i _
  by_cases h : length i = 0
  · simp [h]
  exact div_le_div_of_nonneg_left (sq_nonneg _)
    (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)) (le_max_right ..)

private theorem mix_head (hu : Allowance U)
    (second : Summable (fun i => (length i ^ 2 * U i)^2)) (ep : 0 < ε) :
    ∃ R : ℝ, ∀ P ≥ R, ∀ (v : State) (F : Finset Lattice),
      (∑ i ∈ F, (length i * mixCost U v i)^2 / max P (length i)) ≤ ε * slopeSize v := by
  obtain ⟨C,bound⟩ := hu.mix_bound second
  refine ⟨max 1 (C/ε),fun P hp v F => ?_⟩
  have pp := zero_lt_one.trans_le ((le_max_left ..).trans hp)
  have cp : C ≤ ε * P := (div_le_iff₀' ep).mp ((le_max_right ..).trans hp)
  have yn : 0 ≤ slopeSize v := sq_nonneg _
  apply (mul_le_mul_iff_right₀ pp).mp
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_)
    ((bound v F).trans ((mul_le_mul_of_nonneg_right cp yn).trans_eq (by ring)))
  intro i _
  have nn : 0 ≤ length i := norm_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sq_nonneg _) pp (le_max_left ..)) pp.le) ?_
  rw [mul_div_cancel₀ _ pp.ne',mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ nn (le_add_of_nonneg_left zero_le_one) 2) (sq_nonneg _)

/-- For a fixed allowance and a large enough cutoff, the weighted
square of the convolution is small uniformly over states and lists. -/
theorem Allowance.mix_compact (hb : Allowance B) (ep : 0 < ε) :
    ∃ R : ℝ, ∀ P ≥ R, ∀ (v : State) (F : Finset Lattice),
      (∑ i ∈ F, (length i * mixCost B v i)^2 / max P (length i)) ≤ ε * slopeSize v := by
  obtain ⟨U,D,hu,second,hd,tail,split⟩ :=
    split_allowance hb (by positivity : 0 < ε/1248)
  obtain ⟨R,head⟩ := mix_head hu second (by positivity : 0 < ε/4)
  refine ⟨R,fun P hp v F => ?_⟩
  have yn : 0 ≤ slopeSize v := sq_nonneg _
  have low := head P hp v F
  have high := (mix_tail hd v F P).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right tail yn) (by norm_num))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (add_le_add low high) zero_le_two).trans_eq (by ring))
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [split_mix hu hd split, mul_add, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by
    nlinarith only [sq_nonneg (length i * mixCost U v i - length i * mixCost D v i)])
      ((norm_nonneg _).trans (le_max_right ..))

end
end APulso.CutFlow
