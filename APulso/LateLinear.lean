import APulso.CurrentLinear
import APulso.BandCoast
import APulso.WhichWay

/-! Superpose vertical profiles under one fixed shear. The sine
reading, its leading amplitude, and the difference between the
amplitude and the rescaled reading all obey the same linear law. -/

namespace APulso.Slice.Band
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Filter
open scoped ComplexConjugate
noncomputable section

variable {m : ℕ} {f : ℤ → ℂ} {g : Fin m → ℤ → ℂ}

theorem combine (hg : ∀ i, Band (g i)) (b : Fin m → ℝ) :
    Band (fun j => ∑ i, (b i : ℂ) * g i j) := by
  refine ⟨fun d => ?_,?_,fun j => ?_⟩
  · have sm := summable_sum (s := Finset.univ) (fun i _ => ((hg i).scale (b i)).rapid d)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) sm
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
  · simp [fun i => (hg i).zero]
  simp [fun i => (hg i).real]

variable (hf : Band f) (hg : ∀ i, Band (g i)) (b : Fin m → ℝ)
  (live : ∀ i, 0 < observable (pair hf (hg i)))
  (full : 0 < observable (pair hf (combine hg b))) {t : ℝ}

include live full

theorem rows_combine (K : ℕ) (j : ℤ) (ht : 0 ≤ t) :
    rows K 1 (PeriodicIVP.flow.value (pair hf (combine hg b))) j t =
      ∑ i, (b i : ℂ) * rows K 1 (PeriodicIVP.flow.value (pair hf (hg i))) j t := by
  apply (current full K).unique
    (Current.combine (current full K).rapid (fun i => current (live i) K)
      (fun i => (b i : ℂ))) (sq_nonneg _) _ j ht
  intro k
  by_cases h : K = 1 <;> simp [init,h]

theorem signal_combine (ht : 0 ≤ t) :
    sineMode.signal (pair hf (combine hg b)) t =
      ∑ i, sineMode.signal (pair hf (hg i)) t * b i := by
  simp only [sineMode_signal,meanRow]
  rw [rows_combine hf hg b live full 1 0 ht]
  simp [Complex.im_sum,mul_comm,Finset.sum_neg_distrib]

theorem center_combine (ht : 0 ≤ t) :
    sineMode.center (pair hf (combine hg b)) t =
      ∑ i, sineMode.center (pair hf (hg i)) t * b i := by
  simp only [SlowMode.center,signal_combine hf hg b live full ht,Finset.mul_sum,mul_assoc]

theorem amplitude_combine :
    sineMode.amplitude (pair hf (combine hg b)) =
      ∑ i, sineMode.amplitude (pair hf (hg i)) * b i := by
  apply tendsto_nhds_unique (sineMode.center_limit ((exactWeight _).global_of_pos full))
  have lim := tendsto_finsetSum Finset.univ (fun i _ =>
    (sineMode.center_limit ((exactWeight _).global_of_pos (live i))).mul_const (b i))
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (center_combine hf hg b live full ht).symm

theorem tail_combine (ht : 0 ≤ t) :
    sineMode.amplitude (pair hf (combine hg b)) - sineMode.center (pair hf (combine hg b)) t =
      ∑ i, (sineMode.amplitude (pair hf (hg i)) - sineMode.center (pair hf (hg i)) t) * b i := by
  rw [amplitude_combine hf hg b live full,center_combine hf hg b live full ht]
  simp only [sub_mul,Finset.sum_sub_distrib]

end
end APulso.Slice.Band
