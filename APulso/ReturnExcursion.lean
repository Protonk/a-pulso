import APulso.ReturnSquares

/-! A sample between two zeros costs squared input on the whole
interval. Other zeros may lie strictly between the chosen endpoints. -/

namespace APulso.Agreement
open Set MeasureTheory
noncomputable section

variable {s p b μ : ℝ} {m D T : ℝ → ℝ}

private theorem integral_abs_sq (sb : s ≤ b) (cD : ContinuousOn D (Icc s b)) :
    (∫ t in s..b, |D t|) ^ 2 ≤ (b-s) * (∫ t in s..b, D t ^ 2) := by
  rcases sb.eq_or_lt with rfl | lt
  · simp
  let I := ∫ t in s..b, |D t|
  have left := (cD.abs.const_mul (2 * I * (b-s))).intervalIntegrable_of_Icc sb
    (μ := volume)
  have first := ((cD.pow 2).const_mul ((b-s)^2)).intervalIntegrable_of_Icc sb
    (μ := volume)
  have last := intervalIntegrable_const (μ := volume) (a := s) (b := b) (c := I^2)
  have bound := intervalIntegral.integral_mono_on sb left (first.add last) (by
    intro t _
    simp only [Pi.pow_apply]
    rw [← sq_abs (D t)]
    linarith only [sq_nonneg ((b-s) * |D t| - I)])
  erw [intervalIntegral.integral_add first last, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at bound
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  dsimp only [I, Pi.pow_apply] at bound
  linarith only [bound]

/-- The sum of the absolute changes on either side of a sample is
controlled by a single integral of the squared velocity. -/
theorem two_leg_square (sp : s ≤ p) (pb : p ≤ b)
    (cm : ContinuousOn m (Icc s b)) (cD : ContinuousOn D (Icc s b))
    (law : ∀ t ∈ Ioo s b, HasDerivWithinAt m (D t) (Ici t) t) :
    (|m p - m s| + |m b - m p|)^2 ≤ (b-s) * (∫ t in s..b, D t ^ 2) := by
  have step {u v : ℝ} (su : s ≤ u) (uv : u ≤ v) (vb : v ≤ b) :
      |m v - m u| ≤ ∫ t in u..v, |D t| := by
    have sub := Icc_subset_Icc su vb
    rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le uv (cm.mono sub)
      (fun t ht => (law t (Ioo_subset_Ioo su vb ht)).Ioi_of_Ici)
      ((cD.mono sub).intervalIntegrable_of_Icc uv)]
    exact intervalIntegral.abs_integral_le_integral_abs uv
  refine le_trans ?_ (integral_abs_sq (sp.trans pb) cD)
  apply pow_le_pow_left₀ (by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((cD.abs.mono (Icc_subset_Icc_right pb)).intervalIntegrable_of_Icc sp)
    ((cD.abs.mono (Icc_subset_Icc_left sp)).intervalIntegrable_of_Icc pb)]
  exact add_le_add (step le_rfl sp pb) (step sp pb le_rfl)

/-- Any sample between two zeros, including a maximum. The diagonal
may have either sign because its endpoint terms vanish. -/
theorem excursion_square (sp : s ≤ p) (pb : p ≤ b)
    (cm : ContinuousOn m (Icc s b)) (cT : ContinuousOn T (Icc s b))
    (law : ∀ t ∈ Ioo s b, HasDerivWithinAt m (T t - μ * m t) (Ici t) t)
    (start : m s = 0) (stop : m b = 0) :
    4 * m p ^ 2 ≤ (b-s) * (∫ t in s..b, T t ^ 2) := by
  have sb := sp.trans pb
  have motion := two_leg_square sp pb cm (cT.sub (cm.const_mul μ)) law
  rw [start, stop, sub_zero, zero_sub, abs_neg, ← two_mul, mul_pow, sq_abs] at motion
  norm_num only [Pi.sub_apply] at motion
  have eq := damped_square sb cm cT law
  rw [start, stop] at eq
  have pos : 0 ≤ ∫ t in s..b, m t ^ 2 :=
    intervalIntegral.integral_nonneg sb fun _ _ => sq_nonneg _
  refine le_trans motion (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr sb))
  linarith only [eq, mul_nonneg (sq_nonneg μ) pos]

variable {ι : Type*} {u v sample : ι → ℝ} {J : Finset ι}

/-- Squared input on a finite selection of intervals with disjoint
interiors. Endpoints may coincide and there can be unused intervals. -/
theorem sum_square_on_disjoint (sb : s ≤ b) (cT : ContinuousOn T (Icc s b))
    (inside : ∀ i ∈ J, s ≤ u i ∧ u i < v i ∧ v i ≤ b)
    (disj : (J : Set ι).PairwiseDisjoint fun i => Ioo (u i) (v i)) :
    (∑ i ∈ J, ∫ t in u i..v i, T t ^ 2) ≤ ∫ t in s..b, T t ^ 2 := by
  have sub (i) (hi : i ∈ J) : Ioo (u i) (v i) ⊆ Ioc s b :=
    (Ioo_subset_Ioo (inside i hi).1 (inside i hi).2.2).trans Ioo_subset_Ioc_self
  have int : IntegrableOn (fun t => T t ^ 2) (Ioc s b) volume :=
    ((cT.pow 2).intervalIntegrable_of_Icc sb).1
  rw [intervalIntegral.integral_of_le sb]
  calc
    _ = ∑ i ∈ J, ∫ t in Ioo (u i) (v i), T t ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [intervalIntegral.integral_of_le (inside i hi).2.1.le, integral_Ioc_eq_integral_Ioo]
    _ = ∫ t in ⋃ i ∈ J, Ioo (u i) (v i), T t ^ 2 :=
      (integral_biUnion_finset J (fun _ _ => measurableSet_Ioo) disj
        (fun i hi => int.mono_set (sub i hi))).symm
    _ ≤ _ := setIntegral_mono_set int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (iUnion₂_subset sub).eventuallyLE

/-- The chosen zeros need not be consecutive in the full zero set.
Each gap has its own length and its own sample. -/
theorem excursion_sum (sb : s ≤ b) (cm : ContinuousOn m (Icc s b))
    (cT : ContinuousOn T (Icc s b))
    (law : ∀ t ∈ Ioo s b, HasDerivWithinAt m (T t - μ * m t) (Ici t) t)
    (inside : ∀ i ∈ J, s ≤ u i ∧ u i < v i ∧ v i ≤ b)
    (disj : (J : Set ι).PairwiseDisjoint fun i => Ioo (u i) (v i))
    (zeros : ∀ i ∈ J, m (u i) = 0 ∧ m (v i) = 0)
    (samples : ∀ i ∈ J, sample i ∈ Icc (u i) (v i)) :
    (∑ i ∈ J, 4 * m (sample i) ^ 2 / (v i - u i)) ≤ ∫ t in s..b, T t ^ 2 := by
  refine le_trans (Finset.sum_le_sum ?_) (sum_square_on_disjoint sb cT inside disj)
  intro i hi
  obtain ⟨su, uv, vb⟩ := inside i hi
  rw [div_le_iff₀ (sub_pos.mpr uv), mul_comm _ (v i - u i)]
  exact excursion_square (samples i hi).1 (samples i hi).2
    (cm.mono (Icc_subset_Icc su vb)) (cT.mono (Icc_subset_Icc su vb))
    (fun t ht => law t (Ioo_subset_Ioo su vb ht)) (zeros i hi).1 (zeros i hi).2

end
end APulso.Agreement
