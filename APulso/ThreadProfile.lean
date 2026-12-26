import APulso.Profiles

/-! The vertical displacement of the unedited material line. The
extension by zero gives a continuous drive even at both switches. -/

namespace APulso.Thread
open Real Set
noncomputable section

private theorem truncate {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t)
    (l : f 0 = 0 ∧ g 0 = 0) (r : f 1 = 0 ∧ g 1 = 0) (t : ℝ) :
    HasDerivAt ((Icc (0 : ℝ) 1).indicator f) ((Icc (0 : ℝ) 1).indicator g t) t := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem ht]
    by_cases hi : t ∈ Ioo (0 : ℝ) 1
    · apply (d t).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hi.1 hi.2] with x hx using
        indicator_of_mem (Ioo_subset_Icc_self hx) _
    have e : f t = 0 ∧ g t = 0 := by
      have : t = 0 ∨ t = 1 := by
        simp only [mem_Icc,mem_Ioo] at ht hi
        grind
      rcases this with rfl | rfl
      · exact l
      · exact r
    rw [← hasDerivWithinAt_univ, ← union_compl_self (Icc (0 : ℝ) 1)]
    apply HasDerivWithinAt.union
    · exact (d t).hasDerivWithinAt.congr (fun _ hx => indicator_of_mem hx _)
        (indicator_of_mem ht _)
    rw [e.2]
    exact (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr
      (fun _ hx => indicator_of_notMem hx _) ((indicator_of_mem ht _).trans e.1)
  rw [indicator_of_notMem ht]
  apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with x hx using
    indicator_of_notMem hx _

def P := (Icc (0:ℝ) 1).indicator (fun t => -(8/5) * sin (π*t)^4)

def a := (Icc (0:ℝ) 1).indicator (fun t => -(32/5) * π * sin (π*t)^3 * cos (π*t))

def a' := (Icc (0:ℝ) 1).indicator (fun t =>
  32/5 * π^2 * (sin (π*t)^4 - 3 * sin (π*t)^2 * cos (π*t)^2))

theorem P_deriv (t : ℝ) : HasDerivAt P (a t) t := by
  apply truncate _ (by simp) (by simp)
  intro x
  convert! ((((hasDerivAt_id' x).const_mul π).sin.fun_pow 4).const_mul (-(8/5))) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  ring

theorem a_deriv (t : ℝ) : HasDerivAt a (a' t) t := by
  apply truncate _ (by simp) (by simp)
  intro x
  have h := (hasDerivAt_id' x).const_mul π
  convert! ((h.sin.fun_pow 3).const_mul (-(32/5) * π)).mul h.cos using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  ring

theorem a_cont : Continuous a :=
  continuous_iff_continuousAt.mpr fun t => (a_deriv t).continuousAt

theorem a'_cont : Continuous a' := by
  apply continuous_indicator
  · rw [frontier_Icc zero_le_one]
    simp
  · fun_prop

theorem P_zero : P 0 = 0 := by simp [P]
theorem P_one : P 1 = 0 := by simp [P]
theorem P_half : P (1/2) = -(8/5) := by
  rw [P, indicator_of_mem (by norm_num), mul_one_div, sin_pi_div_two, one_pow, mul_one]

theorem a_zero : a 0 = 0 := by simp [a]
theorem a_one : a 1 = 0 := by simp [a]
theorem a_half : a (1/2) = 0 := by
  rw [a, indicator_of_mem (by norm_num), mul_one_div, cos_pi_div_two, mul_zero]

theorem drive_half : (a'+a) (1/2) = 32/5 * π^2 := by
  rw [Pi.add_apply, a_half, add_zero, a', indicator_of_mem (by norm_num), mul_one_div,
    sin_pi_div_two, cos_pi_div_two]
  norm_num

theorem drive_zero : (a'+a) 0 = 0 := by simp [a', a_zero]
theorem drive_one : (a'+a) 1 = 0 := by simp [a', a_one]

theorem after {t : ℝ} (ht : 1 ≤ t) : P t = 0 ∧ a t = 0 ∧ (a'+a) t = 0 := by
  rcases ht.eq_or_lt with rfl | h
  · exact ⟨P_one,a_one,drive_one⟩
  have ext : t ∉ Icc (0:ℝ) 1 := fun mem => h.not_ge mem.2
  simp [P,a',a,indicator_of_notMem ext]

theorem a_pos (t : ℝ) (ht : t ∈ Ioo (1/2:ℝ) 1) : 0 < a t := by
  have lo : π / 2 < π*t := by linarith only [mul_lt_mul_of_pos_left ht.1 pi_pos]
  have hi : π*t < π := by simpa using mul_lt_mul_of_pos_left ht.2 pi_pos
  have hs := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hi
  have hc := cos_neg_of_pi_div_two_lt_of_lt lo (by linarith [pi_pos])
  rw [a, indicator_of_mem (by constructor <;> linarith only [ht.1,ht.2])]
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) pi_pos) (by positivity)) hc

theorem a_nonneg (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 1) : 0 ≤ a t := by
  rcases ht.1.eq_or_lt with rfl | h
  · exact a_half.ge
  rcases ht.2.eq_or_lt with rfl | h'
  · exact a_one.ge
  exact (a_pos _ ⟨h,h'⟩).le

theorem a_hit : ∃ t ∈ Icc (1/2:ℝ) 1, 0 < a t :=
  ⟨3/4, by norm_num, a_pos _ (by norm_num)⟩

theorem displacement (s t : ℝ) : (∫ x in s..t, a x) = P t - P s :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => P_deriv x)
    (a_cont.intervalIntegrable _ _)

end
end APulso.Thread
