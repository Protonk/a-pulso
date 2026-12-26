import APulso.CarryRows
import APulso.CarryScalar

/-! Compare the realized heat reference with the unedited amplitude.
The antitone scalar law controls the effect of neighboring rows on
the measured amplitude. This closes the estimates for those rows. -/

namespace APulso.Feedback
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Nine Set DrivenRows
noncomputable section

variable {u : ℝ → State} {a b : ℝ → ℝ} {s H ε : ℝ}

/-- Any uniform bound on normalized rows yields a quadratic bound on
the change in the actual amplitude under feedback. -/
theorem amplitude_stability
    (da : ∀ t, HasDerivAt a (drift (a t)) t)
    (hu : Evolves u s H) (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (start : b s = a s) (hz : RowSystem (change u b ε) b ε s H)
    {M : ℝ} (bound : ∀ i, ∀ t ∈ Icc s H, ‖change u b ε i t‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc s H) :
    |amplitude (u t) - a t| ≤ 2 * |ε| * (|ε| * M) * (t-s) := by
  have m0 := (norm_nonneg _).trans (bound 0 t ht)
  have ca : Continuous a := continuous_iff_continuousAt.mpr (fun t => (da t).continuousAt)
  have cy : ContinuousOn (fun t => amplitude (u t)) (Icc s H) :=
    (Complex.continuous_re.comp_continuousOn (row_cont hu 0)).const_mul 2
  have init : amplitude (u s) = a s := by simp [amplitude_change ne u b,hz.init,start]
  apply drift_stability (by positivity) ca.continuousOn cy init
    (fun x _ => (da x).hasDerivWithinAt) _ ht
  intro x hx
  refine ⟨2 * ε * (feed (change u b ε) ε s 0 x).re, ?_, ?_⟩
  · apply (hu.amplitude_law jump ne x hx).congr_deriv
    rw [test_feed ne]
    ring
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (feed_bound _ bound _ _ ⟨hx.1,hx.2.le⟩)) (by positivity)

/-- The change of heat reference enters the normalized row equations
as a perturbation of the direct input. -/
private theorem input_shift
    (da : ∀ t, HasDerivAt a (drift (a t)) t)
    (hu : Evolves u s H) (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (start : b s = a s) (hz : RowSystem (change u b ε) b ε s H)
    (small : |2 * ε| * (H-s) < 1)
    {M : ℝ} (bound : ∀ i, ∀ t ∈ Icc s H, ‖change u b ε i t‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc s H) :
    |input b s t - input a s t| ≤ |ε| * M := by
  have m0 := (norm_nonneg _).trans (bound 0 t ht)
  have err := amplitude_stability da hu jump ne start hz bound t ht
  have e : |amplitude (u t) - a t| ≤ 2 * |ε| * M := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at small
    have short : |ε| * (t-s) ≤ 1 := (mul_le_mul_of_nonneg_left
      (sub_le_sub_right ht.2 s) (abs_nonneg ε)).trans (by linarith)
    refine err.trans ?_
    rw [show 2 * |ε| * (|ε| * M) * (t-s) = 2 * |ε| * M * (|ε| * (t-s)) by ring]
    exact mul_le_of_le_one_right (by positivity) short
  have ref : |b t - amplitude (u t)| ≤ 2 * |ε| * M := by
    rw [abs_sub_comm,amplitude_change ne u b,add_sub_cancel_left,abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      (bound 0 t ht)) (by positivity)
  unfold input
  rw [← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have cap := mul_le_of_le_one_left (abs_nonneg (b t-a t))
    (Real.exp_le_one_iff.mpr (show -(t-s) ≤ 0 by linarith [ht.1]))
  linarith only [cap, abs_sub_le (b t) (amplitude (u t)) (a t), ref, e]

/-- Estimate every normalized row by the response to the unedited
profile. The reference b uses the controller history of u. At most
half the doubled error budget is needed for the change of input. -/
theorem carry_rows
    (da : ∀ t, HasDerivAt a (drift (a t)) t)
    (hu : Evolves u s H) (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (cb : Continuous b) (start : b s = a s) (hz : RowSystem (change u b ε) b ε s H)
    (st : s ≤ H) (small : |2 * ε| * (H-s) < 1) (m : ℤ) :
    ‖change u b ε m H - response (length (key m)^2) s H (input a s) • direction m‖ ≤
      feedbackCost a (2 * ε) s H := by
  let z := change u b ε
  let e (i : ℤ) (t : ℝ) := (input b s t - input a s t) • direction i + feed z ε s i t
  have ca : Continuous a := continuous_iff_continuousAt.mpr (fun t => (da t).continuousAt)
  have ce (i : ℤ) : ContinuousOn (e i) (Icc s H) :=
    ContinuousOn.add (by unfold input; fun_prop) (hz.feed_cont i)
  have size (i : ℤ) : ‖direction i‖ ≤ 1 := by unfold direction; split <;> simp
  refine feedback_error (rate := fun i => length (key i)^2) st (abs_nonneg (2*ε))
    small (by unfold input; fun_prop) (fun _ => sq_nonneg _) size hz.cont ce
    hz.bounded hz.init ?_ ?_ m
  · intro i t ht
    apply (hz.law i t ht).congr_deriv
    simp only [e,z,sub_smul]
    abel
  intro M bound i t ht
  apply (norm_add_le _ _).trans
  have shift := input_shift da hu jump ne start hz small bound t ht
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have c := (mul_le_of_le_one_right (abs_nonneg _) (size i)).trans shift
  exact (add_le_add c (feed_bound _ bound _ _ ht)).trans_eq (by ring)

/-- The measured test per unit signed kick has the same first variation
as a replay of the original command, for every attained evolution. -/
theorem carry_accuracy
    (da : ∀ t, HasDerivAt a (drift (a t)) t)
    (hu : Evolves u s H) (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s ≤ H) (small : |2 * ε| * (H-s) < 1) :
    |test (u H) / ε - response 2 s H (input a s)| ≤ feedbackCost a (2 * ε) s H := by
  obtain ⟨b,cb,start,hz⟩ := hu.conditioned st jump ne
  have row_est (m : ℤ) (hm : m = 1 ∨ m = -1) :
      |-(change u b ε m H).im - response 2 s H (input a s)| ≤ feedbackCost a (2 * ε) s H := by
    have len : length (key m)^2 = 2 := by
      rcases hm with rfl|rfl <;> norm_num [key,length,vector,
        EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] <;> rfl
    have err := carry_rows da hu jump ne cb start hz st small m
    rw [len, direction, if_pos hm] at err
    have im := (Complex.abs_im_le_norm _).trans err
    rw [neg_sub_left, abs_neg, add_comm]
    simpa [Complex.real_smul] using im
  have p := abs_le.mp (row_est 1 (Or.inl rfl))
  have n := abs_le.mp (row_est (-1) (Or.inr rfl))
  simp [change, x_row, Complex.div_ofReal_im] at p n
  unfold test
  rw [div_right_comm, neg_div, add_div, abs_le]
  constructor <;> linarith only [p.1, p.2, n.1, n.2]

end
end APulso.Feedback
