import APulso.Crossing
import APulso.DrivenRows

/-! A signed terminal test for the transverse replay. Control the feedback
from all rows before testing a single frequency. -/

namespace APulso.Nine
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set MeasureTheory DrivenRows
noncomputable section

variable {u : ℝ → State} {a g : ℝ → ℝ} {s H ε : ℝ}

private theorem row_cont {f : ℝ → Coeffs} (hu : Arc u f s H) (m : ℤ) :
    ContinuousOn (fun t => row (u t) m) (Icc s H) := by
  let read := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 (key m)).comp PeriodicL2.unweight
  have h : ContinuousOn (fun t => (u t).val (key m)) (Icc s H) := by
    apply (read.continuous.comp_continuousOn hu.regular).congr
    exact fun y _ => (PeriodicL2.unweight_modes (u y).property.1.1 (fun _ => rfl) _).symm
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2).continuous.comp_continuousOn h

private theorem row_le (v : State) (m : ℤ) : ‖row v m‖ ≤ wiener v.val := by
  have h := (summable_masses v.property.1.1
    (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)).2.1
  exact (PiLp.norm_apply_le (v.val (key m)) 2).trans (h.le_tsum _ (fun _ _ => norm_nonneg _))

private theorem feed_bound {z : ℤ → ℝ → ℂ} (M : ℝ)
    (bound : ∀ i, ∀ x ∈ Icc s H, ‖z i x‖ ≤ M) (m : ℤ) (x : ℝ) (hx : x ∈ Icc s H) :
    ‖feed z ε s m x‖ ≤ |ε| * M := by
  have speed_le : |speed ε s x| ≤ |ε| := by
    rw [speed, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hx.1]))
  have nb := (norm_add_le _ _).trans (add_le_add (bound (m-1) x hx) (bound (m+1) x hx))
  simp only [feed, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
  exact (mul_le_mul (by gcongr : |speed ε s x| / 2 ≤ |ε| / 2) nb (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

/-- Uniform bound on the indirect contribution per unit signed kick. -/
def feedbackCost (a : ℝ → ℝ) (ε s H : ℝ) : ℝ :=
  |ε| * (H-s) * ((∫ t in s..H, |input a s t|) / (1 - |ε| * (H-s)))

theorem change_error (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s ≤ H) (small : |ε| * (H-s) < 1)
    (cb : ContinuousOn (input a s) (Icc s H))
    (m : ℤ) :
    ‖change u a ε m H - response (length (key m)^2) s H (input a s) • direction m‖ ≤
      feedbackCost a ε s H := by
  have cz (i : ℤ) : ContinuousOn (change u a ε i) (Icc s H) :=
    ((row_cont hu i).sub (row_cont base i)).div_const _
  have ce (i : ℤ) : ContinuousOn (feed (change u a ε) ε s i) (Icc s H) := by
    unfold feed speed
    exact ContinuousOn.mul (by fun_prop) ((cz _).add (cz _))
  have bound : ∃ B : ℝ, ∀ i, ∀ x ∈ Icc s H, ‖change u a ε i x‖ ≤ B := by
    obtain ⟨M,_,hm⟩ := hu.mass_bound
    obtain ⟨N,_,hn⟩ := base.mass_bound
    refine ⟨(M+N)/‖(ε:ℂ)‖, fun i x hx => ?_⟩
    rw [change, norm_div]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add ((row_le _ _).trans (hm x hx)) ((row_le _ _).trans (hn x hx)))) (norm_nonneg _)
  have init (i : ℤ) : change u a ε i s = 0 := by
    simp only [change, jump, row, addKick, Pi.add_apply, PiLp.add_apply, kick_flat,
      add_zero, sub_self, zero_div]
  have size (i : ℤ) : ‖direction i‖ ≤ 1 := by unfold direction; split <;> simp
  exact feedback_error (rate := fun i => length (key i)^2) st (abs_nonneg ε)
    small cb (fun _ => sq_nonneg _) size cz ce bound init
    (change_law base hu jump ne) (feed_bound (ε := ε)) m

/-- The linear heat response is accurate for either driven row,
even if the profile changes sign within the replay. -/
theorem row_accuracy (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s ≤ H) (small : |ε| * (H-s) < 1) (ca : Continuous a)
    (m : ℤ) (hm : m = 1 ∨ m = -1) :
    |-(change u a ε m H).im - response 2 s H (input a s)| ≤ feedbackCost a ε s H := by
  have len : length (key m)^2 = 2 := by
    rcases hm with rfl|rfl <;> norm_num [key, length, vector,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] <;> rfl
  have err := change_error base hu jump ne st small (by unfold input; fun_prop) m
  rw [len, direction, if_pos hm] at err
  have im := (Complex.abs_im_le_norm _).trans err
  rw [neg_sub_left, abs_neg, add_comm]
  simpa [Complex.real_smul] using im

private theorem nonneg_input (pos : ∀ x ∈ Icc s H, 0 ≤ a x) (t : ℝ) (ht : t ∈ Icc s H) :
    0 ≤ input a s t := by
  unfold input
  have := pos t ht
  positivity

theorem input_pos (st : s < H) (ca : Continuous a) (pos : ∀ x ∈ Icc s H, 0 ≤ a x)
    (hit : ∃ x ∈ Icc s H, 0 < a x) : 0 < ∫ t in s..H, input a s t := by
  obtain ⟨x,hx,h⟩ := hit
  apply intervalIntegral.integral_pos st (by unfold input; fun_prop)
    (fun t ht => nonneg_input pos t ⟨ht.1.le, ht.2⟩)
  exact ⟨x,hx,by unfold input; positivity⟩

/-- Either of the two directly driven rows witnesses the excess.
The bound includes all subsequent transport back into that row. -/
theorem row_signal (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s < H) (short : H-s ≤ 1/2) (small : |ε| ≤ 1/3)
    (ca : Continuous a) (pos : ∀ x ∈ Icc s H, 0 ≤ a x) (hit : ∃ x ∈ Icc s H, 0 < a x)
    (m : ℤ) (hm : m = 1 ∨ m = -1) :
    2/15 * (∫ t in s..H, input a s t) < -(change u a ε m H).im := by
  have cb : ContinuousOn (input a s) (Icc s H) := by unfold input; fun_prop
  have bound : |ε| * (H-s) ≤ 1/6 :=
    (mul_le_mul small short (sub_nonneg.mpr st.le) (by norm_num)).trans_eq (by norm_num)
  have im := (abs_le.mp (row_accuracy base hu jump ne st.le (by linarith) ca m hm)).1
  have cap : feedbackCost a ε s H ≤ (∫ t in s..H, input a s t)/5 := by
    have eq : (∫ t in s..H, |input a s t|) = ∫ t in s..H, input a s t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le st.le]
      exact fun t ht => abs_of_nonneg (nonneg_input pos t ht)
    rw [feedbackCost, eq, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right bound (input_pos st ca pos hit).le]
  have gain : 1/3 < Real.exp (2 * (s-H)) := by
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.mpr (show (-1:ℝ) ≤ 2 * (s-H) by linarith))
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr Real.exp_one_lt_three
  have direct := (mul_lt_mul_of_pos_right gain (input_pos st ca pos hit)).trans_le
    (response_bounds st.le (by norm_num : 0 ≤ (2:ℝ)) cb (nonneg_input pos)).1
  linarith only [im, cap, direct]

/-- Normalized mean pairing of vertical velocity with sin x cos y,
written using the two positive-x rows of a real field. -/
def test (v : State) : ℝ := -((row v 1).im + (row v (-1)).im) / 2

/-- The four coefficients of the Fourier pairing with sin x cos y.
Reality reduces this complex sum to our real test. -/
theorem test_fourier (v : State) :
    Complex.I / 4 * (v.val (key 1) 2 + v.val (key (-1)) 2 -
      v.val (-(key 1)) 2 - v.val (-(key (-1))) 2) = (test v : ℂ) := by
  rw [v.property.1.2.1, v.property.1.2.1]
  apply Complex.ext <;> simp [conjVec, test, row]
  ring

theorem test_kick (b : ℝ) : test (kick b) = 0 := by simp [test, row, kick_flat]

theorem test_x (a : ℝ → ℝ) (t : ℝ) : test (ux a t) = 0 := by simp [test, x_row]

theorem test_accuracy (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s ≤ H) (small : |ε| * (H-s) < 1) (ca : Continuous a) :
    |test (u H) / ε - response 2 s H (input a s)| ≤ feedbackCost a ε s H := by
  have h := row_accuracy base hu jump ne st small ca
  have p := abs_le.mp (h 1 (Or.inl rfl))
  have n := abs_le.mp (h (-1) (Or.inr rfl))
  simp [change, x_row, Complex.div_ofReal_im] at p n
  unfold test
  rw [div_right_comm, neg_div, add_div, abs_le]
  constructor <;> linarith only [p.1, p.2, n.1, n.2]

theorem test_signal (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hu : Arc u (fun x => (ux g x).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s < H) (short : H-s ≤ 1/2) (small : |ε| ≤ 1/3)
    (ca : Continuous a) (pos : ∀ x ∈ Icc s H, 0 ≤ a x) (hit : ∃ x ∈ Icc s H, 0 < a x) :
    2/15 * (∫ t in s..H, input a s t) < test (u H) / ε := by
  have h := row_signal base hu jump ne st short small ca pos hit
  have p := h 1 (Or.inl rfl)
  have n := h (-1) (Or.inr rfl)
  simp [change, x_row, Complex.div_ofReal_im] at p n
  unfold test
  rw [div_right_comm, neg_div, add_div]
  linarith only [p,n]

end
end APulso.Nine
