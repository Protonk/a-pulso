import APulso.EraseSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A nonnegative, nonempty seed with all derivative bounds.
The same seed works at any delay. -/

namespace APulso.Erase
open Set Real Filter Topology Metric
noncomputable section

def bump (t : ℝ) := expNegInvGlue (t/4096) * expNegInvGlue ((1-t)/4096)
def seed (s : ℝ) : Jet := fun n t => iteratedDeriv n bump (t-s)

theorem bump_pos {t : ℝ} (h : t ∈ Ioo (0:ℝ) 1) : 0 < bump t :=
  mul_pos (expNegInvGlue.pos_of_pos (by linarith [h.1]))
    (expNegInvGlue.pos_of_pos (by linarith [h.2]))

theorem bump_nonneg (t : ℝ) : 0 ≤ bump t :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

private theorem regular (n : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv n bump) (iteratedDeriv (n+1) bump t) t := by
  have h : ContDiff ℝ (↑(n+1:ℕ)) bump :=
    (expNegInvGlue.contDiff.comp (g := expNegInvGlue) (f := fun t : ℝ => t/4096)
      (by fun_prop)).mul (expNegInvGlue.contDiff.comp (f := fun t : ℝ => (1-t)/4096) (by fun_prop))
  rw [iteratedDeriv_succ]
  exact (h.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n) t).hasDerivAt

private theorem outside (n : ℕ) (t : ℝ) (ht : t ∉ Ioo (0:ℝ) 1) :
    iteratedDeriv n bump t = 0 := by
  induction n generalizing t with
  | zero =>
    rw [iteratedDeriv_zero,bump]
    rcases le_or_gt t 0 with h|h
    · rw [expNegInvGlue.zero_of_nonpos (by linarith : t/4096 ≤ 0),zero_mul]
    rw [expNegInvGlue.zero_of_nonpos (show (1-t)/4096 ≤ 0 by
      linarith [not_lt.mp (fun a => ht ⟨h,a⟩)]),mul_zero]
  | succ n ih =>
    have aux (S : Set ℝ) (hu : UniqueDiffWithinAt ℝ S t) (mem : t ∈ S)
        (sub : ∀ x ∈ S, x ∉ Ioo (0:ℝ) 1) : iteratedDeriv (n+1) bump t = 0 :=
      hu.eq_deriv S (regular n t).hasDerivWithinAt
        ((hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr_of_mem
          (fun x hx => ih x (sub x hx)) mem)
    rcases le_or_gt t 0 with h|h
    · exact aux (Iic t) (uniqueDiffWithinAt_Iic _) (by simp)
        (fun x hx hh => hh.1.not_ge (le_trans hx h))
    exact aux (Ici t) (uniqueDiffWithinAt_Ici _) (by simp)
      (fun x hx hh => ht ⟨h,lt_of_le_of_lt hx hh.2⟩)

private def F (z : ℂ) := Complex.exp (-4096 * (z⁻¹ + (1-z)⁻¹))

private theorem geo {z : ℂ} {d : ℝ} (hd : 0 < d) (hz : ‖z-d‖ ≤ d/2) :
    z ≠ 0 ∧ 1/(8*d) ≤ z⁻¹.re := by
  have r := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).1
  simp only [Complex.sub_re,Complex.ofReal_re] at r
  have ne : z ≠ 0 := fun e => by rw [e,Complex.zero_re] at r; linarith
  refine ⟨ne,?_⟩
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
  have hn := norm_le_norm_sub_add z d
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] at hn
  have := norm_pos_iff.mpr ne
  field_simp
  nlinarith [sq_nonneg (2*d - ‖z‖)]

private theorem analytic {z : ℂ} (h : z ≠ 0) (h' : 1-z ≠ 0) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n F) z := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; unfold F; fun_prop
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem restrict (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    iteratedDeriv n bump t = (iteratedDeriv n F (t:ℂ)).re := by
  obtain ⟨a,b⟩ := ht
  induction n generalizing t with
  | zero =>
    rw [iteratedDeriv_zero,iteratedDeriv_zero,bump,expNegInvGlue,expNegInvGlue,
      if_neg (by linarith : ¬ t/4096 ≤ 0),if_neg (by linarith : ¬ (1-t)/4096 ≤ 0),← exp_add]
    rw [← Complex.ofReal_re (exp _),Complex.ofReal_exp,F]
    push_cast
    rw [inv_div,inv_div,div_eq_mul_inv,div_eq_mul_inv]
    ring_nf
  | succ n ih =>
    have e := (analytic (z := t) (by exact_mod_cast a.ne')
      (by exact_mod_cast (sub_pos.mpr b).ne') n).differentiableAt.hasDerivAt.real_of_complex
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    refine (e.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioo_mem_nhds a b] with x hx using ih x hx.1 hx.2



private theorem budget (n : ℕ) : (n.factorial:ℝ)^2 / 256^n ≤ scale n := by
  induction n with
  | zero => norm_num [scale]
  | succ n ih =>
    rw [scale,Nat.factorial_succ,pow_succ]
    push_cast
    calc
      _ = ((n:ℝ)+1)^2 / 256 * ((n.factorial:ℝ)^2/256^n) := by ring
      _ ≤ _ := mul_le_mul (by gcongr; norm_num) ih (by positivity) (by positivity)

private theorem cap (n : ℕ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    |iteratedDeriv n bump t| ≤ scale n := by
  let d := min t (1-t)
  have hd : 0 < d := lt_min ht.1 (sub_pos.mpr ht.2)
  have l : d ≤ t := min_le_left _ _
  have r : d ≤ 1-t := min_le_right _ _
  have bounds (z : ℂ) (hz : ‖z-t‖ ≤ d/2) :
      z ≠ 0 ∧ 1-z ≠ 0 ∧ ‖F z‖ ≤ exp (-(512/d)) := by
    obtain ⟨a,u⟩ := geo ht.1 (hz.trans (by linarith : d/2 ≤ t/2))
    obtain ⟨b,v⟩ := geo (z := 1-z) (sub_pos.mpr ht.2) (by
      rw [Complex.ofReal_sub,Complex.ofReal_one,show 1-z-(1-t) = -(z-t) by ring,norm_neg]
      exact hz.trans (by linarith))
    refine ⟨a,b,?_⟩
    simp only [F,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,
      Complex.re_ofNat,Complex.im_ofNat,neg_zero,zero_mul,sub_zero,Complex.add_re,exp_le_exp]
    have h : 1/(8*d) ≤ z⁻¹.re + (1-z)⁻¹.re := by
      apply le_trans _ (add_le_add u v)
      rcases min_choice t (1-t) with h|h
      · rw [show d = t from h]; exact le_add_of_nonneg_right (by have := sub_pos.mpr ht.2; positivity)
      · rw [show d = 1-t from h]; exact le_add_of_nonneg_left (by have := ht.1; positivity)
    rw [show (512:ℝ)/d = 4096*(1/(8*d)) by ring]
    linarith
  have hf : DifferentiableOn ℂ F (closure (ball (t:ℂ) (d/2))) := by
    intro z hz
    have m := closure_ball_subset_closedBall hz
    rw [mem_closedBall,dist_eq_norm] at m
    have h := bounds z m
    simpa using (analytic h.1 h.2.1 0).differentiableAt.differentiableWithinAt
      (s := closure (ball (t:ℂ) (d/2)))
  rw [restrict n t ht]
  apply (Complex.abs_re_le_norm _).trans
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by positivity) hf.diffContOnCl (fun z hz =>
      (bounds z (by rw [mem_sphere,dist_eq_norm] at hz; exact hz.le)).2.2)).trans
  apply le_trans _ (budget n)
  have h := pow_div_factorial_le_exp (512/d) (by positivity) n
  rw [exp_neg,div_pow]
  rw [div_pow,show (512:ℝ) = 256*2 by norm_num,mul_pow] at h
  field_simp at h ⊢
  convert h using 1
  ring_nf

theorem valid {s : ℝ} (hs : 0 ≤ s) : Seed (seed s) s := by
  refine ⟨⟨?_,?_⟩,hs,?_⟩
  · intro n t
    simpa [seed,Function.comp_def,show seed s n = fun t => iteratedDeriv n bump (t-s) from rfl] using (regular n (t-s)).comp t ((hasDerivAt_id' t).sub_const s)
  · intro n t ht
    exact outside n (t-s) (by simp only [mem_Ioo] at *; grind)
  intro n t
  by_cases ht : t-s ∈ Ioo (0:ℝ) 1
  · exact cap n (t-s) ht
  simp only [seed,outside n _ ht,abs_zero]
  exact le_trans (by positivity) (budget n)

end
end APulso.Erase
