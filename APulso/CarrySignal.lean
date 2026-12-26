import APulso.CarryEstimate

/-! A single smallness condition works at every clock after the jump,
including clocks arbitrarily close to it. Both the response lower
bound and the error estimate contain the same integrated input. -/

namespace APulso.Feedback
open Toromi Toromi.SuccessorProcedure Toromi.GlobalControl Nine Set DrivenRows Filter
open scoped Topology
noncomputable section

variable {u : ℝ → State} {a : ℝ → ℝ} {s M H ε : ℝ}

private theorem small_half (st : s ≤ H)
    (small : |2*ε| * (H-s) < Real.exp (2*(s-H))/2) :
    |2*ε| * (H-s) < 1/2 := by
  have e : Real.exp (2*(s-H)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- A nonnegative profile with a positive hit has a response strictly
larger than the allowance for both transport and feedback. -/
theorem response_dominates (ca : Continuous a) (st : s < H)
    (pos : ∀ t ∈ Icc s H, 0 ≤ a t) (hit : ∃ t ∈ Icc s H, 0 < a t)
    (small : |2*ε| * (H-s) < Real.exp (2*(s-H))/2) :
    feedbackCost a (2*ε) s H < response 2 s H (input a s) := by
  have hp (x : ℝ) (hx : x ∈ Icc s H) : 0 ≤ input a s x := by
    have := pos x hx
    unfold input
    positivity
  have eq : (∫ x in s..H, |input a s x|) = ∫ x in s..H, input a s x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le st.le]
    exact fun x hx => abs_of_nonneg (hp x hx)
  have h := small_half st.le small
  have ratio : |2*ε| * (H-s) / (1 - |2*ε| * (H-s)) < Real.exp (2*(s-H)) := by
    rw [div_lt_iff₀ (by linarith)]
    linarith only [small,mul_le_mul_of_nonneg_left h.le (Real.exp_pos (2*(s-H))).le]
  rw [feedbackCost,eq,← mul_div_assoc,← div_mul_eq_mul_div]
  exact (mul_lt_mul_of_pos_right ratio (input_pos st ca pos hit)).trans_le
    (response_bounds st.le (by norm_num : 0 ≤ (2:ℝ)) (by unfold input; fun_prop) hp).1

theorem carry_positive
    (da : ∀ t, HasDerivAt a (drift (a t)) t)
    (hu : Evolves u s H) (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s < H) (pos : ∀ t ∈ Icc s H, 0 ≤ a t) (hit : ∃ t ∈ Icc s H, 0 < a t)
    (small : |2*ε| * (H-s) < Real.exp (2*(s-H))/2) :
    0 < test (u H) / ε := by
  have ca : Continuous a := continuous_iff_continuousAt.mpr (fun t => (da t).continuousAt)
  have e := carry_accuracy da hu jump ne st.le ((small_half st.le small).trans (by norm_num))
  linarith only [(abs_le.mp e).1, response_dominates ca st pos hit small]

theorem carry_negative
    (da : ∀ t, HasDerivAt a (drift (a t)) t)
    (hu : Evolves u s H) (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s < H) (neg : ∀ t ∈ Icc s H, a t ≤ 0) (hit : ∃ t ∈ Icc s H, a t < 0)
    (small : |2*ε| * (H-s) < Real.exp (2*(s-H))/2) :
    test (u H) / ε < 0 := by
  have ca : Continuous a := continuous_iff_continuousAt.mpr (fun t => (da t).continuousAt)
  have e := carry_accuracy da hu jump ne st.le ((small_half st.le small).trans (by norm_num))
  have dom := response_dominates ca.neg st (by simpa using neg) (by simpa using hit) small
  have eq : feedbackCost a (2*ε) s H < -response 2 s H (input a s) := by
    simpa [feedbackCost,response,input,neg_div,intervalIntegral.integral_neg] using dom
  linarith only [(abs_le.mp e).2, eq]

/-- A common signed kick gives opposite test signs for the two
branches. The bound depends only on the length of the observation
interval. No relation between the merger time and the end is needed. -/
theorem carry_sign (sm : s < M) (_sh : s < H) (ne : ε ≠ 0)
    (small : |2*ε| * (H-s) < Real.exp (2*(s-H))/2) :
    ∀ u v : ℝ → State, Evolves u s H → Evolves v s H →
      u s = addKick (ux (branch M) s) (kick ε) →
      v s = addKick (ux (-branch M) s) (kick ε) →
      ∀ t ∈ Ioc s H, 0 < test (u t) / ε ∧ test (v t) / ε < 0 := by
  intro u v hu hv ju jv t ht
  have short : |2*ε| * (t-s) < Real.exp (2*(s-t))/2 := by
    refine ((mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s) (abs_nonneg _)).trans_lt
      small).trans_le ?_
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.2])) (by norm_num)
  have hit : 0 < branch M s := pow_pos (lt_max_of_lt_right (sub_pos.mpr sm)) 2
  have hs : s ∈ Icc s t := left_mem_Icc.mpr ht.1.le
  exact ⟨carry_positive (branch_law M) (Arc.restrict hu le_rfl ht.2) ju ne ht.1
      (fun _ _ => sq_nonneg _) ⟨s,hs,hit⟩ short,
    carry_negative (neg_branch_law M) (Arc.restrict hv le_rfl ht.2) jv ne ht.1
      (fun _ _ => neg_nonpos.mpr (sq_nonneg _)) ⟨s,hs,neg_neg_of_pos hit⟩ short⟩

/-- One punctured neighborhood of zero works simultaneously for all
realizations of both branches and every observation in (s,H]. -/
theorem carry_separates (sm : s < M) (sh : s < H) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), ∀ u v : ℝ → State, Evolves u s H → Evolves v s H →
      u s = addKick (ux (branch M) s) (kick ε) →
      v s = addKick (ux (-branch M) s) (kick ε) →
      ∀ t ∈ Ioc s H, 0 < test (u t) / ε ∧ test (v t) / ε < 0 := by
  have c : Continuous (fun ε : ℝ => |2*ε| * (H-s)) := by fun_prop
  have small : ∀ᶠ ε in 𝓝[≠] (0:ℝ), |2*ε| * (H-s) < Real.exp (2*(s-H))/2 :=
    (c.continuousWithinAt (x := 0)).tendsto.eventually_lt_const (by simp; positivity)
  filter_upwards [self_mem_nhdsWithin,small] with ε ne h using carry_sign sm sh ne h

end
end APulso.Feedback
