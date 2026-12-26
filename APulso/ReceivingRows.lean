import APulso.ReturnLimit
import APulso.ReturnProfile
import APulso.RowLinearity

/-! A fixed background can erase the direct response and still separate
the two fresh readings. Two such backgrounds give independent responses
in the receiving rows. -/

namespace APulso.Nine
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Set Filter DrivenRows
open scoped Topology
noncomputable section

variable {a a' b g : ℝ → ℝ} {s H ε : ℝ}

theorem row_rest (ha : a H = 0) (i : ℤ) : row (ux a H) i = 0 := by
  simp [x_row,ha]

theorem row_carrier (ε s H : ℝ) (i : ℤ) : row (carrier ε s H) i = 0 := by
  simp [row,carrier,kick_flat]

/-- A strictly positive time integral suffices even if the direct
response is zero at switch-off. The profile is fixed before the kick. -/
theorem rotate_of_integral (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a')
    (h0 : a 0 = 0) (hH : a H = 0) (hs : 0 ≤ s) (st : s < H)
    (pos : 0 < ∫ t in s..H, response 2 s t (input a s)) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), Separation a (a'+a) s H ε (fun v => (row (v H) 0).re < 0) := by
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun t => (da t).continuousAt
  have lim := (feedbackCost_tendsto a s H).const_mul (H-s)
  rw [mul_zero] at lim
  filter_upwards [small_discount a s H, small_feedback s H, lim.eventually_lt_const pos]
    with ε small he gain
  apply rotate_of_witness da ca' h0 hH hs st small
  intro v hv jump
  have err := return_accuracy (x_arc a a' da s H) hv jump he.1 st.le he.2 ca
  rw [row_rest hH,sub_zero,mul_assoc] at err
  have low := mul_lt_mul_of_pos_left gain (Real.exp_pos (-(H-s)))
  have sign : 0 < -(row (v H) 0).re / ε^2 := by linarith only [(abs_le.mp err).1,low]
  rw [lt_div_iff₀ (sq_pos_of_ne_zero he.1),zero_mul,neg_pos] at sign
  refine ⟨sign,fun eq => ?_⟩
  rw [eq,row_carrier,Complex.zero_re] at sign
  exact (lt_irrefl _ sign)

/-- This single excursion works for all sufficiently small nonzero kicks
of either sign. Its direct response is exactly zero at the horizon. -/
theorem returnPulse_separation {c : ℝ} (hc : 0 < c) :
    response 2 (1/2) 1 (input (returnPulse c) (1/2)) = 0 ∧
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), Separation (returnPulse c) (returnPulse' c + returnPulse c)
      (1/2) 1 ε (fun v => (row (v 1) 0).re < 0) := by
  exact ⟨returnPulse_cancel c, rotate_of_integral (returnPulse_deriv c) (returnPulse_cont c)
    (returnPulse_prefix c (by norm_num)).1 (returnPulse_end c).1 (by norm_num) (by norm_num)
    (returnPulse_pos hc)⟩

/-- With the same kick, every terminal vertical coefficient on this line
is linear in the original background, when both originals return to rest at H. -/
theorem combine_rows {u v w : ℝ → State} {p q : ℝ}
    (hu : RowSystem (change u a ε) a ε s H) (hv : RowSystem (change v b ε) b ε s H)
    (hw : RowSystem (change w (mix p q a b) ε) (mix p q a b) ε s H)
    (ha : a H = 0) (hb : b H = 0) (ne : ε ≠ 0)
    (st : s ≤ H) (small : |ε| * (H-s) < 1) (m : ℤ) :
    row (w H) m = p • row (u H) m + q • row (v H) m := by
  have eq := hw.unique (hu.combine hv p q) st small m
  have hm : mix p q a b H = 0 := by simp [mix,ha,hb]
  simp only [change, row_rest hm, row_rest ha, row_rest hb, sub_zero, Complex.real_smul,
    ← mul_div_assoc, ← add_div] at eq
  exact (div_left_inj' (show (ε:ℂ) ≠ 0 by exact_mod_cast ne)).mp eq

theorem combine_test {u v w : State} {p q : ℝ}
    (mixing : ∀ i, row w i = p • row u i + q • row v i) :
    test w = p * test u + q * test v := by
  simp [test,mixing,Complex.real_smul]
  ring

private theorem signs_at_rest {v : ℝ → ℝ → State}
    (base : Arc (ux a) (fun x => (ux g x).val) s H)
    (hv : ∀ᶠ ε in 𝓝[≠] (0:ℝ), Transverse a g s H ε (v ε))
    (st : s ≤ H) (ca : Continuous a) (endpt : a H = 0)
    (pos : 0 < ∫ t in s..H, response 2 s t (input a s))
    {σ : ℝ} (side : 0 < σ * (∫ t in s..H, Real.exp (4*(t-H)) * response 2 s t (input a s))) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), (row (v ε H) 0).re < 0 ∧ σ * (row (v ε H) 2).re < 0 := by
  have first := (return_limit base hv st ca).eventually_const_lt (mul_pos (Real.exp_pos _) pos)
  have second := (side_limit base hv st ca).const_mul σ
  rw [mul_left_comm σ] at second
  filter_upwards [first, second.eventually_const_lt (mul_pos (Real.exp_pos _) side),
    small_feedback s H] with ε h₀ h₂ he
  rw [row_rest endpt,sub_zero,lt_div_iff₀ (sq_pos_of_ne_zero he.1),zero_mul,neg_pos] at h₀
  rw [row_rest endpt,sub_zero,← mul_div_assoc,lt_div_iff₀ (sq_pos_of_ne_zero he.1),
    zero_mul,mul_left_comm] at h₂
  exact ⟨h₀,by linarith only [h₂]⟩

/-- Both receiving rows survive on each profile. The original row has
the same sign for both, while the second sideband has opposite signs. -/
theorem independent_rows :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), ∃ u v : ℝ → State,
      RowSystem (change u (returnPulse 1) ε) (returnPulse 1) ε (1/2) 1 ∧
      RowSystem (change v (returnPulse' 1) ε) (returnPulse' 1) ε (1/2) 1 ∧
      (row (u 1) 0).re < 0 ∧ (row (v 1) 0).re < 0 ∧
      0 < (row (u 1) 2).re ∧ (row (v 1) 2).re < 0 := by
  have hs : (0:ℝ) ≤ 1/2 := by norm_num
  have st : (1/2:ℝ) ≤ 1 := by norm_num
  obtain ⟨u,hu⟩ := small_transverse (returnPulse_deriv 1) (returnPulse_cont 1) hs st
  obtain ⟨v,hv⟩ := small_transverse (returnPulse'_deriv 1) (returnPulse'_cont 1) hs st
  have x := x_arc _ _ (returnPulse_deriv 1) (1/2) 1
  have y := x_arc _ _ (returnPulse'_deriv 1) (1/2) 1
  have ca := continuous_iff_continuousAt.mpr fun t => (returnPulse_deriv 1 t).continuousAt
  have l := signs_at_rest x hu st ca (returnPulse_end 1).1 (returnPulse_pos one_pos)
    (σ := -1) (by rw [neg_one_mul,neg_pos]; exact returnPulse_weighted_neg one_pos)
  have r := signs_at_rest y hv st (returnPulse_cont 1) (returnPulse'_end 1).1
    (returnPulse'_pos one_pos) (σ := 1) (by rw [one_mul]; exact returnPulse'_weighted_pos one_pos)
  filter_upwards [hu,hv,l,r,small_feedback (1/2) 1] with ε a b p q he
  exact ⟨u ε,v ε,change_system x a.path a.jump he.1,change_system y b.path b.jump he.1,
    p.1,q.1,by simpa using p.2,by simpa using q.2⟩

end
end APulso.Nine
