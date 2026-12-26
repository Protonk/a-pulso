import APulso.Intrinsic
import APulso.Observations
import APulso.PlanarReading
import APulso.Profiles
import APulso.Signal

/-! Original scalar histories can agree through a return to rest and
give strictly different fresh G after a prescribed retrospective kick. -/

namespace APulso.Nine
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set
noncomputable section

variable {a a' : ℝ → ℝ} {s H ε b : ℝ}

/-- Both forced runs and both edited continuations are attained.
The comparison uses only the *fresh* readings of the edited endpoints.
The default witness detects the signed test at H. A different witness
can record an earlier detection followed by exact cancellation. -/
structure Separation (a g : ℝ → ℝ) (s H ε : ℝ)
    (witness : (ℝ → State) → Prop := fun v => 0 < test (v H) / ε) : Prop where
  start : (ux a 0).val = 0 ∧ (uy a 0).val = 0
  finish : (ux a H).val = 0 ∧ (uy a H).val = 0
  continuous_x : Continuous (fun t => hilbert5 (ux g t))
  continuous_y : Continuous (fun t => hilbert5 (uy g t))
  original_x : Arc (ux a) (fun t => (ux g t).val) 0 H
  original_y : Arc (uy a) (fun t => (uy g t).val) 0 H
  price : ∀ t, minusOne (ux g t).val = minusOne (uy g t).val
  action : ∀ t, arcAction (ux a) t = arcAction (uy a) t
  reading : ∀ t, observable (ux a t) = observable (uy a t)
  replay : ∃ v w : ℝ → State,
    v s = addKick (ux a s) (kick ε) ∧ Arc v (fun t => (ux g t).val) s H ∧
    w s = addKick (uy a s) (kick ε) ∧ Arc w (fun t => (uy g t).val) s H ∧
    (∀ t ∈ Icc s H, Vertical ((v t).val - (carrier ε s t).val)) ∧
    w = (fun t => addKick (uy a t) (carrier ε s t)) ∧
    w H = carrier ε s H ∧ witness v ∧ test (w H) = 0 ∧
    0 < observable (v H) ∧ observable (v H) < observable (w H) ∧
    observable (w H) = Real.exp (-(speed ε s H)^2 / 2)

theorem rest {t : ℝ} (ht : a t = 0) :
    (ux a t).val = 0 ∧ (uy a t).val = 0 := by
  simp only [ux, uy, ht, Wave.cosine_scaled xMode 0, Wave.cosine_scaled yMode 0, zero_smul,
    and_self]

/-- Any evidence of a surviving vertical difference gives strict order.
The proof can also retain information about the path to the endpoint. -/
theorem rotate_of_witness {witness : (ℝ → State) → Prop}
    (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a')
    (h0 : a 0 = 0) (hH : a H = 0) (hs : 0 ≤ s) (st : s < H)
    (small : 3 * |ε| < arcWeight (ux a) s H)
    (detect : ∀ v : ℝ → State, Arc v (fun t => (ux (a'+a) t).val) s H →
      v s = addKick (ux a s) (kick ε) → witness v ∧ v H ≠ carrier ε s H) :
    Separation a (a'+a) s H ε witness := by
  have x := x_arc a a' da 0 H
  have cx := x_force a a' da ca'
  refine ⟨rest h0, rest hH, cx, y_force a a' da ca', x, y_arc a a' da 0 H,
    ?_, same_action a 0, same_G a, ?_⟩
  · intro t
    rw [ux, uy, Wave.cosine_size, Wave.cosine_size, xLength, yLength, xNorm, yNorm]
  obtain ⟨v,jump,hv⟩ := x.replay cx.continuousOn ⟨hs,st.le⟩ (kick ε)
    (by rwa [kick_size])
  let w t := addKick (uy a t) (carrier ε s t)
  have finish : w H = carrier ε s H := by
    apply Subtype.ext
    change (uy a H).val + _ = _
    rw [(rest hH).2, zero_add]
  have base := x.restrict hs le_rfl
  obtain ⟨signal, distinct⟩ := detect v hv jump
  have vertical := vertical_replay hv jump
  refine ⟨v,w,jump,hv,by unfold w; rw [carrier_start],
    parallel a a' da ε s H (carrier_arc ε s H), vertical, rfl, finish, signal, ?_, ?_, ?_, ?_⟩
  · rw [finish]; exact test_kick _
  · have gap := base.weighted_observable_gap hv st.le
    rw [jump, show (addKick (ux a s) (kick ε)).val - (ux a s).val = (kick ε).val from
      add_sub_cancel_left _ _, kick_size, observable_at_zero _ (rest hH).1] at gap
    have loss := mul_le_mul_of_nonneg_left (neg_le_abs (observable (v H) - 1))
      (arcWeight_pos (ux a) s H).le
    exact pos_of_mul_pos_right (by linarith only [gap, loss, small])
      (arcWeight_pos (ux a) s H).le
  · rw [finish, carrier]
    apply observable_lt_of_planar (by rw [kick_G]; exact Real.exp_pos _)
      (kick_plane _) (kick_flat _) (vertical H (right_mem_Icc.mpr st.le))
    exact distinct
  · rw [finish]; exact kick_G _

private theorem rotate_of_test (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a')
    (h0 : a 0 = 0) (hH : a H = 0) (hs : 0 ≤ s) (st : s < H)
    (small : 3 * |ε| < arcWeight (ux a) s H)
    (detect : ∀ v : ℝ → State, Arc v (fun t => (ux (a'+a) t).val) s H →
      v s = addKick (ux a s) (kick ε) → 0 < test (v H) / ε) :
    Separation a (a'+a) s H ε := by
  apply rotate_of_witness da ca' h0 hH hs st small
  intro v hv jump
  have signal := detect v hv jump
  refine ⟨signal, ?_⟩
  intro eq
  rw [eq,carrier,test_kick,zero_div] at signal
  exact (lt_irrefl _ signal)

/-- A positive part anywhere on a short nonnegative suffix suffices.
The suffix discount certifies existence and positivity of the edited reading. -/
theorem rotate (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a')
    (h0 : a 0 = 0) (hH : a H = 0) (hs : 0 ≤ s) (st : s < H) (short : H-s ≤ 1/2)
    (pos : ∀ x ∈ Icc s H, 0 ≤ a x) (hit : ∃ x ∈ Icc s H, 0 < a x)
    (ne : ε ≠ 0) (small : 3 * |ε| < arcWeight (ux a) s H) :
    Separation a (a'+a) s H ε := by
  apply rotate_of_test da ca' h0 hH hs st small
  intro v hv jump
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun t => (da t).continuousAt
  have limit : |ε| ≤ 1/3 := by linarith only [small, arcWeight_le_one (ux a) st.le]
  exact (mul_pos (by norm_num : (0:ℝ) < 2/15) (input_pos st ca pos hit)).trans
    (test_signal (x_arc a a' da s H) hv jump ne st short limit ca pos hit)

/-- A signed profile works whenever the direct response beats feedback. -/
theorem rotate_signed (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a')
    (h0 : a 0 = 0) (hH : a H = 0) (hs : 0 ≤ s) (st : s < H)
    (ne : ε ≠ 0) (small : 3 * |ε| < arcWeight (ux a) s H) (short : |ε| * (H-s) < 1)
    (gain : feedbackCost a ε s H < DrivenRows.response 2 s H (input a s)) :
    Separation a (a'+a) s H ε := by
  apply rotate_of_test da ca' h0 hH hs st small
  intro v hv jump
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun t => (da t).continuousAt
  have err := test_accuracy (x_arc a a' da s H) hv jump ne st.le short ca
  linarith only [(abs_le.mp err).1, gain]

/-- The proposed sine-squared excursion, for either sign of the intervention. -/
theorem pulse_separation (ne : ε ≠ 0) (small : 3 * |ε| < Real.exp (-(3/16))) :
    Separation pulse (pulse'+pulse) (1/2) 1 ε :=
  rotate pulse_deriv pulse_cont pulse_zero pulse_one (by norm_num) (by norm_num)
    (by norm_num) pulse_nonneg pulse_pos ne (by rwa [x_pulse_weight])

/-- On a returning unit-frequency wave, an integrated force budget
pays for the kick at any clock on the excursion. -/
theorem discount_of_budget (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a')
    (h0 : a 0 = 0) (hH : a H = 0) (hs : s ∈ Icc 0 H)
    (budget : 3 * ((∫ t in (0:ℝ)..H, |(a'+a) t|) + |ε|) < 1) :
    3 * |ε| < arcWeight (ux a) s H := by
  have x := x_arc a a' da 0 H
  have cont := x_force a a' da ca'
  obtain ⟨m,hm,h⟩ := exists_between budget
  have reserve := x.reserve_of_budget (r := |ε|) (m := 1-m) (hs.1.trans hs.2) cont.continuousOn
    (by rw [observable_at_zero _ (rest h0).1]
        simp only [ux,Wave.cosine_size,xLength,xNorm,inv_one,one_mul,mul_one]
        linarith only [hm])
  rw [observable_at_zero _ (rest hH).1, mul_one] at reserve
  exact lt_of_lt_of_le (by linarith only [reserve,h]) (x.weight_suffix hs)

/-- Both originals also vanish at the kick, and their forces have
zero total signed impulse. See loop_half and x_loop_impulse, y_loop_impulse. -/
theorem loop_separation (hb : 0 < b) (small : b ≤ 1/32) (ne : ε ≠ 0) (he : |ε| ≤ 1/32) :
    Separation (loop b) (loop' b + loop b) (1/2) 1 ε := by
  apply rotate (loop_deriv b) (loop_cont b) (loop_zero b) (loop_one b) (by norm_num)
    (by norm_num) (by norm_num) (loop_nonneg hb) (loop_pos hb) ne
  apply discount_of_budget (loop_deriv b) (loop_cont b) (loop_zero b) (loop_one b)
    (by constructor <;> norm_num)
  simpa only [ux,Wave.cosine_size,xLength,xNorm,inv_one,one_mul,mul_one] using
    x_loop_budget hb small he

end
end APulso.Nine
