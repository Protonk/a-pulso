import APulso.Intervals
import APulso.Transport
import APulso.MixedHistory
import APulso.Regularizing

/-! Two ways to carry an extra kick through the same short stretch
of history. The original kick can evolve on its own. The resulting
regularized kick can instead be held fixed. The independent action
enters as a multiplier common to all subsequent tests. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Real
noncomputable section

variable {a b d : State} {ξ Δ s : ℝ}

/-- Action allowance at one scale. -/
def windowLimit (ξ : ℝ) := min (ξ^2) ξ

/-- The choice depends only on the proposed kick and the two tolerances. -/
structure Delay (d : State) (Δ ξ s : ℝ) : Prop where
  pos : 0 < s
  short : s ≤ Δ
  live : s ∈ (flowPrefix d).attained
  first : s * plusOne (PeriodicIVP.flow.value d s).val ≤ ξ
  square : s * wiener (PeriodicIVP.flow.value d s).val ^ 2 ≤ ξ

namespace History

theorem slide (w : History a b) (d : State) (cs : List Instruction) :
    |payoff (w.events ++ cs) (addKick a d) - w.weight * payoff cs (addKick b d)| ≤
    (3*plusOne d.val + 5*wiener d.val ^ 2) * w.elapsed + 5/2 * w.action := by
  induction w generalizing cs with
  | start => simp [events, weight, elapsed, action]
  | @kick u w e ih =>
    have swap : addKick (addKick u d) e = addKick (addKick u e) d :=
      Subtype.ext (add_right_comm _ _ _)
    simpa only [events, List.append_assoc, List.singleton_append, elapsed, weight_kick,
      action, payoff_kick, swap] using ih (.kick e :: cs)
  | @coast u w t ht ih =>
    rw [events, List.append_assoc, List.singleton_append, elapsed, action, weight_coast, mul_assoc]
    apply (abs_sub_le _ (w.weight * payoff (.coast t :: cs) (addKick u d)) _).trans
    have h := commute_coast u d cs ht
    rw [payoff_kick, payoff_coast_of_live _ _ ht, payoff_kick] at h
    rw [← mul_sub, abs_mul, abs_of_pos w.weight_pos]
    exact (add_le_add (ih _) ((mul_le_of_le_one_left (abs_nonneg _) w.weight_le_one).trans h)).trans
      (le_of_eq (by ring))

/-- Small action on the original path alone controls the cross interaction.
The independent probe can spend its whole small-data action here. -/
theorem mix_window (w : History a b) (cs : List Instruction) (hx : 0 < ξ)
    (small : minusOne d.val ≤ 1/3) (live : w.elapsed ∈ (flowPrefix d).attained)
    (low : w.action ≤ windowLimit ξ) :
    |payoff (w.events ++ cs) (addKick a d) -
      w.weight * exp (-flowAction d w.elapsed) *
        payoff cs (addKick b (PeriodicIVP.flow.value d w.elapsed))| ≤ 6*ξ := by
  have init : minusOne (PeriodicIVP.flow.value d 0).val < 1 := by
    rw [PeriodicIVP.flow.initial]; linarith
  have cost := (small_tail d (b := 0) le_rfl w.elapsed_nonneg
    (by simpa using live.2) init).2
  simp only [zero_add, PeriodicIVP.flow.initial] at cost
  have one : flowAction d w.elapsed ≤ 1 := by unfold flowAction; linarith only [cost,small]
  apply (w.mixed d cs live (inv_pos.mpr hx)).trans
  have first : ξ⁻¹ * w.action ≤ ξ := (inv_mul_le_iff₀ hx).mpr
    (by rw [← sq]; exact low.trans (min_le_left _ _))
  rw [div_inv_eq_mul]
  linarith only [first, mul_le_of_le_one_left hx.le one]

/-- If there is time to complete the independent delay, replace the
kick at its original position. All suffix tests carry the same factor. -/
theorem delay_window (w : History a b) (cs : List Instruction) (hx : 0 < ξ)
    (small : minusOne d.val ≤ 1/3) (pick : Delay d Δ ξ s)
    (time : w.elapsed = s) (low : w.action ≤ windowLimit ξ) :
    |payoff (w.events ++ cs) (addKick a d) -
      exp (-flowAction d s) *
        payoff (w.events ++ cs) (addKick a (PeriodicIVP.flow.value d s))| ≤ 17*ξ := by
  subst s
  let e := PeriodicIVP.flow.value d w.elapsed
  let k := exp (-flowAction d w.elapsed)
  have h := w.slide e cs
  have l : w.action ≤ ξ := low.trans (min_le_right _ _)
  have up : |payoff (w.events ++ cs) (addKick a e) -
      w.weight * payoff cs (addKick b e)| ≤ 11 * ξ := by
    apply h.trans
    unfold e
    linarith only [pick.first,pick.square,l,hx]
  apply (abs_sub_le _ (w.weight * k * payoff cs (addKick b e)) _).trans
  apply (add_le_add (w.mix_window cs hx small pick.live low) _).trans (le_of_eq
    (show 6*ξ + 11*ξ = 17*ξ by ring))
  rw [mul_comm w.weight, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (exp_pos _), abs_sub_comm]
  exact (mul_le_of_le_one_left (abs_nonneg _) (discount_le_one pick.live)).trans up

end History
end
end APulso
