import APulso.TripBalance
import APulso.TripPhase
import APulso.TripPlayback
import APulso.TripRates

/-! A strict signed comparison with the unedited recording, without a
smallness condition on either input or a terminal date fixed in advance. -/

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set Filter Real
open scoped Topology
noncomputable section

variable {A ε t : ℝ}

def live (A ε t : ℝ) := PeriodicIVP.flow.value (initial A ε) t

private theorem discount (t : ℝ) : exp (2*t) * exp (-t)^2 = 1 := by
  rw [sq,← exp_add,← exp_add,show 2*t+(-t + -t) = 0 by ring,exp_zero]

theorem envelope (A ε : ℝ) (ht : 0 ≤ t) :
    -3/2 * (a (live A ε t).val)^2 + 17/13 * (c (live A ε t).val)^2 ≤ balance (live A ε t) ∧
    balance (live A ε t) ≤ -3/2 * (ε * exp (-t))^2 := by
  have hp := initial_planar A ε
  have d := attained hp ht
  refine ⟨spectrum _ (hp.coast d t ⟨ht,le_rfl⟩)
    (EvenY.propagates _ (initial_even A ε) ht d.2) (kick_real A ε ht d.2),?_⟩
  have bound := weighted_anti hp (initial_even A ε) le_rfl ht
  rw [weighted_start,weighted] at bound
  apply le_of_mul_le_mul_left _ (exp_pos (2*t))
  unfold live
  linarith only [bound,congrArg (fun x : ℝ => x * ε^2) (discount t)]

theorem signed (A : ℝ) (he : ε ≠ 0) (ht : 0 ≤ t) :
    0 < ε * a (live A ε t).val := by
  have d := attained (initial_planar A ε) ht
  have cont := (read_cont _ ht d.2).1.const_mul ε
  by_contra! h
  have init : 0 ≤ ε * a (live A ε 0).val := by
    rw [live,PeriodicIVP.flow.initial,a_initial]
    exact mul_self_nonneg _
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc' ht cont (show 0 ∈ Icc _ _ from ⟨h,init⟩)
  have zero : a (live A ε r).val = 0 := (mul_eq_zero.mp e).resolve_left he
  obtain ⟨lo,hi⟩ := envelope A ε hr.1
  rw [zero] at lo
  have pos := sq_pos_of_ne_zero (mul_ne_zero he (exp_pos (-r)).ne')
  nlinarith [sq_nonneg (c (live A ε r).val)]

theorem comparison (A : ℝ) (he : 0 < ε) (ht : 0 ≤ t) :
    ε * exp (-t) ≤ a (live A ε t).val ∧
    |c (live A ε t).val| ≤ 11/10 * a (live A ε t).val := by
  obtain ⟨lo,hi⟩ := envelope A ε ht
  have pos := pos_of_mul_pos_right (signed A he.ne' ht) he.le
  constructor
  · apply le_of_sq_le_sq _ pos.le
    linarith only [lo,hi,sq_nonneg (c (live A ε t).val)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [lo,hi,sq_nonneg (a (live A ε t).val),sq_nonneg (ε * exp (-t))]

theorem outlasts (hA : A ≠ 0) (he : ε ≠ 0) (ht : 0 < t) :
    let Y := PeriodicIVP.flow.value (Wave.cosine kick ε) t
    0 < ε * a (live A ε t).val ∧ |a Y.val| < |a (live A ε t).val| := by
  intro Y
  refine ⟨signed A he ht.le,?_⟩
  have strict := paid hA he ht
  have lo := (envelope A ε ht.le).1
  change exp (2*t) * balance (live A ε t) < _ at strict
  have heat : a Y.val = ε * exp (-t) := (playback A ε ht.le).2.2
  rw [heat, ← sq_lt_sq]
  apply lt_of_mul_lt_mul_left _ (exp_pos (2*t)).le
  linarith only [strict,mul_le_mul_of_nonneg_left lo (exp_pos (2*t)).le,
    congrArg (fun x : ℝ => x * ε^2) (discount t),
    mul_nonneg (exp_pos (2*t)).le (sq_nonneg (c (live A ε t).val))]

end
end APulso.Trip
