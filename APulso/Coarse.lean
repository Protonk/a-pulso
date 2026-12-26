import APulso.Distance
import APulso.LateKick

/-! At quadratic tolerance one constant estimates the final switch-off
value after any single edit to a return. The message, the public record,
the kick and the cut can all be ignored. -/

namespace APulso.Modes
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section

variable {T r ε : ℝ}

private theorem fresh_upper (cs : List Instruction) (a : State) : APulso.fresh cs a ≤ 1 := by
  induction cs generalizing a with
  | nil => rw [fresh_nil]; exact G_le_one _
  | cons c cs ih =>
    cases c with
    | kick d => rw [fresh_kick]; exact ih _
    | coast t =>
      by_cases h : t ∈ (flowPrefix a).attained
      · rw [fresh_coast_of_live _ _ h]; exact ih _
      · rw [fresh_coast_of_dead _ _ h]; exact zero_le_one

theorem Returns.reading_floor (w : Returns T) : 1/4 ≤ w.val.reading := by
  unfold History.reading
  linarith only [(abs_le.mp w.val.bound).1, w.val.cost_le_kickMass, w.property.2.1, still_G]

/-- The return budget bounds the amplification by four. Thus the
edited value lies between 1 − 32 r² and 1, uniformly in the cut. -/
theorem coarse_answer (hr : 0 < r) (small : r ≤ 1/24)
    (w : Returns T) (d : Ball r) (i : ℕ) :
    |1 - 16*r^2 - APulso.fresh (w.val.edited d.val i) still| ≤ 16*r^2 := by
  have pos : 0 < w.val.reading := lt_of_lt_of_le (by norm_num) w.reading_floor
  have room : 3 * minusOne d.val.val < w.val.reading := by
    linarith only [d.property, small, w.reading_floor]
  have ratio : minusOne d.val.val / w.val.reading ≤ 4*r := by
    rw [div_le_iff₀ pos]
    linarith only [d.property, mul_le_mul_of_nonneg_left w.reading_floor hr.le]
  have bound := w.val.quadratic_edit still_val d.val i room
  have sq := pow_le_pow_left₀ (div_nonneg (minusOne_nonneg _) pos.le) ratio 2
  rw [abs_le]
  constructor
  · linarith only [fresh_upper (w.val.edited d.val i) still]
  · linarith only [bound, sq]

/-- Both the kick and the cut may be announced after erasure. -/
theorem coarse_memory (T : ℝ) (hr : 0 < r) (small : r ≤ 1/24) :
    ApproxWithBits (fun w : Returns T => publicRecord w.val)
      (fun w (q : Ball r × ℕ) => APulso.fresh (w.val.edited q.1.val q.2) still)
      (16*r^2) 0 :=
  ⟨fun _ _ => false, fun _ _ _ => 1 - 16*r^2, fun w q => coarse_answer hr small w q.1 q.2⟩

/-- In particular this applies just after the second scheduled kick. -/
theorem coarse_fixed (T : ℝ) (hr : 0 < r) (small : r ≤ 1/24) (he : 16*r^2 ≤ ε) :
    ApproxWithBits (fun w : Returns T => publicRecord w.val)
      (fun w (d : Ball r) => APulso.fresh (w.val.edited d.val 3) still) ε 0 :=
  ⟨fun _ _ => false, fun _ _ _ => 1 - 16*r^2,
    fun w d => (coarse_answer hr small w d 3).trans he⟩

end
end APulso.Modes
