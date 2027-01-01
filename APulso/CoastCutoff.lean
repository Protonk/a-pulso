import APulso.CoastReplay
import APulso.PeriodicBreakdown
import APulso.VerticalReading

/-! A missed horizon determines the unforced lifetime from an earlier
date if the prescribed force was already off throughout the intervening
interval. Nothing here takes the force off in an active part of a run. -/

namespace APulso.TerminalRows
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open TerminalJoin Set

variable {u g : ℝ → State} {s r T : ℝ}

/-- The constant test is positive at r. The fresh reading vanishes,
and the unforced lifetime from that state is exactly T - r. -/
theorem Run.quiet_tail (run : Run u g s T) (miss : ¬ Joins u g s T)
    (hr : r ∈ Ico s T) (off : ∀ t ∈ Ico r T, (g t).val = 0) :
    0 < forcedValue g s r (fun _ => 1) (u s) ∧ observable (u r) = 0 ∧
    PeriodicIVP.flow.limit (u r) = some (T-r) := by
  have live (t) (ht : t ∈ Ico r T) :
      t-r ∈ (flowPrefix (u r)).attained ∧ PeriodicIVP.flow.value (u r) (t-r) = u t :=
    ((run.arc t ⟨hr.1.trans ht.1,ht.2⟩).restrict hr.1 le_rfl).identify_coast ht.1
      (fun x hx => off x ⟨hx.1,hx.2.trans ht.2⟩)
  have stop : T-r ∉ (flowPrefix (u r)).attained := by
    intro endpt
    obtain ⟨B,cap⟩ := isCompact_Icc.bddAbove_image (Arc.of_coast endpt).regular.norm
    apply miss
    apply Cofinal.joins _ run.lt run.force run.arc
    refine ⟨B,fun y hy => ?_⟩
    obtain ⟨t,lo,hi⟩ := exists_between (max_lt hr.2 hy)
    obtain ⟨rt,yt⟩ := max_lt_iff.mp lo
    refine ⟨t,⟨hr.1.trans rt.le,hi⟩,yt,?_⟩
    rw [← (live t ⟨rt.le,hi⟩).2]
    exact cap (mem_image_of_mem _ ⟨sub_nonneg.mpr rt.le,sub_le_sub_right hi.le r⟩)
  have limit : PeriodicIVP.flow.limit (u r) = some (T-r) := by
    have pos := sub_pos.mpr hr.2
    cases h : PeriodicIVP.flow.limit (u r) with
    | none => exact False.elim (stop ⟨pos.le,by simp [before,h]⟩)
    | some m =>
      have mp := PeriodicIVP.flow.positive _ m h
      refine congrArg some (le_antisymm (le_of_not_gt fun lt =>
        stop ⟨pos.le,by simp [before,h,lt]⟩) (le_of_not_gt fun lt => ?_))
      have e := (live (m+r) ⟨by linarith,by linarith⟩).1.2 m h
      linarith
  exact ⟨(forcedValue_pos_iff hr.1).mpr ⟨u,rfl,run.arc r hr⟩,
    (observable_zero_iff_breakdown _).mpr ⟨_,limit⟩,limit⟩

end APulso.TerminalRows
