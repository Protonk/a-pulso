import APulso.SpatialCoast
import APulso.CutOverlapRate

/-! Choose a date at each row in §§1.28.9 and 1.42.5.
Both applications use the same operation on a summable envelope.
Only the final example uses the common middle date in (146). -/

open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso APulso.CutFlow APulso.TerminalRows Set

variable {s T t r : ℝ}

example {a : State} (live : t ∈ (flowPrefix a).attained) (hT : T ∈ Ioc 0 t)
    {A : Lattice → ℝ} (ha : Summable A)
    (bound : ∀ y ∈ Icc 0 t, ∀ k, ‖(PeriodicIVP.flow.value a y).val k‖ ≤ A k)
    (small : Real.sqrt (2 * Real.exp 1 * T) * (Real.exp (1/4) * ∑' k, A k) ≤ 1/8)
    (date : Lattice → Icc 0 T) :
    let b := fun k => Real.exp (Real.sqrt (date k).val * length k) *
      ‖(PeriodicIVP.flow.value a (t - T + (date k).val)).val k‖
    Summable b ∧ (∑' k, b k) ≤ 2 * Real.exp (1/4) * ∑' k, A k :=
  (TimeContinuation.weighted_restart live hT ha bound small).select date

variable {u g : ℝ → State}

example (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Icc r T)
    (date : Lattice → Icc t T) :
    let error := fun p =>
      |gain u (date p).val T p - rowOverlap u r (date p).val T p|
    Summable error ∧ (∑' p, error p) ≤ (∑' p, lossSpeed u g s r T p) * (T-t) :=
  (workOverlap_uniform h hr ht).select date

-- A single t < T restores V(t) = D + 2A(t). The endpoint t = T
-- would set the work on the empty interval to zero even if D > 0.
example (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico r T) :
    |extra u r t T - (totalAbs u T t + TerminalMass.gap u g s T) / 2| ≤
      (∑' p, lossSpeed u g s r T p) * (T-t) := by
  have closed := Ico_subset_Icc_self ht
  rw [extra_eq_totalAbs_sub_overlap h hr closed, totalAbs_eq h ⟨hr.1.trans ht.1,ht.2⟩]
  convert score_sub_workOverlap_bound h hr closed using 2
  ring
