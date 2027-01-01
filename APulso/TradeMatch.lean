import APulso.TradeSum

/-! For each outsider keep the smaller of two normalized payments.
A payment can fit the row's own loss or require a relay. Pair like
parts first, then pair any compatible remainders. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Finset
noncomputable section

variable {u g : ℝ → State} {s T d e : ℝ} {F : Finset Lattice}
    (I : Trade u s T F d) (J : Trade u s T F e)

def credit (p : Lattice) := min (I.paid p) (J.paid p)

def overlap := ∑' p, I.credit J p

theorem credit_nn (p : Lattice) : 0 ≤ I.credit J p :=
  le_min (I.paid_nn p) (J.paid_nn p)

theorem credit_summable (run : Run u g s T) : Summable (I.credit J) :=
  Summable.of_nonneg_of_le (I.credit_nn J) (fun _ => min_le_left ..) (I.paid_summable run)

/-- Pair the unused loss in I with the unused relay in J. -/
def mixed (p : Lattice) :=
  min (max (I.loss p - J.loss p) 0) (max (J.relay p - I.relay p) 0)

theorem mixed_nn (p : Lattice) : 0 ≤ I.mixed J p :=
  le_min (le_max_right ..) (le_max_right ..)

/-- A pair of unlike parts cannot earn credit in both directions. -/
theorem mixed_one_way (p : Lattice) : I.mixed J p = 0 ∨ J.mixed I p = 0 := by
  rcases le_total (I.loss p) (J.loss p) with h|h
  · left
    exact le_antisymm ((min_le_left ..).trans (max_le (sub_nonpos.mpr h) le_rfl)) (I.mixed_nn J p)
  · right
    exact le_antisymm ((min_le_left ..).trans (max_le (sub_nonpos.mpr h) le_rfl)) (J.mixed_nn I p)

theorem loss_used (p : Lattice) :
    min (I.loss p) (J.loss p) + I.mixed J p ≤ I.loss p := by
  unfold mixed
  exact (add_le_add le_rfl (min_le_left ..)).trans (by
    rcases le_total (I.loss p) (J.loss p) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),add_sub_cancel])

theorem relay_used (p : Lattice) :
    min (I.relay p) (J.relay p) + J.mixed I p ≤ I.relay p := by
  unfold mixed
  exact (add_le_add le_rfl (min_le_right ..)).trans (by
    rcases le_total (I.relay p) (J.relay p) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),add_sub_cancel])

private theorem mixed_split {a b c d : ℝ} (ac : c ≤ a) :
    min (a+b) (c+d) = min a c + min b d +
      min (max (a-c) 0) (max (d-b) 0) + min (max (c-a) 0) (max (b-d) 0) := by
  rw [min_eq_right ac,max_eq_left (sub_nonneg.mpr ac),max_eq_right (sub_nonpos.mpr ac),
    min_eq_left (le_max_right (b-d) 0),add_zero]
  rcases le_total d b with h|h
  · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),min_eq_right (sub_nonneg.mpr ac),
      add_zero,min_eq_right (add_le_add ac h)]
  rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
  rcases le_total (a+b) (c+d) with ha|ha
  · rw [min_eq_left ha,min_eq_left (show a-c ≤ d-b by linarith)]
    ring
  rw [min_eq_right ha,min_eq_right (show d-b ≤ a-c by linarith)]
  ring

theorem credit_split (run : Run u g s T) (p : Lattice) :
    I.credit J p = min (I.loss p) (J.loss p) + min (I.relay p) (J.relay p) +
      I.mixed J p + J.mixed I p := by
  rw [credit,← I.split run p,← J.split run p]
  rcases le_total (J.loss p) (I.loss p) with h|h
  · exact mixed_split h
  rw [min_comm, mixed_split h, min_comm (J.loss p), min_comm (J.relay p),add_right_comm]
  rfl

open Classical in
/-- Given a proposed set of earlier partners, measure the positive
work left on the other side and the later work done by this set. -/
def error (L : Set Lattice) (p : Lattice) := if p ∈ L then J.paid p else I.paid p

def earlier := {p : Lattice | J.paid p < I.paid p}

theorem earlier_error (p : Lattice) : I.error J (I.earlier J) p = I.credit J p := by
  classical
  by_cases h : p ∈ I.earlier J
  · rw [error,if_pos h,credit,min_eq_right (le_of_lt (show J.paid p < I.paid p from h))]
  rw [error,if_neg h,credit,min_eq_left (le_of_not_gt (show ¬ J.paid p < I.paid p from h))]

theorem error_summable (run : Run u g s T) (L : Set Lattice) :
    Summable (I.error J L) := by
  classical
  apply Summable.of_nonneg_of_le _ _ ((I.paid_summable run).add (J.paid_summable run))
  · intro p
    unfold error
    split
    · exact J.paid_nn p
    · exact I.paid_nn p
  · intro p
    simp only [error]
    split
    · exact le_add_of_nonneg_left (I.paid_nn p)
    · exact le_add_of_nonneg_right (J.paid_nn p)

/-- An exact minimum over all fixed divisions of the outsiders. -/
theorem least_error (run : Run u g s T) :
    IsLeast (Set.range fun L : Set Lattice => ∑' p, I.error J L p) (I.overlap J) := by
  classical
  refine ⟨⟨I.earlier J,tsum_congr (I.earlier_error J)⟩,?_⟩
  rintro _ ⟨L,rfl⟩
  refine (I.credit_summable J run).tsum_le_tsum ?_ (I.error_summable J run L)
  intro p
  unfold error credit
  split
  · exact min_le_right ..
  · exact min_le_left ..

end
end APulso.CutFlow.Trade
