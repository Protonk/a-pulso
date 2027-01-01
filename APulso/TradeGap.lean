import APulso.TradeDivide

/-! Price the gap between all positive payments and the signed work
of a fixed list in units of the net import. Within this list, give
each supplier to the side on which its payment is larger. -/

namespace APulso.CutFlow.Trade
open Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows MeasureTheory Finset
open Set (Icc left_mem_Icc Ioc_subset_Icc_self)
noncomputable section

variable {u g : ℝ → State} {s T : ℝ} {F : Finset Lattice}
  (I : Trade u s T F 1) (J : Trade u s T F (-1))

/-- The same pointwise gap controls the normalized totals even when
some outsiders work against the direction of the trade. -/
theorem paid_gap (run : Run u g s T) {L : Finset Lattice} {c : ℝ}
    (cont : ContinuousOn (fun q => ∑' p, max (exteriorWork (u q) F 1 p) 0) (Icc I.a I.b))
    (h : ∀ q ∈ Icc I.a I.b, (∑' p, max (exteriorWork (u q) F 1 p) 0) <
      (∑ p ∈ L, exteriorWork (u q) F 1 p) + c * signedCut (u q) F 1) :
    (∑' p, I.paid p) < (∑ p ∈ L, I.net p) + c := by
  let P := fun q => ∑' p, max (exteriorWork (u q) F 1 p) 0
  have cap : (∑' p, I.paid p) ≤ (∫ q in I.a..I.b, P q) / I.total := by
    refine Real.tsum_le_of_sum_le I.paid_nn fun W => ?_
    have each (p) (_ : p ∈ W) :=
      ((I.continuous run p).sup (continuousOn_const (c := (0:ℝ)))).intervalIntegrable_of_Icc
        (μ := volume) I.span.le
    unfold paid read
    rw [← sum_div,← intervalIntegral.integral_finsetSum each]
    refine div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on I.span.le
      ((continuousOn_finsetSum W fun p _ => (I.continuous run p).sup
        continuousOn_const).intervalIntegrable_of_Icc I.span.le)
      (cont.intervalIntegrable_of_Icc I.span.le) ?_) I.pos.le
    intro q _
    have sm : Summable (fun p => max (exteriorWork (u q) F 1 p) 0) :=
      Summable.of_nonneg_of_le (fun _ => le_max_right ..)
        (fun _ => max_le (le_abs_self _) (abs_nonneg _)) (exterior_sum (u q) F 1).summable.abs
    exact sm.sum_le_tsum W fun _ _ => le_max_right ..
  have netCont := continuousOn_finsetSum L fun p _ => I.continuous run p
  have cut := (shares_continuous run I.start I.span.le I.stop F 1).1
  have strict := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    I.span cont (netCont.add (cut.const_mul c)) (fun q hq => (h q (Ioc_subset_Icc_self hq)).le)
    ⟨I.a,left_mem_Icc.mpr I.span.le,h I.a (left_mem_Icc.mpr I.span.le)⟩
  simp only [Pi.add_apply] at strict
  rw [intervalIntegral.integral_add (netCont.intervalIntegrable_of_Icc I.span.le)
    ((cut.const_mul c).intervalIntegrable_of_Icc I.span.le),
    intervalIntegral.integral_const_mul] at strict
  refine cap.trans_lt ?_
  have pos : 0 < I.total := I.pos
  unfold net read
  rw [← sum_div,← intervalIntegral.integral_finsetSum
    (fun p _ => (I.continuous run p).intervalIntegrable_of_Icc I.span.le),
    div_lt_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
  exact strict

/-- On the list the better choice attains the minimum. Off the list,
the entire earlier payment is charged to the gap. -/
theorem division_gap (run : Run u g s T) {L : Finset Lattice} {c : ℝ}
    (h : (∑' p, I.paid p) < (∑ p ∈ L, I.net p) + c) :
    (∑' p, I.error J (L.filter fun p => J.paid p < I.paid p) p) < I.overlap J + c := by
  classical
  let D := L.filter fun p => J.paid p < I.paid p
  have part : HasSum (fun p => if p ∈ L then I.net p else 0) (∑ p ∈ L, I.net p) := by
    simpa only [sum_ite_eq] using hasSum_sum (s := L) (fun p _ => hasSum_ite_eq p (I.net p))
  have bound : (∑' p, I.error J D p) + (∑ p ∈ L, I.net p) ≤
      I.overlap J + ∑' p, I.paid p := by
    refine hasSum_le ?_ ((I.error_summable J run D).hasSum.add part)
      ((I.credit_summable J run).hasSum.add (I.paid_summable run).hasSum)
    intro p
    simp only [error,mem_coe,D,mem_filter]
    by_cases hp : p ∈ L
    · simp only [hp,if_true,true_and]
      refine add_le_add ?_ (I.net_le_paid run p)
      split
      · rename_i lt
        exact (min_eq_right lt.le).symm.le
      · rename_i ge
        exact (min_eq_left (le_of_not_gt ge)).symm.le
    simp only [hp,false_and,if_false,add_zero]
    exact le_add_of_nonneg_left (I.credit_nn J p)
  change (∑' p, I.error J D p) < _
  linarith only [bound,h]

end
end APulso.CutFlow.Trade
