import APulso.CompanyPass

/-! A fixed group L can receive work from the company F or from
other outsiders. Sum the signed transfers at each attained date
before integrating in time. -/

namespace APulso.CutFlow.Trade
open Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory
noncomputable section

/-- Net transfer into L from transported keys outside F and L.
The transporting key may belong to either list. -/
def boundaryIn (v : State) (L F : Finset Lattice) : ℝ :=
  ∑' q, if q ∈ F ∪ L then 0 else ∑ p ∈ L, edge v q p

variable {u g : ℝ → State} {s T x y : ℝ} {L F : Finset Lattice}

theorem boundaryIn_eq (v : State) (off : Disjoint L F) :
    boundaryIn v L F = flow v L F - out v L :=
  (pass_in v off).tsum_eq

/-- At a common date, two disjoint groups can be added. The transfer
between them occurs with opposite signs in the two summands. -/
theorem boundaryIn_union (v : State) {D : Finset Lattice} (apart : Disjoint L D)
    (off : Disjoint (L ∪ D) F) :
    boundaryIn v (L ∪ D) F = boundaryIn v L F + boundaryIn v D F := by
  obtain ⟨lf,df⟩ := Finset.disjoint_union_left.mp off
  rw [boundaryIn_eq v off,boundaryIn_eq v lf,boundaryIn_eq v df,flow,flow,flow,out,out,out,
    Finset.sum_union apart,Finset.sum_union apart]
  ring

theorem boundaryIn_cont (run : Run u g s T) (sx : s ≤ x) (xy : x ≤ y)
    (yt : y < T) (off : Disjoint L F) :
    ContinuousOn (fun q => boundaryIn (u q) L F) (Icc x y) := by
  simp only [fun v => boundaryIn_eq v off]
  exact (flow_cont run sx xy yt L F).sub (out_cont run sx xy yt L)

theorem boundaryIn_integrable (run : Run u g s T) (sx : s ≤ x) (xy : x ≤ y)
    (yt : y < T) (off : Disjoint L F) :
    IntervalIntegrable (fun q => boundaryIn (u q) L F) volume x y :=
  (boundaryIn_cont run sx xy yt off).intervalIntegrable_of_Icc xy

/-- On an attained interval, subtract the net export of L from
its transfer to F. This avoids interchanging an infinite sum and
a time integral. -/
theorem boundaryIn_integral (run : Run u g s T) (sx : s ≤ x) (xy : x ≤ y)
    (yt : y < T) (off : Disjoint L F) :
    (∫ q in x..y, boundaryIn (u q) L F) =
      (∫ q in x..y, flow (u q) L F) - ∫ q in x..y, out (u q) L := by
  simp only [fun v => boundaryIn_eq v off]
  exact intervalIntegral.integral_sub
    ((flow_cont run sx xy yt L F).intervalIntegrable_of_Icc xy)
    ((out_cont run sx xy yt L).intervalIntegrable_of_Icc xy)

end
end APulso.CutFlow.Trade
