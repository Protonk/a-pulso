import APulso.CompanyTrade

/-! Add the two normalized readings in the original edge directions.
The company has zero net loss in this sum. What comes from a named
outside list therefore passes to the rest of the lattice. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory Finset
noncomputable section

variable {u g : ℝ → State} {s T d : ℝ} {F L : Finset Lattice}

/-- Net transfer from L to F, with its sign. -/
def flow (v : State) (L F : Finset Lattice) := ∑ p ∈ L, ∑ i ∈ F, edge v p i

theorem flow_reverse (v : State) (L F : Finset Lattice) : flow v F L = -flow v L F := by
  unfold flow
  rw [sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => reverse v i p

/-- Remove the destinations in L from the sum out of F. -/
theorem pass_out (v : State) (off : Disjoint L F) :
    HasSum (fun q => if q ∈ F ∪ L then (0:ℝ) else ∑ p ∈ F, edge v p q)
      (out v F + flow v L F) := by
  let f q := ∑ p ∈ F, edge v p q
  have inside : HasSum (fun q => if q ∈ L then f q else 0) (∑ q ∈ L, f q) := by
    simpa only [sum_ite_eq] using hasSum_sum (s := L) (fun q _ => hasSum_ite_eq q (f q))
  have eq : (∑ q ∈ L, f q) = -flow v L F := by
    rw [← flow_reverse,flow,sum_comm]
  rw [eq] at inside
  rw [← sub_neg_eq_add]
  refine ((cross v F).sub inside).congr_fun fun q => ?_
  by_cases hq : q ∈ L
  · simp [hq,disjoint_left.mp off hq,f]
  simp [hq]

/-- Resolve the same transfer by looking at L and all its other sources. -/
theorem pass_in (v : State) (off : Disjoint L F) :
    HasSum (fun q => if q ∈ F ∪ L then (0:ℝ) else ∑ p ∈ L, edge v q p)
      (flow v L F - out v L) := by
  have h := (pass_out v off.symm).neg
  rw [flow_reverse,neg_add,neg_neg,add_comm,← sub_eq_add_neg] at h
  refine h.congr_fun fun q => ?_
  rw [Finset.union_comm]
  split_ifs
  · simp
  simp only [reverse v q,sum_neg_distrib]

theorem out_cont {x y : ℝ} (run : Run u g s T) (sx : s ≤ x) (xy : x ≤ y) (yt : y < T)
    (H : Finset Lattice) : ContinuousOn (fun q => out (u q) H) (Set.Icc x y) := by
  simpa only [signedCut,neg_one_mul,out] using
    (shares_continuous run sx xy yt H (-1)).1

theorem flow_cont {x y : ℝ} (run : Run u g s T) (sx : s ≤ x) (xy : x ≤ y) (yt : y < T)
    (L F : Finset Lattice) : ContinuousOn (fun q => flow (u q) L F) (Set.Icc x y) := by
  have arc := (run.arc y ⟨sx.trans xy,yt⟩).restrict sx le_rfl
  refine continuousOn_finsetSum L fun p _ => continuousOn_finsetSum F fun i _ => ?_
  exact ((OutputMass.row_cont arc.regular i).inner (𝕜 := ℝ)
    (FourierProducts.incoming_cont arc i p)).const_mul 2

section
variable (K : Trade u s T F d)

theorem sum_net_flow (run : Run u g s T) (off : Disjoint L F) :
    ∑ p ∈ L, K.net p = d * K.read (fun v => flow v L F) := by
  have each (p) (_ : p ∈ L) := (K.continuous run p).intervalIntegrable_of_Icc
    (μ := volume) K.span.le
  unfold net read
  rw [← sum_div,← intervalIntegral.integral_finsetSum each,← mul_div_assoc,
    ← intervalIntegral.integral_const_mul]
  have eq (q : ℝ) : ∑ p ∈ L, exteriorWork (u q) F d p = d * flow (u q) L F := by
    rw [flow,mul_sum]
    exact sum_congr rfl fun p hp => if_neg (disjoint_left.mp off hp)
  simp only [eq]

private theorem out_integrable (run : Run u g s T) (H : Finset Lattice) :
    IntervalIntegrable (fun q => out (u q) H) volume K.a K.b :=
  (out_cont run K.start K.span.le K.stop H).intervalIntegrable_of_Icc K.span.le

private theorem flow_integrable (run : Run u g s T) (L : Finset Lattice) :
    IntervalIntegrable (fun q => flow (u q) L F) volume K.a K.b :=
  (flow_cont run K.start K.span.le K.stop L F).intervalIntegrable_of_Icc K.span.le

end

variable (I : Trade u s T F 1) (J : Trade u s T F (-1))

/-- The same observable in both windows, each with its own positive denominator. -/
def U (f : State → ℝ) := I.read f + J.read f

theorem U_out : I.U J (fun v => out v F) = 0 := by
  have ip : I.total ≠ 0 := I.pos.ne'
  have jp : J.total ≠ 0 := J.pos.ne'
  have i (v : State) : out v F = -signedCut v F 1 := by simp [out,signedCut]
  have j (v : State) : out v F = signedCut v F (-1) := by simp [out,signedCut]
  have left : I.read (fun v => out v F) = -1 := by
    unfold read
    simp only [i,intervalIntegral.integral_neg,neg_div]
    exact congrArg Neg.neg (div_self ip)
  have right : J.read (fun v => out v F) = 1 := by
    unfold read
    simp only [j]
    exact div_self jp
  rw [U,left,right,neg_add_cancel]

theorem net_difference (run : Run u g s T) (off : Disjoint L F) :
    ∑ p ∈ L, (I.net p - J.net p) = I.U J (fun v => flow v L F) := by
  rw [sum_sub_distrib,I.sum_net_flow run off,J.sum_net_flow run off,
    one_mul,neg_one_mul,sub_neg_eq_add,U]

/-- The named list supplies its net loss plus whatever it receives
from outside both lists. The equality is signed throughout. -/
theorem net_source (run : Run u g s T) (off : Disjoint L F) :
    ∑ p ∈ L, (I.net p - J.net p) = I.U J (fun v => out v L) +
      I.U J (fun v => ∑' q, if q ∈ F ∪ L then 0 else ∑ p ∈ L, edge v q p) := by
  rw [I.net_difference J run off]
  simp only [fun v => (pass_in v off).tsum_eq,U,read,
    intervalIntegral.integral_sub (I.flow_integrable run L) (I.out_integrable run L),
    intervalIntegral.integral_sub (J.flow_integrable run L) (J.out_integrable run L),sub_div]
  ring

/-- The transfer from L to F also equals what F sends outside both lists. -/
theorem net_pass (run : Run u g s T) (off : Disjoint L F) :
    ∑ p ∈ L, (I.net p - J.net p) =
      I.U J (fun v => ∑' q, if q ∈ F ∪ L then 0 else ∑ p ∈ F, edge v p q) := by
  rw [I.net_difference J run off]
  have zero := I.U_out J
  simp only [fun v => (pass_out v off).tsum_eq,U,read,
    intervalIntegral.integral_add (I.out_integrable run F) (I.flow_integrable run L),
    intervalIntegral.integral_add (J.out_integrable run F) (J.flow_integrable run L),add_div]
  unfold U read at zero
  linarith only [zero]

theorem U_out_union (run : Run u g s T) (off : Disjoint L F) :
    I.U J (fun v => out v (F ∪ L)) = I.U J (fun v => out v L) := by
  have eq (v : State) : out v (F ∪ L) = out v F + out v L := by
    rw [out,out,out,sum_union off.symm,neg_add]
  have zero := I.U_out J
  simp only [eq,U,read,
    intervalIntegral.integral_add (I.out_integrable run F) (I.out_integrable run L),
    intervalIntegral.integral_add (J.out_integrable run F) (J.out_integrable run L),add_div]
  unfold U read at zero
  linarith only [zero]

end
end APulso.CutFlow.Trade
