import APulso.TradeDivide
import APulso.TradePositive

/-! Keep a fixed list of suppliers above their allowances on a common
open interval. Every member pays in the same direction throughout,
so its signed and positive payments agree on every trade inside. -/

namespace APulso.CutFlow.Trade
open Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T a b x c r A : ℝ} {C : Lattice → ℝ} {L F : Finset Lattice}

/-- Strict tests on one finite list persist together, including the
comparison of its total with the signed receipt of the company. -/
theorem supply_near (run : Run u g s T) (hx : x ∈ Ioo a b) (sa : s ≤ a) (bt : b ≤ T)
    (active : ∀ p ∈ L, Above C A (u x) p ∧ 0 < exteriorWork (u x) F 1 p)
    (big : c * signedCut (u x) F 1 < ∑ p ∈ L, exteriorWork (u x) F 1 p)
    (gap : (∑' p, max (exteriorWork (u x) F 1 p) 0) <
      (∑ p ∈ L, exteriorWork (u x) F 1 p) + r * signedCut (u x) F 1) :
    ∃ d e, x ∈ Ioo d e ∧ Ioo d e ⊆ Ioo a b ∧ ∀ q ∈ Ioo d e,
      ((∀ p ∈ L, Above C A (u q) p ∧ 0 < exteriorWork (u q) F 1 p) ∧
      c * signedCut (u q) F 1 < ∑ p ∈ L, exteriorWork (u q) F 1 p) ∧
      (∑' p, max (exteriorWork (u q) F 1 p) 0) <
        (∑ p ∈ L, exteriorWork (u q) F 1 p) + r * signedCut (u q) F 1 := by
  obtain ⟨y,xy,yb⟩ := exists_between hx.2
  have ay := (hx.1.trans xy).le
  have yt := yb.trans_le bt
  have arc := (run.arc y ⟨sa.trans ay,yt⟩).restrict sa le_rfl
  have near := Icc_mem_nhds hx.1 xy
  have ext := exteriorWork_cont run sa ay yt F 1
  have all : ∀ᶠ q in 𝓝 x, ∀ p ∈ L, Above C A (u q) p ∧ 0 < exteriorWork (u q) F 1 p := by
    refine (eventually_all_finset L).mpr fun p hp => ?_
    have row := ((OutputMass.row_cont arc.regular p).norm.continuousAt near).tendsto
    exact (row.eventually_const_lt (active p hp).1).and
      (((ext p).continuousAt near).tendsto.eventually_const_lt (active p hp).2)
  have cut := (shares_continuous run sa ay yt F 1).1.const_mul c
  have paid := continuousOn_finsetSum L fun p _ => ext p
  have enough := (cut.continuousAt near).tendsto.eventually_lt
    (paid.continuousAt near).tendsto big
  have cap := paid.add ((shares_continuous run sa ay yt F 1).1.const_mul r)
  have cont := (positive_cont run sa ay yt F).continuousAt near
  have small := cont.tendsto.eventually_lt (cap.continuousAt near).tendsto gap
  obtain ⟨d,e,hit,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhds hx.1 hx.2) ((all.and enough).and small))
  exact ⟨d,e,hit,fun _ hq => (sub hq).1,fun _ hq => (sub hq).2⟩

/-- Normalize the strict comparison by the net trade over this same
interval. Each supplier has positive signed work at every date. -/
theorem supply_on (I : Trade u s T F 1) (run : Run u g s T)
    (h : ∀ q ∈ Icc I.a I.b,
      (∀ p ∈ L, Above C A (u q) p ∧ 0 < exteriorWork (u q) F 1 p) ∧
      c * signedCut (u q) F 1 < ∑ p ∈ L, exteriorWork (u q) F 1 p) :
    c < ∑ p ∈ L, I.net p ∧ ∀ p ∈ L, I.net p = I.paid p := by
  constructor
  · have cut := (shares_continuous run I.start I.span.le I.stop F 1).1.const_mul c
    have paid := continuousOn_finsetSum L fun p _ => I.continuous run p
    have large := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      I.span cut paid (fun q hq => (h q (Ioc_subset_Icc_self hq)).2.le)
      ⟨I.a,left_mem_Icc.mpr I.span.le,(h I.a (left_mem_Icc.mpr I.span.le)).2⟩
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum
      (fun p _ => (I.continuous run p).intervalIntegrable_of_Icc I.span.le)] at large
    unfold net read
    rw [← Finset.sum_div]
    exact (lt_div_iff₀ I.pos).mpr large
  intro p hp
  unfold net paid read
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le I.span.le]
  exact fun q hq => (max_eq_left ((h q hq).1 p hp).2.le).symm

end
end APulso.CutFlow.Trade
