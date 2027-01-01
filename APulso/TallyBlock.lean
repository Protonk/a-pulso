import APulso.TallyWitness
import APulso.TallySelect
import APulso.TallyClockEnergy
import APulso.TallySpectrum

/-! A missed endpoint forces a uniform amount on a fresh rectangle.
The starting date and the forbidden list follow the choice of the amount. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {u g : ℝ → State} {s r T : ℝ}

/-- Choose the frequency band and both intervals by attained data.
Each earlier deadline can have its own waiting time. -/
theorem missed_rectangle (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a₀ ∈ Ico r T, ∀ H : Finset Lattice,
      ∃ a t b σ L : ℝ, a₀ ≤ a ∧ a < t ∧ t < b ∧ b < T ∧ b-t ≤ T-b ∧
        ∃ F : Finset Lattice, Disjoint F H ∧ ∃ U, TwoPassages u g r a t b σ L F U ∧
          ε ≤ rectMass F (weightedStrip u g r a t σ L) (upperStrip u g r t σ) U a t b := by
  obtain ⟨κ,kp,clock⟩ := missed_clock run hr miss
  obtain ⟨B,bo,energy⟩ := clock_energy run hr
  obtain ⟨C,co,spectrum⟩ := band_bounds bo
  obtain ⟨K,σ,_,sp,small,pick⟩ := selected_rows run hr co kp
  let α := κ/100
  have ap : 0 < α := by unfold α; positivity
  refine ⟨bandPrice α σ C K,bandPrice_pos ap sp (zero_lt_one.trans_le co) _,?_⟩
  intro a₀ ha₀ H
  obtain ⟨z,zt,good⟩ := pick a₀ ha₀ H
  obtain ⟨t,b,L,late,rt,tb,bt,reserve,lo,all,score⟩ := clock (max z a₀) (max_lt zt ha₀.2)
  obtain ⟨zt',early⟩ := max_lt_iff.mp late
  have bounds := spectrum _ _ _ _ (energy b ⟨rt.trans tb,bt⟩ L lo all)
  obtain ⟨F,fresh,rows,cut,large⟩ := good t b L zt' early tb bt bounds score
  let Q := L*Real.sqrt (b-t)
  have hp := sub_pos.mpr tb
  have lp := zero_lt_one.trans_le lo
  have qp : 0 < Q := by unfold Q; positivity
  have big : 10*(α*Q) < ∑ p ∈ F, loss u t b p := by
    refine lt_trans ?_ large
    change 10*(κ/100*Q) < κ/8*Q
    linarith only [mul_pos kp qp]
  obtain ⟨N,np,G,sub,band,zp,pay⟩ := tally_band F (loss u t b) (fun p mem => (rows p mem).key)
    (loss_nn u t b) (mul_pos qp hp) (mul_pos ap qp) big
  obtain ⟨a,ha,S,sG,U,pass,bill⟩ := paying_rectangle run hr ha₀.1 early tb bt bounds sp small
    np G (fun p mem => rows p (sub mem)) band (fun p mem => cut p (sub mem)) zp ap pay
  exact ⟨a,t,b,σ,L,ha.1,ha.2,tb,bt,reserve,S,fresh.mono_left (sG.trans sub),U,pass,bill⟩

end
end APulso.CutFlow
