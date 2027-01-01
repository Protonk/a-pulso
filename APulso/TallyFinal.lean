import APulso.TallyBlock
import APulso.TallyJoint
import APulso.TallyRead
import APulso.TallySheet
import APulso.TallyTogether

/-! Two tallies on a single fresh list. Both readings and the common
intervals come from the same rectangle as the pairwise minima. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {u g : ℝ → State} {s r T : ℝ}

/-- The smaller entries cover η. The two whole-list readings exceed μ
at dates in common open intervals for more than j classes. -/
structure DoubleReading (u g : ℝ → State) (r T a t b η μ : ℝ)
    (F : Finset Lattice) (j : ℕ) : Prop where
  room : b-t ≤ T-b
  shared : ∃ x ∈ Ioo a t, ∃ y ∈ Ioo t b, Together u g r a t b x y F j ∧
    μ < Real.sqrt (t-a) * (∑ p ∈ F, receiving u g r x p) ∧
    μ < Real.sqrt (T-y) * ∑ p ∈ F, matched u g r y p
  passage : ∃ σ L U, TwoPassages u g r a t b σ L F U ∧
    let J := jointCredit F (weightedStrip u g r a t σ L) (upperStrip u g r t σ) U a t b j μ μ
    η ≤ J ∧ J ≤ twoCredit F (fun p x => receiving u g r x p) (fun p y => matched u g r y p) a t b

/-- Read the same list with no weights, strips, count or size tests. -/
theorem DoubleReading.credit {a t b η μ : ℝ} {F : Finset Lattice} {j : ℕ}
    (read : DoubleReading u g r T a t b η μ F j) :
    η ≤ twoCredit F (fun p x => receiving u g r x p) (fun p y => matched u g r y p) a t b := by
  obtain ⟨_,_,_,_,lo,hi⟩ := read.passage
  exact lo.trans hi

/-- Fix both positive amounts before choosing the deadline, the retired
names or the size of the group. Retire each name with its reflection. -/
theorem missed_two_tallies (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ η μ : ℝ, 0 < η ∧ 0 < μ ∧ ∀ a₀ ∈ Ico r T, ∀ H : Finset Lattice, ∀ j : ℕ,
      ∃ a t b : ℝ, a₀ ≤ a ∧ a < t ∧ t < b ∧ b < T ∧
        ∃ F : Finset Lattice, Disjoint F (H ∪ H.image (fun p => -p)) ∧
          DoubleReading u g r T a t b η μ F j := by
  obtain ⟨ε,ep,blocks⟩ := missed_rectangle run hr miss
  let μ := Real.sqrt (ε/8)
  have eq : μ^2 = ε/8 := Real.sq_sqrt (by positivity)
  refine ⟨ε/2,μ,by positivity,by unfold μ; positivity,?_⟩
  intro a₀ ha₀ H j
  obtain ⟨z,zt,tiny⟩ := strip_diagonal_late run hr
    (by positivity : 0 < ε / (8 * ((j:ℝ)+1)))
  obtain ⟨a,t,b,σ,L,la,at',tb,bt,room,F,fresh,U,pass,pay⟩ :=
    blocks (max a₀ z) ⟨ha₀.1.trans (le_max_left ..),max_lt ha₀.2 zt⟩ (H ∪ H.image (fun p => -p))
  obtain ⟨aa,za⟩ := max_le_iff.mp la
  have ra := ha₀.1.trans aa
  have small := tiny t b (za.trans_lt at') (ra.trans_lt at') tb bt F σ
  have bound := (lt_div_iff₀ (by positivity : 0 < 8 * ((j:ℝ)+1))).mp small
  have dn : 0 ≤ ∫ y in t..b, ∑ p ∈ F, (upperStrip u g r t σ p y)^2 :=
    intervalIntegral.integral_nonneg tb.le fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨a,t,b,aa,at',tb,bt,F,fresh,room,?_,σ,L,U,pass,?_,?_⟩
  · obtain ⟨x,hx,y,hy,many,lo,hi⟩ := rectCrowd pass.early pass.late pass.pos j μ μ
      (by linarith only [pay,bound,dn,ep,eq])
    refine ⟨x,hx,y,hy,together_intervals run hr ra at' tb bt F j pass.net hx hy many pass.scale,
      lo.trans_le ?_,hi.trans_le ?_⟩
    · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
        (weightedStrip_le u g r a t σ x pass.scale p).2.trans (lowerStrip_le ..))
        (Real.sqrt_nonneg _)
    · exact mul_le_mul (Real.sqrt_le_sqrt (room.trans (sub_le_sub_left hy.2.le T)))
        (Finset.sum_le_sum fun _ _ => upperStrip_le ..)
        (Finset.sum_nonneg fun p hp => pass.late.nonneg p hp y hy) (Real.sqrt_nonneg _)
  · linarith only [rectMass_le_jointCredit pass.early pass.late pass.pos j μ μ,pay,bound,eq]
  · exact (jointCredit_le pass.early pass.late pass.pos j μ μ).trans
      (stripCredit_le run hr ra at' tb bt pass.scale σ F)

/-- One common split for a fresh list. The minimum is inside the
ordered pair sum, with repetitions and reflections excluded. -/
theorem missed_two_credit (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a₀ ∈ Ico r T, ∀ H : Finset Lattice,
      ∃ a t b : ℝ, a₀ ≤ a ∧ a < t ∧ t < b ∧ b < T ∧
        ∃ F : Finset Lattice, Disjoint F (H ∪ H.image (fun p => -p)) ∧ ε ≤ twoCredit F
          (fun p x => receiving u g r x p) (fun p y => matched u g r y p) a t b := by
  obtain ⟨ε,_,pos,_,next⟩ := missed_two_tallies run hr miss
  refine ⟨ε,pos,fun a₀ ha₀ H => ?_⟩
  obtain ⟨a,t,b,aa,at',tb,bt,F,fresh,read⟩ := next a₀ ha₀ H 0
  exact ⟨a,t,b,aa,at',tb,bt,F,fresh,read.credit⟩

/-- The simultaneous group can be chosen after any earlier groups
have been retired. There is no size or duration requirement on the
two open intervals beyond having the indicated dates in their interiors. -/
theorem missed_together (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T)
    {a₀ : ℝ} (ha₀ : a₀ ∈ Ico r T) (H : Finset Lattice) (j : ℕ) :
    ∃ a t b : ℝ, a₀ ≤ a ∧ a < t ∧ t < b ∧ b < T ∧
      ∃ F : Finset Lattice, Disjoint F (H ∪ H.image (fun p => -p)) ∧
        ∃ x ∈ Ioo a t, ∃ y ∈ Ioo t b, Together u g r a t b x y F j := by
  obtain ⟨_,_,_,_,next⟩ := missed_two_tallies run hr miss
  obtain ⟨a,t,b,aa,at',tb,bt,F,fresh,read⟩ := next a₀ ha₀ H j
  obtain ⟨x,hx,y,hy,group,_⟩ := read.shared
  exact ⟨a,t,b,aa,at',tb,bt,F,fresh,x,hx,y,hy,group⟩

/-- Every budget is exceeded on a finite list by an attained date.
Here different ordered pairs may use different splits. -/
theorem missed_sheet (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) (B : ℝ) :
    ∃ b ∈ Ioo r T, ∃ F : Finset Lattice, B < tallySheet u g r b F := by
  obtain ⟨ε,pos,next⟩ := missed_two_credit run hr miss
  apply sheet_of_blocks run hr _ B
  refine ⟨ε,pos,fun a₀ ha₀ H => ?_⟩
  obtain ⟨a,t,b,aa,at',tb,bt,F,fresh,credit⟩ := next a₀ ha₀ H
  exact ⟨a,t,b,aa,at',tb,bt,F,fresh.mono_right Finset.subset_union_left,credit⟩

/-- A uniform bound on the two-column sheet characterizes attainment
of the forced endpoint. It makes no test of an unforced continuation. -/
theorem tallySheet_criterion (run : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔ ∃ B : ℝ, ∀ b ∈ Ioo r T, ∀ F : Finset Lattice, tallySheet u g r b F ≤ B := by
  refine ⟨sheet_bounded_of_join run hr,?_⟩
  rintro ⟨B,cap⟩
  by_contra miss
  obtain ⟨b,hb,F,excess⟩ := missed_sheet run hr miss B
  exact excess.not_ge (cap b hb F)

end
end APulso.CutFlow
