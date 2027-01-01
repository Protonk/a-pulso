import APulso.TradeGross
import APulso.PriorCover

/-! Keep one list fixed across a time gap. Each nonempty sublist can
use receipts strictly before the common delivery interval, with both
its stock and earlier transactions still charged. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T b₀ x a b l ε m : ℝ} {k : ℕ}
    {L F : Finset Lattice} {V B C : Lattice → ℝ}

def bill (u : ℝ → State) (b₀ z m : ℝ) (D F : Finset Lattice) :=
  99/100 * (∑ p ∈ D, ‖(u z).val p‖^2) + m * ∫ t in b₀..z, traffic (u t) D F

private theorem primitive_at {f : ℝ → ℝ} (bx : b₀ < x) (xb : x < b)
    (cont : ContinuousOn f (Icc b₀ b)) :
    ContinuousAt (fun t => ∫ q in b₀..t, f q) x := by
  have h := intervalIntegral.continuousOn_primitive_interval
    (show IntegrableOn f (uIcc b₀ b) volume by
      rw [uIcc_of_le (bx.trans xb).le]; exact cont.integrableOn_Icc)
  rw [uIcc_of_le (bx.trans xb).le] at h
  exact h.continuousAt (Icc_mem_nhds bx xb)

/-- At the center the signed balance has slack. On a common
neighborhood we can read the bill and its payment at different dates. -/
theorem bill_near (orders : Orders u g s b₀ T V B 1000000 l ε k)
    (reserve : InputReserve u b₀ T B l k) (covers : ∀ p, B p ≤ C p)
    (hx : x ∈ Ioo b₀ T) (mp : 0 ≤ m) (size : l^2*(m+1)^2*(F.card:ℝ) ≤ k)
    (off : Disjoint L F) (high : ∀ p ∈ L, Above C 1000000 (u x) p) :
    ∃ d e, x ∈ Ioo d e ∧ ∀ y ∈ Ioo d e, ∀ z ∈ Ioo d e,
      ∀ D ⊆ L, D.Nonempty → bill u b₀ z m D F < ∫ q in b₀..y, boundaryIn (u q) D F := by
  obtain ⟨b,xb,bt⟩ := exists_between hx.2
  have run := orders.run
  have sb := orders.cutoff.1
  let paid (D : Finset Lattice) (y : ℝ) := ∫ q in b₀..y, boundaryIn (u q) D F
  let middle (D) := (bill u b₀ x m D F + paid D x)/2
  have near : ∀ᶠ y in 𝓝 x, ∀ D ∈ L.powerset, D.Nonempty →
      bill u b₀ y m D F < middle D ∧ middle D < paid D y := by
    refine (eventually_all_finset L.powerset).mpr fun D hd => ?_
    by_cases ne : D.Nonempty
    · have sub := Finset.mem_powerset.mp hd
      have away := off.mono_left sub
      have pos : 0 < ∑ p ∈ D, ‖(u x).val p‖^2 := by
        refine Finset.sum_pos (fun p hp => sq_pos_of_pos ?_) ne
        exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 1000000)
          ((orders.allowance.nn p).trans (covers p))).trans_lt (high p (sub hp))
      have less : bill u b₀ x m D F < paid D x := by
        refine lt_of_lt_of_le ?_ (boundary_high orders reserve covers
          ⟨hx.1.le,hx.2⟩ mp size away (fun p hp => high p (sub hp)))
        exact add_lt_add_left (mul_lt_mul_of_pos_right (by norm_num) pos) _
      have raw : ContinuousAt (paid D) x := primitive_at hx.1 xb
        (boundaryIn_cont run sb (hx.1.trans xb).le bt away)
      have cost : ContinuousAt (fun z => bill u b₀ z m D F) x :=
        ((continuousOn_finsetSum D (fun p _ => rowEnergy_cont run sb bt p)).continuousAt
          (Icc_mem_nhds hx.1 xb) |>.const_mul _).add
            ((primitive_at hx.1 xb (traffic_cont run sb (hx.1.trans xb).le bt D F)).const_mul _)
      have low : bill u b₀ x m D F < middle D := by unfold middle; linarith only [less]
      have up : middle D < paid D x := by unfold middle; linarith only [less]
      exact ((cost.tendsto.eventually_lt_const low).and
        (raw.tendsto.eventually_const_lt up)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (ne h).elim
  obtain ⟨d,e,inside,hold⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  refine ⟨d,e,inside,?_⟩
  intro y hy z hz D sub ne
  have hd := Finset.mem_powerset.mpr sub
  exact (hold hz D hd ne).1.trans (hold hy D hd ne).2

/-- Cover every subdivision with one strictly increasing assignment.
Even the gross traffic before a has its own place in the reserve. -/
theorem bill_cover (run : Run u g s T) (sb : s ≤ b₀) (ba : b₀ < a)
    (ab : a < b) (bt : b < T) (mp : 0 < m) (off : Disjoint L F)
    (pos : ∀ q ∈ Icc a b, 0 < traffic (u q) L F)
    (enough : bill u b₀ b m L F < ∫ q in b₀..a, boundaryIn (u q) L F) :
    PriorCover (fun q => boundaryIn (u q) L F) (fun q => m * traffic (u q) L F) b₀ a b
      (99/100 * (∑ p ∈ L, ‖(u b).val p‖^2) + m * ∫ q in b₀..a, traffic (u q) L F) := by
  have old := traffic_cont run sb ba.le (ab.trans bt) L F
  have now := traffic_cont run (sb.trans ba.le) ab.le bt L F
  refine prior_cover ba ab (boundaryIn_cont run sb ba.le (ab.trans bt) off) (now.const_mul m)
    (fun q hq => mul_pos mp (pos q hq)) (add_nonneg ?_ (mul_nonneg mp.le ?_)) ?_
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact intervalIntegral.integral_nonneg ba.le fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [intervalIntegral.integral_const_mul,add_assoc,← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (old.intervalIntegrable_of_Icc ba.le)
      (now.intervalIntegrable_of_Icc ab.le)]
  exact enough

end
end APulso.CutFlow.Trade
