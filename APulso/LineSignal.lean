import APulso.LineDefect
import APulso.LineMatch

/-! An error in a whole output requires a finite set of aligned pairs
of actual inputs, beyond any prescribed finite set on both sides. -/

namespace APulso.LineMatch
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Finset LineOutput LineDefect
open scoped Topology Classical
noncomputable section

variable {u g : ℝ → State} {s T δ : ℝ} {k : Lattice} {P : Finset Lattice} {f : Test}

/-- The symmetric cut captures a fixed portion of the cost of the
trace simultaneously for all outputs. -/
theorem outside (h : Run u g s T) (k : Lattice) (P I : Finset Lattice) :
    (∑ p ∈ I \ cut k P, ‖term (trace u T) k p‖) ≤
      length k / 2 * TerminalMass.tail (trace u T) P := by
  have sx := trace_sum h
  have a := cost_sum sx k
  have seen := (a.summable.sum_le_tsum ((I \ cut k P) ∪ cut k P)
    (fun _ _ => (norm_nonneg _).trans (term_le h.admissible k _))).trans_eq a.tsum_eq
  rw [sum_union sdiff_disjoint] at seen
  refine (sum_le_sum fun p _ => term_le h.admissible k p).trans ?_
  rw [rest sx]
  linarith only [seen, capture (trace u T) k P]

/-- Remove the cut from a finite witness for the discrepancy. On
the remainder, charge only the trace, leaving the signed actual sum. -/
theorem retain {ε : ℝ} (h : Run u g s T) (v : State) (hf : ‖f‖ ≤ 1)
    (tail : TerminalMass.tail (trace u T) P < ε)
    (head : (∑ p ∈ cut k P, ‖term v.val k p - term (trace u T) k p‖) ≤ ε/2 * length k)
    (large : δ * length k <
      f (bilinear v.val v.val k - bilinear (trace u T) (trace u T) k)) :
    ∀ᶠ I : Finset Lattice in atTop, (δ-ε) * length k < ∑ p ∈ I \ cut k P, f (term v.val k p) := by
  have full := f.hasSum ((term_sum v.property.1 (LineSupply.energy_sum v) k).sub
    (term_sum h.admissible (trace_sum h) k))
  filter_upwards [full.eventually (lt_mem_nhds large)] with I hi
  change δ * length k < ∑ p ∈ I, f (term v.val k p - term (trace u T) k p) at hi
  have oncut : (∑ p ∈ I ∩ cut k P, f (term v.val k p - term (trace u T) k p)) ≤
      ε/2 * length k := by
    refine (sum_le_sum fun p _ => (le_abs_self _).trans (test_bound hf _)).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => norm_nonneg _)).trans head
  have offcut : -(∑ p ∈ I \ cut k P, f (term (trace u T) k p)) ≤ length k / 2 * ε := by
    rw [← sum_neg_distrib]
    refine (sum_le_sum fun p _ => (neg_le_abs _).trans (test_bound hf _)).trans ?_
    exact (outside h k P I).trans (mul_le_mul_of_nonneg_left tail.le (div_nonneg (norm_nonneg _) (by norm_num)))
  rw [← sum_inter_add_sum_sdiff I (cut k P)] at hi
  simp only [map_sub,sum_sub_distrib] at hi oncut
  linarith only [hi,oncut,offcut]

/-- At late attained dates, any unit test that sees a discrepancy
larger than δ|k| already receives more than δ|k|/2 from aligned
terms with BOTH inputs outside a prescribed finite set. -/
theorem extract (h : Run u g s T) (hd : 0 < δ) (Q : Finset Lattice) :
    ∀ᶠ t in 𝓝[<] T, ∀ k : Lattice, ∀ f : Test, ‖f‖ ≤ 1 →
      δ * length k < f (bilinear (u t).val (u t).val k -
        bilinear (trace u T) (trace u T) k) →
      ∃ F : Finset Lattice, (∀ p ∈ F, p ∉ Q ∧ k-p ∉ Q ∧
        Aligned (u t).val k f (δ / (8*(RelayLate.reserve (u s) g s T + 1))) p) ∧
        δ/2 * length k < ∑ p ∈ F, f (term (u t).val k p) := by
  obtain ⟨P,big,sub⟩ := (((trace_sum h).eventually
    (lt_mem_nhds (sub_lt_self _ (show 0 < δ/4 by positivity)))).and
    (eventually_ge_atTop Q)).exists
  have tail : TerminalMass.tail (trace u T) P < δ/4 := by
    rw [rest (trace_sum h)]
    exact sub_lt_comm.mp big
  have move := substitution h (by positivity : 0 ≤ 2 * (P.card:ℝ)) (by positivity : 0 < δ/4/2)
  filter_upwards [move,Ico_mem_nhdsLT h.lt] with t hm ht k f hf large
  obtain ⟨I,hi⟩ := (retain h (u t) hf tail (hm k _ (thin k P)) large).exists
  rw [show δ - δ/4 = 3*δ/4 by ring] at hi
  obtain ⟨F,sF,good,sum⟩ := select (u t) (h.energy_le ht) hd hi
  refine ⟨F,fun p hp => ?_,sum⟩
  have out := (mem_sdiff.mp (sF hp)).2
  refine ⟨fun he => out (mem_union.mpr (.inl (sub he))),fun he => ?_,good p hp⟩
  exact out (mem_union.mpr (.inr (mem_image.mpr ⟨k-p,sub he,sub_sub_cancel k p⟩)))

end
end APulso.LineMatch
