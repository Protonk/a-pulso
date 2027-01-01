import APulso.CutMatchedMeasure

/-! Each block gives a fixed amount on its own finite list. To
accumulate the amounts, take a finite union of the lists and
integrate the square of the sum over that union. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Filter
noncomputable section

variable {u g : ℝ → State} {s T r c : ℝ}

/-- Enlarging the list preserves every earlier lower bound, since
each matched rate is nonnegative. The interval can also grow. -/
private theorem tally_mono (run : Run u g s T) (hr : r ∈ Ico s T)
    {a b d : ℝ} (ra : r ≤ a) (ab : a ≤ b) (bd : b ≤ d) (dt : d < T)
    {F G : Finset Lattice} (sub : F ⊆ G) :
    (∫ q in a..b, (∑ p ∈ F, matched u g r q p)^2) ≤
      ∫ q in a..d, (∑ p ∈ G, matched u g r q p)^2 := by
  have small := matched_sum_sq_integrable run hr ra ab (bd.trans_lt dt)
  have large := matched_sum_sq_integrable run hr ra (ab.trans bd) dt G
  refine le_trans (intervalIntegral.integral_mono_on ab (small F) (small G) ?_)
    (intervalIntegral.integral_mono_interval le_rfl ab bd
      (Eventually.of_forall fun _ => sq_nonneg _) large)
  intro q _
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => matched_nn ..)
    (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => matched_nn ..) 2

/-- The final list and closing date may depend on the target B.
Only the first date r and the positive amount per block stay fixed. -/
theorem tally_of_blocks (run : Run u g s T) (hr : r ∈ Ico s T) (pos : 0 < c)
    (blocks : ∀ a < T, ∃ t b, a < t ∧ r ≤ t ∧ t < b ∧ b < T ∧
      ∃ F : Finset Lattice, c ≤ ∫ q in t..b, (∑ p ∈ F, matched u g r q p)^2)
    (B : ℝ) :
    ∃ b ∈ Ioo r T, ∃ F : Finset Lattice, B < ∫ q in r..b, (∑ p ∈ F, matched u g r q p)^2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B/c)
  suffices ∃ b ∈ Ioo r T, ∃ F : Finset Lattice,
      (n:ℝ)*c ≤ ∫ q in r..b, (∑ p ∈ F, matched u g r q p)^2 by
    obtain ⟨b,hb,F,paid⟩ := this
    exact ⟨b,hb,F,((div_lt_iff₀ pos).mp hn).trans_le paid⟩
  clear hn
  induction n with
  | zero =>
    obtain ⟨b,rb,bt⟩ := exists_between hr.2
    exact ⟨b,⟨rb,bt⟩,∅,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,F,prior⟩ := ih
    obtain ⟨t,b,later,rt,tb,bt,G,more⟩ := blocks a ha.2
    refine ⟨b,⟨rt.trans_lt tb,bt⟩,F ∪ G,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,← intervalIntegral.integral_add_adjacent_intervals
      (matched_sum_sq_integrable run hr le_rfl rt (tb.trans bt) (F ∪ G))
      (matched_sum_sq_integrable run hr rt tb.le bt (F ∪ G))]
    exact add_le_add (prior.trans (tally_mono run hr le_rfl ha.1.le later.le (tb.trans bt)
      Finset.subset_union_left)) (more.trans (tally_mono run hr rt tb.le le_rfl bt
        Finset.subset_union_right))

end
end APulso.CutFlow
