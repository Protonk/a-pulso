import APulso.CompensatedWork
import APulso.LateSupply
import APulso.SlopeBand

/-! Allow the observer to discard a list of destinations first, then a
new list of possible donors at each remaining destination. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Finset Set
noncomputable section

/-- More than half the work remains after subtracting the discrepancy.
The other test is the distributed supply test from §1.15. -/
def DirectlySupplied (u v : State) (q : Lattice) (N : ℕ) (M : ℝ) : Prop :=
  Supplied u v q N M 4 ∧ 2 * sameSide u q < rowWork u q

variable {u v : State} {q : Lattice} {N : ℕ} {M : ℝ}

theorem DirectlySupplied.donor (h : DirectlySupplied u v q N M) (hM : 0 ≤ M)
    (A : Finset Lattice) (size : A.card ≤ N) :
    ∃ k ∉ A, M * Real.sqrt N * ‖v.val k‖ < ‖u.val k‖ ∧
      rowWork u k < 0 ∧ 0 < effect u k u.val q := by
  have cap := h.1.small hM (by norm_num) A size
  by_contra! none
  have le := hasSum_le (by
    intro k
    unfold donorPart coveredPresence
    split
    · split
      · exact le_abs_self _
      · rename_i ne
        exact none k (not_or.mp ne).1 (lt_of_not_ge (not_or.mp ne).2) ‹_›
    · split <;> simp) (donor_test u q) (coveredPresence_sum u v q (M * Real.sqrt N) A).hasSum
  linarith only [le,cap,h.2]

theorem DirectlySupplied.history {a : State} {b s : ℝ}
    (hb : 0 ≤ b) (bs : b ≤ s) (live : s ∈ (flowPrefix a).attained)
    (hN : 1 ≤ N) (hM : 1 ≤ M)
    (h : DirectlySupplied (PeriodicIVP.flow.value a s) (PeriodicIVP.flow.value a b) q N M)
    (A : Finset Lattice) (size : A.card ≤ N) :
    let w := PeriodicIVP.flow.value a
    ∃ k ∉ A, M * Real.sqrt N * ‖(w b).val k‖ < ‖(w s).val k‖ ∧
      rowWork (w s) k < 0 ∧ 0 < effect (w s) k (w s).val q ∧
      gain (w s) k < 0 ∧ ∃ r ∈ Ico b s, 0 < gain (w r) k := by
  obtain ⟨k,hk,more,gives,helps⟩ := h.donor (zero_le_one.trans hM) A size
  have n : (1:ℝ) ≤ N := by exact_mod_cast hN
  have big := one_le_mul_of_one_le_of_one_le hM (Real.one_le_sqrt.mpr n)
  exact ⟨k,hk,more,gives,helps,(donor_signs _ _ gives).1,grew_before hb bs live k
    ((le_mul_of_one_le_left (norm_nonneg _) big).trans_lt more)⟩

def donorCost (E : ℝ) (v : State) (M : ℝ) :=
  E + 64 * (E + M ^ 2 * plusOne v.val ^ 2)

theorem direct_outside (u v : State) (M : ℝ) {N : ℕ}
    (rise : donorCost (energy u) v M * N * slopeSize u +
      2 * (N:ℝ)^2 * uncoveredTotal u < bandGain N u)
    (F : Finset Lattice) (size : F.card ≤ N) :
    ∃ q ∉ F, length q ≤ N ∧ DirectlySupplied u v q N M := by
  have first : HasSum (fun q => if q ∈ F then energy u * slopeSize u else 0)
      (F.card * (energy u * slopeSize u)) := by
    have h := hasSum_sum (s := F) (fun k _ => hasSum_ite_eq k (energy u * slopeSize u))
    simpa only [sum_ite_eq,sum_const,nsmul_eq_mul] using h
  have second := ((inputSquares_sum u).add
    ((presenceCost_sum u v).mul_left (M ^ 2))).mul_left (4 * (4:ℝ) ^ 2 * N)
  have third := (uncovered_sum u).mul_left (2 * (N:ℝ)^2)
  have := energy_nn u
  have y : 0 ≤ slopeSize u := sq_nonneg _
  by_contra! no
  have le := hasSum_le (by
    intro q
    have c := inputSquares_nn u q
    have z := presenceCost_nn u v q
    have d := uncovered_nn u q
    rw [bandWeight]
    split
    · rename_i l
      split
      · exact (gain_bound u q).trans (by
          apply le_add_of_le_of_nonneg (le_add_of_nonneg_right _) _ <;> positivity)
      · rename_i off
        rw [zero_add]
        by_cases ok : Supplied u v q N M 4
        · have g := ok.spread.grows
          have high := le_of_not_gt (fun h => no q off l ⟨ok,h⟩)
          have cover : sameSide u q ≤ uncovered u q := by
            rw [uncovered,if_pos g]; exact le_max_left ..
          apply le_add_of_nonneg_of_le (by positivity)
          rw [mul_assoc (2:ℝ), mul_left_comm (2:ℝ)]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) l 2)
            ((sub_le_self _ (by positivity)).trans (high.trans (by gcongr))) g.le (by positivity)
        · exact le_add_of_le_of_nonneg (le_of_not_gt ok) (by positivity)
    · rw [zero_mul]
      split <;> positivity) (bandGain_sum N u) ((first.add second).add third)
  have a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size : (F.card:ℝ) ≤ N)
    (show 0 ≤ energy u * slopeSize u by positivity)
  unfold donorCost at rise
  linarith only [le,a,rise]

end
end APulso.Brocot
