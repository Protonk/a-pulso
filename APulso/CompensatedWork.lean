import APulso.DonorTest

/-! How much work can appear in the test without a donor helping?
An ordered transfer out of a non-donor has to be covered by work
received at that same row. Count each such transfer only once. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Finset
noncomputable section

/-- Work sent from p to q while p receives at least as much as it sends. -/
def compensated (u : State) (p q : Lattice) : ℝ :=
  if rowWork u p < 0 then 0 else max (-orderedWork u p q) 0

def compensation (u : State) := ∑' p, ∑' q, compensated u p q

theorem compensated_nn (u : State) (p q : Lattice) : 0 ≤ compensated u p q := by
  unfold compensated
  split <;> simp

theorem compensated_summable (u : State) :
    Summable (Function.uncurry (compensated u)) := by
  refine Summable.of_nonneg_of_le (fun _ => compensated_nn ..) ?_ (orderedWork_summable u).abs
  rintro ⟨p,q⟩
  change compensated u p q ≤ |orderedWork u p q|
  unfold compensated
  split
  · exact abs_nonneg _
  · exact max_le (neg_le_abs _) (abs_nonneg _)

theorem compensated_paid (u : State) (p : Lattice) :
    (∑' q, compensated u p q) ≤ ∑' q, max (orderedWork u p q) 0 := by
  have ho := orderedWork_sum u p
  have hs := (compensated_summable u).prod_factor p
  by_cases hd : rowWork u p < 0
  · simp only [compensated,if_pos hd,tsum_zero]
    exact tsum_nonneg fun _ => le_max_right ..
  have total : HasSum (fun q => max (orderedWork u p q) 0)
      ((∑' q, compensated u p q) + rowWork u p) := by
    apply (hs.hasSum.add ho).congr_fun
    intro q
    change _ = compensated u p q + orderedWork u p q
    rw [compensated,if_neg hd]
    simp only [max_def]
    split_ifs <;> linarith
  rw [total.tsum_eq]
  exact le_add_of_nonneg_right (le_of_not_gt hd)

/-- Charge a transfer at its source if the transporting row is a donor,
and at its destination otherwise. Reversing the indices preserves this
decision, so the reassignment is an involution. -/
private def assign (u : State) (z : Lattice × Lattice) :=
  if rowWork u (z.1-z.2) < 0 then z else z.swap

private def assignment (u : State) : (Lattice × Lattice) ≃ (Lattice × Lattice) :=
  (show Function.Involutive (assign u) from by
    rintro ⟨q,p⟩
    by_cases h : rowWork u (q-p) < 0
    · simp [assign,h]
    · have r : ¬rowWork u (p-q) < 0 := by rwa [← neg_sub q p,rowWork_neg]
      simp [assign,h,r]).toPerm

def assigned (u : State) (q : Lattice) : ℝ :=
  ∑' p, Function.uncurry (compensated u) (assignment u (q,p))

theorem assigned_nn (u : State) (q : Lattice) : 0 ≤ assigned u q :=
  tsum_nonneg fun _ => compensated_nn ..

theorem assigned_sum (u : State) : HasSum (assigned u) (compensation u) := by
  have h := compensated_summable u
  have t := (assignment u).summable_iff.mpr h
  change HasSum (assigned u) (∑' p, ∑' q, Function.uncurry (compensated u) (p,q))
  rw [← h.tsum_prod]
  rw [((assignment u).tsum_eq (Function.uncurry (compensated u))).symm.trans t.tsum_prod]
  exact t.prod.hasSum

theorem sameSide_le_assigned {u : State} {q : Lattice} (h : 0 ≤ rowWork u q) :
    sameSide u q ≤ assigned u q := by
  have hs := ((assignment u).summable_iff.mpr (compensated_summable u)).prod_factor q
  refine hasSum_le ?_ (sameSide_sum u q) hs.hasSum
  intro p
  change _ ≤ Function.uncurry (compensated u) (assign u (q,p))
  simp only [assign,donorPart,Function.uncurry,Prod.swap_prod_mk]
  by_cases d : rowWork u (q-p) < 0
  · rw [if_pos d, if_pos d, compensated, if_neg (not_lt.mpr h)]
    split <;> simp
  · rw [if_neg d, if_neg d, compensated, orderedWork_swap u p q]
    split <;> simp

/-- Retain only the positive part of the discrepancy at growing rows. -/
def uncovered (u : State) (q : Lattice) : ℝ :=
  if 0 < gain u q then max (sameSide u q) 0 else 0

def uncoveredTotal (u : State) := ∑' q, uncovered u q

theorem uncovered_nn (u : State) (q : Lattice) : 0 ≤ uncovered u q := by
  unfold uncovered
  split <;> simp

theorem uncovered_le (u : State) (q : Lattice) : uncovered u q ≤ assigned u q := by
  unfold uncovered
  split
  · rename_i h
    have r : 0 < rowWork u q := h.trans_le (sub_le_self _ (by positivity))
    exact max_le (sameSide_le_assigned r.le) (assigned_nn ..)
  · exact assigned_nn ..

theorem uncovered_sum (u : State) : HasSum (uncovered u) (uncoveredTotal u) :=
  (Summable.of_nonneg_of_le (uncovered_nn u) (uncovered_le u) (assigned_sum u).summable).hasSum

theorem uncovered_total_le (u : State) : uncoveredTotal u ≤ compensation u :=
  hasSum_le (uncovered_le u) (uncovered_sum u) (assigned_sum u)

/-- A small total budget suffices even when the recipient is unknown. -/
theorem some_donor_helps {u : State} (S : Finset Lattice)
    (grow : ∀ q ∈ S, 0 < gain u q) (more : compensation u < ∑ q ∈ S, rowWork u q) :
    ∃ q ∈ S, ∃ k, rowWork u k < 0 ∧ 0 < effect u k u.val q := by
  by_contra! no
  have le : (∑ q ∈ S, rowWork u q) ≤ ∑ q ∈ S, assigned u q := by
    apply sum_le_sum
    intro q hq
    have r : 0 < rowWork u q := (grow q hq).trans_le (sub_le_self _ (by positivity))
    apply le_trans _ (sameSide_le_assigned r.le)
    by_contra! lt
    obtain ⟨k,hk,helps⟩ := donor_of_sameSide_lt lt
    exact (no q hq k hk).not_gt helps
  exact more.not_ge (le.trans (((assigned_sum u).summable.sum_le_tsum S
    fun q _ => assigned_nn u q).trans (assigned_sum u).tsum_eq.le))

end
end APulso.Brocot
