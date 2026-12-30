import APulso.LineSigns
import APulso.LineFeeding
import APulso.LineCrowd

/-! Both signs at one date. Each set escapes a prescribed bound on
the number of outputs, and each individual row beats the cost of
a prescribed number of lines supplying that output. -/

namespace APulso.LineWork
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Finset Filter LineScale Brocot
open scoped Topology Classical
noncomputable section

def allowance (v : State) (C : ℝ) (p : Lattice) :=
  profile 1 v.val p ^ 2 + 16*C * inputSquares v p

structure Side (v : State) (A C σ : ℝ) (F : Finset Lattice) : Prop where
  broad : ¬Thin C F
  each : ∀ p ∈ F, A * allowance v C p < σ * work v p

variable {u g : ℝ → State} {s T A C M σ : ℝ} {F : Finset Lattice} {v : State}

theorem allowance_nn (v : State) {C : ℝ} (hc : 0 ≤ C) (p : Lattice) :
    0 ≤ allowance v C p :=
  add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (inputSquares_nn v p))

theorem allowance_sum (v : State) (C : ℝ) :
    HasSum (allowance v C) ((1+16*C*energy v) * slopeSize v) := by
  rw [add_mul,one_mul,mul_assoc]
  exact (squares v 1 (by decide)).add ((inputSquares_sum v).mul_left _)

private def cap (A C M : ℝ) := (1+128*C*M) + A*(1+16*C*M)

private theorem choose_side (ha : 0 ≤ A) (hc : 0 ≤ C) (hs : |σ| ≤ 1)
    (hv : energy v ≤ M) (large : cap A C M * slopeSize v < ∑ p ∈ F, σ * work v p) :
    ∃ G ⊆ F, Side v A C σ G := by
  let keep (p : Lattice) := A * allowance v C p < σ * work v p
  let G := F.filter keep
  refine ⟨G,filter_subset _ _,?_,fun _ hp => (mem_filter.mp hp).2⟩
  intro thin
  have first : (∑ p ∈ G, σ * work v p) ≤ (1+128*C*M)*slopeSize v := by
    apply (sum_le_sum fun p _ => (le_abs_self _).trans
      (show |σ * work v p| ≤ |work v p| by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs)).trans
    exact (sparse v hc thin).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hv (by positivity)) _) (sq_nonneg _))
  have second : (∑ p ∈ F with ¬keep p, σ * work v p) ≤ A*((1+16*C*M)*slopeSize v) := by
    refine (sum_le_sum fun p hp => le_of_not_gt (mem_filter.mp hp).2).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ ha
    have all := allowance_sum v C
    refine ((all.summable.sum_le_tsum _ (fun p _ => allowance_nn v hc p)).trans_eq
      all.tsum_eq).trans ?_
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hv (by positivity)) _) (sq_nonneg _)
  rw [← sum_filter_add_sum_filter_not F keep,cap,add_mul,mul_assoc A] at large
  exact large.not_ge (add_le_add first second)

/-- No discrepancy at a particular output is assumed. The two
finite selections can be made disjoint at the very same dates. -/
theorem both (h : Run u g s T) (gap : 0 < TerminalMass.gap u g s T)
    (ha : 0 ≤ A) (hc : 0 ≤ C) :
    ∃ᶠ t in 𝓝[<] T, t ∈ Set.Ico s T ∧
      ∃ P N : Finset Lattice, Disjoint P N ∧ Side (u t) A C 1 P ∧ Side (u t) A C (-1) N := by
  let K := cap A C (RelayLate.reserve (u s) g s T)
  refine ((outward h gap K).and_eventually (eventually_mem_set.mpr (Ico_mem_nhdsLT h.lt))).mono ?_
  rintro t ⟨⟨F,big⟩,ht⟩
  obtain ⟨H,disj,back⟩ := opposite (u t) big
  obtain ⟨P,sub,p⟩ := choose_side ha hc (σ := 1) (by norm_num) (h.energy_le ht)
    (F := H) (by simpa only [one_mul] using back)
  obtain ⟨N,inc,n⟩ := choose_side ha hc (σ := -1) (by norm_num) (h.energy_le ht)
    (F := F) (by simpa only [neg_one_mul,sum_neg_distrib] using big)
  exact ⟨ht,P,N,disj.mono sub inc,p,n⟩

end
end APulso.LineWork
