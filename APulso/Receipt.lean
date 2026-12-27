import APulso.BrocotMixed
import APulso.TailExchange

/-! Compare two unforced starts differing only on a finite set of rows.
On the surviving rows the diffusion terms agree. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Finset
open scoped InnerProductSpace
noncomputable section

/-- Change in the half-squared-amplitude rate on surviving rows.
Deleted rows contribute zero to this sum by definition. -/
def outsideReceipt (S : Rows) (u : State) (k : Lattice) : ℝ :=
  if k ∈ S.keys then 0 else rowWork (omitRows S u) k - rowWork u k

theorem outsideReceipt_sum (S : Rows) (u : State) :
    HasSum (outsideReceipt S u) (∑ k ∈ S.keys, rowWork u k) := by
  let delta := fun k : Lattice => rowWork (omitRows S u) k - rowWork u k
  have hu := rowWork_sum_zero u
  have ho := rowWork_sum_zero (omitRows S u)
  have total : HasSum delta 0 := by
    simpa only [sub_zero] using (ho.1.hasSum_iff.mpr ho.2).sub (hu.1.hasSum_iff.mpr hu.2)
  have inside : HasSum (fun k => if k ∈ S.keys then rowWork u k else 0)
      (∑ k ∈ S.keys, rowWork u k) := by
    have h := hasSum_sum (s := S.keys) (fun k _ => hasSum_ite_eq k (rowWork u k))
    simpa only [sum_ite_eq] using h
  have both := total.add inside
  rw [zero_add] at both
  refine both.congr_fun ?_
  intro k
  by_cases hk : k ∈ S.keys
  · have om : rowWork (omitRows S u) k = 0 := by simp [rowWork,omitRows_apply,hk]
    simp [outsideReceipt,delta,hk,om]
  · simp [outsideReceipt,delta,hk]

theorem receipt_exists (S : Rows) (u : State)
    (positive : 0 < ∑ k ∈ S.keys, rowWork u k) :
    ∃ q ∉ S.keys, rowWork u q < rowWork (omitRows S u) q := by
  have sumReceipt := outsideReceipt_sum S u
  have total : 0 < ∑' k, outsideReceipt S u k := by
    rw [sumReceipt.tsum_eq]
    exact positive
  by_contra no
  have nonpos : ∀ k, outsideReceipt S u k ≤ 0 := by
    intro k
    by_cases hk : k ∈ S.keys
    · simp [outsideReceipt, hk]
    · have hle : rowWork (omitRows S u) k - rowWork u k ≤ 0 := by
        by_contra hn
        have hp : 0 < rowWork (omitRows S u) k - rowWork u k := lt_of_not_ge hn
        exact no ⟨k, hk, by linarith⟩
      simpa [outsideReceipt, hk] using hle
  exact (not_le_of_gt total) (tsum_nonpos nonpos)

def Rows.pair (k : Lattice) : Rows where
  keys := {k, -k}
  paired := by
    intro j
    simp only [Finset.mem_insert, Finset.mem_singleton, neg_eq_iff_eq_neg, neg_neg, or_comm]

private theorem rowWork_neg (u : State) (k : Lattice) : rowWork u (-k) = rowWork u k := by
  have bu : admissible (bilinear u.val u.val) := MildState.product_admissible
    u.property.1 u.property.1
    (convolution_converges (lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2)
      (lower_order u.property.1.1 (by decide : 1 ≤ 5) u.property.2))
  have inner_conj (x y : CVec) :
      inner ℂ (conjVec x) (conjVec y) = star (inner ℂ x y) := by
    simp [PiLp.inner_apply, conjVec, Fin.sum_univ_three, RCLike.inner_apply, mul_comm]
  change (inner ℂ (u.val (-k)) (bilinear u.val u.val (-k))).re = _
  rw [u.property.1.2.1 k, bu.2.1 k, inner_conj]
  exact Complex.conj_re _

theorem pair_sum (u : State) (k : Lattice) :
    ∑ j ∈ (Rows.pair k).keys, rowWork u j = 2 * rowWork u k := by
  change (∑ j ∈ ({k, -k} : Finset Lattice), rowWork u j) = _
  by_cases h : k = -k
  · have z : k = 0 := by
      rcases k with ⟨a,b,c⟩
      change (a, b, c) = (-a, -b, -c) at h
      simp only [Prod.mk.injEq] at h
      change (a,b,c) = ((0:ℤ),0,0)
      simp only [Prod.mk.injEq]
      omega
    subst k
    simp [rowWork,u.property.1.1]
  rw [sum_pair h,rowWork_neg,two_mul]

theorem single_row_receipt (u : State) (k : Lattice) (positive : 0 < rowWork u k) :
    ∃ q ∉ (Rows.pair k).keys, rowWork u q < rowWork (omitRows (Rows.pair k) u) q := by
  apply receipt_exists
  rw [pair_sum]
  positivity

end
end APulso.Brocot
