import APulso.ResidueReceipt
import APulso.ResidueNow

/-! Exclude current edges by the earlier receipts of their shorter
inputs. Then count children entirely inside what is left. -/

namespace APulso.ResidueBridge
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
open RelayRoots RelayMarks RelayInterval RelayOrders RelayPositive SquarePacking
open RelayMotion (Mask received)
open scoped Classical
noncomputable section
open ResidueReceipt Finset

variable {u : ℝ → State} {s t θ η M δ L α A ε : ℝ} {d : ℕ} {K : Mask → Prop}
  {G F : Finset Order}

theorem marked_short {x : State} {Q : Set Lattice} {e : Order}
    (h : Kept x Q G L α) (he : e ∈ G) : short e ∈ Q := by
  rcases short_cases e with a|a <;> rw [a.1]
  · exact (h.membership e he).2.1
  · exact (h.membership e he).2.2

/-- Charge an input once, even when it occurs in many current splits. -/
theorem charge (h : Kept (u t) (marked u s θ η M d t) G L α) (sub : F ⊆ G)
    (hd : 0 < d) (ht : 0 < θ) (hδ : 0 < δ) (bound : Bound u s t K A)
    (bad : ∀ e ∈ F, ¬Small u s t K δ (receipt u s θ η M d t) (short e)) :
    (δ * θ * (∑ e ∈ F, c (u t) e))^2 ≤ 52 * A * Z (u t)^2 := by
  let J := receipt u s θ η M d t
  have pass : ∀ p ∈ F.image short, θ * ‖(u t).val p‖ ≤ J p := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact (passed hd (marked_short h (sub he))).le
  have paid := bound.inputs ht hδ _ pass (by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact bad e he)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (ResidueInput.mass h sub) (sq_nonneg (δ*θ))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left paid (by norm_num : (0:ℝ) ≤ 52)) (sq_nonneg _))

theorem share (h : Kept (u t) (marked u s θ η M d t) G L α) (sub : F ⊆ G)
    (hd : 0 < d) (ht : 0 < θ) (hδ : 0 < δ) (bound : Bound u s t K A)
    (ha : 0 < α) (he : 0 < ε) (small : 52 * A ≤ (δ * θ * ε * α)^2)
    (bad : ∀ e ∈ F, ¬Small u s t K δ (receipt u s θ η M d t) (short e)) :
    (∑ e ∈ F, c (u t) e) < ε * ∑ e ∈ G, c (u t) e := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ δ * θ by positivity)
  have hn := Z_nn (u t)
  calc
    _ ≤ δ * θ * ε * α * Z (u t) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow (δ * θ * ε * α)]
      exact (charge h sub hd ht hδ bound bad).trans (mul_le_mul_of_nonneg_right small (sq_nonneg _))
    _ = δ * θ * (ε * (α * Z (u t))) := by ring
    _ < _ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h.big he) (by positivity)

/-- First restrict the family by its history. Every occupied child
used next will have passed that same restriction. -/
def keep (F : Finset Order) (u : ℝ → State) (s t : ℝ) (K : Mask → Prop) (δ : ℝ)
    (J : Lattice → ℝ) : Finset Order :=
  F.filter fun e => Small u s t K δ J (short e)

variable {B : Finset ℕ} {D : ℕ}

/-- Test the branching within the restricted family. The exceptional
share is measured against the graph before that restriction. -/
theorem together (h : Kept (u t) (marked u s θ η M d t) G L α) (sub : F ⊆ G)
    (hd : 0 < d) (ht : 0 < θ) (hδ : 0 < δ) (bound : Bound u s t K A)
    (ha : 0 < α) (he : 0 < ε) (small : 52 * A ≤ (δ * θ * ε * α)^2)
    (now : ∀ J ⊆ G, (∑ e ∈ J with ¬ResidueNow.Branches B D J e, c (u t) e) <
      ε * ∑ e ∈ G, c (u t) e) :
    let J := keep F u s t K δ (receipt u s θ η M d t)
    (∑ e ∈ F, c (u t) e) - 2 * ε * (∑ e ∈ G, c (u t) e) <
      ∑ e ∈ J with ResidueNow.Branches B D J e, c (u t) e := by
  let good := fun e => Small u s t K δ (receipt u s θ η M d t) (short e)
  let J := F.filter good
  have before := share h ((filter_subset (fun e => ¬good e) F).trans sub) hd ht hδ
    bound ha he small (fun _ hm => (mem_filter.mp hm).2)
  have first := sum_filter_add_sum_filter_not F good (c (u t))
  have after := now J ((filter_subset _ _).trans sub)
  have second := sum_filter_add_sum_filter_not J (ResidueNow.Branches B D J) (c (u t))
  change (∑ e ∈ J, c (u t) e) + _ = _ at first
  change _ < ∑ e ∈ J with ResidueNow.Branches B D J e, c (u t) e
  linarith only [before, first, after, second]

end
end APulso.ResidueBridge
