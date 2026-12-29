import APulso.ResidueBridge
import APulso.ResidueEarlier
import APulso.Squares

/-! The same subfamily supplies both the current branching and the
signed earlier receipts at each of the shorter keys used to count it. -/

namespace APulso.ResidueMotion
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
open RelayRoots RelayMarks RelayInterval RelayOrders RelayPositive SquarePacking
open RelayMotion (Mask received)
open scoped Classical
noncomputable section
open Brocot ResidueReceipt ResidueBridge

/-- Use one family J for every base. All its edges have the earlier
receipt property. The present count is made entirely inside J. -/
def Both (B : Finset ℕ) (n a : ℕ) (u : ℝ → State) (s t θ η M : ℝ) (d : ℕ)
    (δ ρ ε : ℝ) (G F : Finset Order) : Prop :=
  ∃ J ⊆ F, (∀ e ∈ J, (1-η-δ) * receipt u s θ η M d t (short e) <
      ResidueEarlier.contribution B a n u s θ η M d t (short e)) ∧
    (1-ρ-2*ε) * (∑ e ∈ G, c (u t) e) <
      ∑ e ∈ J with ResidueNow.Branches B n J e, c (u t) e

variable {u : ℝ → State} {f : ℝ → Coeffs} {s t θ η M δ ρ ε L α A : ℝ}
  {B : Finset ℕ} {n a d : ℕ} {G F : Finset Order} {K : Mask → Prop}

/-- For a family of selections prove just the cost and the signed
lower bound. The remaining argument works for either exponent. -/
theorem both (h : Kept (u t) (marked u s θ η M d t) G L α) (sub : F ⊆ G)
    (large : (1-ρ) * (∑ e ∈ G, c (u t) e) < ∑ e ∈ F, c (u t) e)
    (hd : 0 < d) (ht : 0 < θ) (hδ : 0 < δ) (ha : 0 < α) (he : 0 < ε)
    (now : ∀ J ⊆ G, (∑ e ∈ J with ¬ResidueNow.Branches B n J e, c (u t) e) <
      ε * ∑ e ∈ G, c (u t) e)
    (bound : Bound u s t K A) (small : 52 * A ≤ (δ * θ * ε * α)^2)
    (prior : ∀ k ∈ marked u s θ η M d t,
      Small u s t K δ (receipt u s θ η M d t) k →
        (1-η-δ) * receipt u s θ η M d t k <
          ResidueEarlier.contribution B a n u s θ η M d t k) :
    Both B n a u s t θ η M d δ ρ ε G F := by
  refine ⟨keep F u s t K δ (receipt u s θ η M d t), Finset.filter_subset _ _, ?_, ?_⟩
  · intro e he
    obtain ⟨mem, good⟩ := Finset.mem_filter.mp he
    exact prior _ (marked_short h (sub mem)) good
  refine lt_trans ?_ (together h sub hd ht hδ bound ha he small now)
  linarith only [large]

/-- The extra integral needed to obtain the very same threshold
at the two generations of outputs. -/
def extra (B : Finset ℕ) (n : ℕ) (u : ℝ → State) (s t : ℝ) : ℝ :=
  32 * ∫ r in s..t, ResidueBases.cost B 2 n * X (u r) * slopeSize (u r)

theorem on_arc (hb : ∀ b ∈ B, 2 ≤ b) (arc : Arc u f s t) (st : s ≤ t)
    (h : Kept (u t) (marked u s θ η M d t) G L α) (sub : F ⊆ G)
    (large : (1-ρ) * (∑ e ∈ G, c (u t) e) < ∑ e ∈ F, c (u t) e)
    (hd : 0 < d) (ht : 0 < θ) (hδ : 0 < δ) (ha : 0 < α) (he : 0 < ε) (hm : 0 ≤ M)
    (now : ∀ J ⊆ G, (∑ e ∈ J with ¬ResidueNow.Branches B n J e, c (u t) e) <
      ε * ∑ e ∈ G, c (u t) e)
    (small : 52 * (16 * RelayMotion.bill u (fun _ => ResidueBases.cost B 1 n) s t) ≤
      (δ * θ * ε * α)^2) :
    Both B n 1 u s t θ η M d δ ρ ε G F ∧
    (52 * extra B n u s t ≤ (δ * θ * ε * α)^2 → Both B n 2 u s t θ η M d δ ρ ε G F) := by
  have source := linear_bound arc st
    (fun _ _ => (ResidueBases.cost_pos hb 1 n).le)
    ((((RelayLate.energy_cont arc).const_mul _).mul arc.slope_cont).intervalIntegrable_of_Icc st)
  have second := quadratic_bound arc st
    (fun _ _ => (ResidueBases.cost_pos hb 2 n).le)
    ((((RelayOpen.X_cont arc).const_mul _).mul arc.slope_cont).intervalIntegrable_of_Icc st)
  exact ⟨both h sub large hd ht hδ ha he now source small
      (fun _ mem => ResidueEarlier.linear hb arc st hm mem),
    fun cost => both h sub large hd ht hδ ha he now second cost
      (fun _ mem => ResidueEarlier.quadratic hb arc st hm mem)⟩

end
end APulso.ResidueMotion
