import APulso.ResidueBases
import APulso.ResidueShare

/-! Count occupied children within any chosen part of the current graph.
A split must pass in every prescribed base, with its siblings drawn
from that same part. -/

namespace APulso.ResidueNow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime RelayOrders RelayPositive RelayInterval SquarePacking SquareWeights Finset
open scoped Classical
noncomputable section

def shorter (J : Finset Order) (k : Lattice) : Set Lattice :=
  ↑((J.filter fun e => e.1 = k).image short)

def Branches (B : Finset ℕ) (D : ℕ) (J : Finset Order) (e : Order) : Prop :=
  ∀ b ∈ B, ¬ResidueTree.Sparse b 2 D (shorter J e.1) (short e)

variable {B : Finset ℕ} {x : State} {Q : Set Lattice} {J G : Finset Order} {L α ε : ℝ}

theorem sparse (hb : ∀ b ∈ B, 2 ≤ b) (D : ℕ) (h : Kept x Q G L α) (sub : J ⊆ G)
    (k : Lattice) :
    ResidueCount.Sparse ((J.filter fun e => ¬Branches B D J e).filter fun e => e.1 = k)
      (fun e => length (short e)) (ResidueBases.cost B 2 D) := by
  intro r _ P hp ball
  have info (e : Order) (he : e ∈ P) : (e ∈ J ∧ ¬Branches B D J e) ∧ e.1 = k := by
    simpa only [mem_filter] using hp he
  rcases P.eq_empty_or_nonempty with rfl | ⟨e,he⟩
  · simpa using mul_nonneg (ResidueBases.cost_pos hb 2 D).le (sq_nonneg r)
  have hr := (short_one h (sub (info e he).1.1)).trans (ball e he)
  have inj : Set.InjOn short ↑P := by
    intro u hu v hv eq
    exact ends_inj h.oriented (sub (info u hu).1.1) (sub (info v hv).1.1)
      (Prod.ext eq ((info u hu).2.trans (info v hv).2.symm))
  rw [← card_image_of_injOn inj]
  refine ResidueBases.count (S := shorter J k) hb (by decide) ?_ ?_ hr ?_
  · intro p hmem
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hmem
    exact mem_image_of_mem _ (mem_filter.mpr ⟨(info f hf).1.1, (info f hf).2⟩)
  · intro p hmem
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hmem
    rw [← (info f hf).2]
    simpa only [Branches, not_forall, exists_prop, not_not] using (info f hf).1.2
  · intro p hmem
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hmem
    exact ball f hf

/-- Uniform in the choice of the subfamily J, even if J depends on
the values at this date and the history of each shorter input. -/
theorem threshold (hb : ∀ b ∈ B, 2 ≤ b) (D : ℕ) (ha : 0 < α) (he : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {x : State} {Q : Set Lattice} {G J : Finset Order} {L : ℝ},
      L₀ ≤ L → Kept x Q G L α → J ⊆ G →
      (∑ e ∈ J with ¬Branches B D J e, c x e) < ε * ∑ e ∈ G, c x e := by
  obtain ⟨L₀, pos, bound⟩ := ResidueShare.threshold (ResidueBases.cost_pos hb 2 D) ha he
  exact ⟨L₀, pos, fun hL h sub =>
    bound hL h ((filter_subset _ _).trans sub) (sparse hb D h sub)⟩

end
end APulso.ResidueNow
