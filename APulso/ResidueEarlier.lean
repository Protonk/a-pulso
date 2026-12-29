import APulso.ResidueMask
import APulso.ResidueRemainder
import APulso.ResidueReceipt

/-! The actual receipt uses both orders of each eligible pair.
Where the lengths tie, one of the two possible shorter keys suffices.
Measure the survivors with the original sign and heat kernel. -/

namespace APulso.ResidueEarlier
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
open RelayRoots RelayMarks RelayInterval RelayOrders RelayPositive SquarePacking
open RelayMotion (Mask received)
open scoped Classical
noncomputable section
open Brocot ResidueReceipt

def survivors (B : Finset ℕ) (a D : ℕ) (S : Mask) : Mask :=
  ResidueRemainder.remaining S (ResidueMask.thin B a D S)

def contribution (B : Finset ℕ) (a D : ℕ) (u : ℝ → State)
    (s θ η M : ℝ) (d : ℕ) (t : ℝ) (k : Lattice) : ℝ :=
  ResidueRemainder.signed u (survivors B a D (ResidueEligible.mask u s θ η M d t)) s t k

variable {u : ℝ → State} {f : ℝ → Coeffs} {s t θ η M δ : ℝ} {B : Finset ℕ}
  {d D a : ℕ} {k q : Lattice}

/-- Each surviving pair has one representative that works in every base. -/
theorem witness {S : Mask} {r : ℝ} (rev : q ∈ S r k → k-q ∈ S r k)
    (h : q ∈ survivors B a D S r k) :
    ∃ j, (j = q ∨ j = k-q) ∧ j ∈ S r k ∧
      ∀ b ∈ B, ¬ResidueTree.Sparse b a D (ResidueMask.shorter (S r k) k) (short (k,j)) := by
  by_cases bad : q ∈ ResidueMask.thin B a D S r k
  · exact ⟨k-q, Or.inr rfl, rev h.1, fun b hb thin =>
      h.2 ⟨bad, rev h.1, b, hb, thin⟩⟩
  exact ⟨q, Or.inl rfl, h.1, fun b hb thin => bad ⟨h.1, b, hb, thin⟩⟩

theorem lower (arc : Arc u f s t) (st : s ≤ t) (hM : 0 ≤ M)
    (mem : k ∈ marked u s θ η M d t)
    (cheap : received u (ResidueMask.thin B a D (ResidueEligible.mask u s θ η M d t)) s t k <
      δ * receipt u s θ η M d t k) :
    (1-η-δ) * receipt u s θ η M d t k < contribution B a D u s θ η M d t k := by
  have h := ResidueRemainder.bound arc st hM mem
    (ResidueMask.measurable B a D (ResidueEligible.measurable arc hM θ η d))
  unfold contribution survivors
  linarith only [h, cheap]

theorem linear (hb : ∀ b ∈ B, 2 ≤ b) (arc : Arc u f s t) (st : s ≤ t) (hM : 0 ≤ M)
    (mem : k ∈ marked u s θ η M d t)
    (small : Small u s t (ResidueReceipt.linear (fun _ => ResidueBases.cost B 1 D) s t)
      δ (receipt u s θ η M d t) k) :
    (1-η-δ) * receipt u s θ η M d t k < contribution B 1 D u s θ η M d t k :=
  lower arc st hM mem
    (small _ (ResidueMask.selection hb D (ResidueEligible.measurable arc hM θ η d)))

theorem quadratic (hb : ∀ b ∈ B, 2 ≤ b) (arc : Arc u f s t) (st : s ≤ t) (hM : 0 ≤ M)
    (mem : k ∈ marked u s θ η M d t)
    (small : Small u s t (ResidueReceipt.quadratic (fun _ => ResidueBases.cost B 2 D) s t)
      δ (receipt u s θ η M d t) k) :
    (1-η-δ) * receipt u s θ η M d t k < contribution B 2 D u s θ η M d t k :=
  lower arc st hM mem
    (small _ (ResidueMask.quadraticSelection hb D (ResidueEligible.measurable arc hM θ η d)))

end
end APulso.ResidueEarlier
