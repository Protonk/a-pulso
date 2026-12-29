import APulso.ResidueBases
import APulso.ResidueQuadratic

/-! Select ordered inputs whose shorter key passes a sparse path test
in the original set at that date. Only membership on the open interval
has to be measurable. The shorter input set may be infinite. -/

namespace APulso.ResidueMask
open Toromi.Sobolev SquarePacking ResidueTree Set
open RelayMotion (Mask)
open scoped Classical
noncomputable section

/-- Count distinct shorter keys. In an equal-length split each order
contributes its own transported key. -/
def shorter (T : Set Lattice) (k : Lattice) : Set Lattice :=
  (fun q => short (k,q)) '' T

/-- A single base witnessing sparsity in the original fiber suffices
to keep an order. On ties the two orders may give different answers. -/
def thin (B : Finset ℕ) (d D : ℕ) (S : Mask) : Mask :=
  fun r k => {q ∈ S r k | ∃ b ∈ B, Sparse b d D (shorter (S r k) k) (short (k,q))}

variable {S : Mask} {s t : ℝ} {B : Finset ℕ}

theorem subset (B : Finset ℕ) (d D : ℕ) (S : Mask) (r : ℝ) (k : Lattice) :
    thin B d D S r k ⊆ S r k := fun _ h => h.1

private theorem image {T : ℝ → Set Lattice} (h : Measurable T) (f : Lattice → Lattice) :
    Measurable fun r => f '' T r := by
  apply measurable_set_iff.mpr
  intro p
  change Measurable fun r => ∃ q ∈ T r, f q = p
  exact Measurable.exists fun q => (measurable_set_iff.mp h q).and measurable_const

/-- Since ncard is zero on infinite sets, its strict upper level set
lies inside the countable family of finite subsets of the lattice. -/
private theorem above (n : ℕ) : Measurable fun A : Set Lattice => n < A.ncard := by
  apply measurableSet_setOfPred.mp
  apply Set.Countable.measurableSet
  apply Set.Countable.ofPred_finite.mono
  intro A h
  change A.Finite
  by_contra bad
  exact (show n < A.ncard from h).not_ge ((Set.Infinite.ncard bad).le.trans (Nat.zero_le _))

private theorem branching {T : ℝ → Set Lattice} (h : Measurable T) (b d : ℕ) (p : Lattice)
    (m : ℕ) : Measurable fun r => wide b d (T r) p m := by
  have hm : Measurable fun r => {q ∈ T r | residue b m q = residue b m p} :=
    measurable_set_iff.mpr fun q => (measurable_set_iff.mp h q).and measurable_const
  exact (above (b^d)).comp (image hm (residue b (m+1)))

theorem sparse {T : ℝ → Set Lattice} (h : Measurable T) (b d D : ℕ) (p : Lattice) :
    Measurable fun r => Sparse b d D (T r) p := by
  unfold Sparse
  apply Measurable.forall
  intro n
  have hm : Measurable fun r => (Finset.range n).filter (wide b d (T r) p) := by
    apply measurable_finset_iff.mpr
    intro m
    simp only [Finset.mem_filter]
    exact measurable_const.and (branching h b d p m)
  exact (Measurable.of_discrete (f := fun F : Finset ℕ => F.card ≤ D)).comp hm

/-- Restrict the original mask to the interior before testing the
classes. At an interior date this keeps the entire original fiber. -/
theorem measurable (B : Finset ℕ) (d D : ℕ)
    (meas : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ S r k}) (k q : Lattice) :
    MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ thin B d D S r k} := by
  let T := fun r => RelayMotion.interior S s t r k
  have h : Measurable T :=
    measurable_set_iff.mpr fun p => measurableSet_setOfPred.mp (meas k p)
  have h' : Measurable fun r => shorter (T r) k := image h _
  have test : Measurable fun r => q ∈ T r ∧
      ∃ b ∈ B, Sparse b d D (shorter (T r) k) (short (k,q)) :=
    (measurable_set_iff.mp h q).and (Measurable.exists fun b =>
      measurable_const.and (sparse h' b d D (short (k,q))))
  convert test.setOf using 1
  ext r
  by_cases hr : r ∈ Ioo s t <;>
    simp only [thin, T, RelayMotion.interior, mem_ofPred_eq, ofPred_mem_eq, hr, true_and, false_and]

private theorem selected (hb : ∀ b ∈ B, 2 ≤ b) {d : ℕ} (hd : d ≤ 3)
    (D : ℕ) (S : Mask) (r : ℝ) (k : Lattice) (R : ℝ) (hr : 1 ≤ R)
    (P : Finset Lattice)
    (cover : ∀ p ∈ P, length p ≤ R ∧ ∃ q ∈ thin B d D S r k, short (k,q) = p) :
    (P.card : ℝ) ≤ ResidueBases.cost B d D * R^d := by
  refine ResidueBases.count (S := shorter (S r k) k) hb hd ?_ ?_ hr
    (fun p hp => (cover p hp).1)
  · intro p hp
    obtain ⟨q,hq,eq⟩ := (cover p hp).2
    exact ⟨q,hq.1,eq⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := (cover p hp).2
    exact hq.2

theorem linear (hb : ∀ b ∈ B, 2 ≤ b) (D : ℕ) (S : Mask) (r : ℝ) :
    ResidueSource.Linear (thin B 1 D S r) (ResidueBases.cost B 1 D) := by
  intro k R hr P cover
  simpa only [pow_one] using selected hb (by decide : 1 ≤ 3) D S r k R hr P cover

theorem quadratic (hb : ∀ b ∈ B, 2 ≤ b) (D : ℕ) (S : Mask) (r : ℝ) :
    ResidueSource.Quadratic (thin B 2 D S r) (ResidueBases.cost B 2 D) :=
  selected hb (by decide : 2 ≤ 3) D S r

theorem selection (hb : ∀ b ∈ B, 2 ≤ b) (D : ℕ)
    (meas : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ S r k}) :
    ResidueSource.Selection (thin B 1 D S) (fun _ => ResidueBases.cost B 1 D) s t :=
  ⟨measurable B 1 D meas, fun r _ => linear hb D S r⟩

theorem quadraticSelection (hb : ∀ b ∈ B, 2 ≤ b) (D : ℕ)
    (meas : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ S r k}) :
    ResidueSource.QuadraticSelection (thin B 2 D S) (fun _ => ResidueBases.cost B 2 D) s t :=
  ⟨measurable B 2 D meas, fun r _ => quadratic hb D S r⟩

end
end APulso.ResidueMask
