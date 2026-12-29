import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Compactness.Compact

/-! A finite family of histories can be chosen before the forbidden
names are specified. A history uses finitely many names. The forbidden
set may be infinite, with a bound on all finite partial costs. -/

namespace APulso.RelayMenu
open Set

variable {Key Witness : Type*}

/-- Read the coordinates of a Boolean product as a set of names. -/
private def marked (u : Key → Bool) : Set Key := {k | u k = true}

private theorem cylinder (S : Finset Key) (b : Bool) :
    IsOpen {u : Key → Bool | ∀ k ∈ S, u k = b} := by
  have eq : {u : Key → Bool | ∀ k ∈ S, u k = b} = ⋂ k ∈ S, {u | u k = b} := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter]
  rw [eq]
  exact isOpen_biInter_finset fun k _ =>
    (isOpen_discrete ({b} : Set Bool)).preimage
      (continuous_apply (A := fun _ : Key => Bool) k)

/-- A violation is witnessed by finitely many coordinates equal to true. -/
private theorem compact (test : Finset Key → Prop) :
    IsCompact {u : Key → Bool | ∀ S : Finset Key, ↑S ⊆ marked u → test S} := by
  apply IsClosed.isCompact
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro u hu
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hu
  obtain ⟨S, included, fails⟩ := hu
  refine ⟨_, ?_, cylinder S true, fun k hk => included hk⟩
  intro v hv pass
  exact fails (pass S fun k hk => hv k hk)

/-- A general form for restrictions tested on every finite subset.
The returned witnesses all belong to the given set of successes. -/
theorem finite_family (test : Finset Key → Prop) (names : Witness → Finset Key)
    (success : Set Witness)
    (choose : ∀ F : Set Key, (∀ S : Finset Key, ↑S ⊆ F → test S) →
      ∃ h ∈ success, Disjoint F (names h : Set Key)) :
    ∃ menu : Finset Witness, ↑menu ⊆ success ∧
      ∀ F : Set Key, (∀ S : Finset Key, ↑S ⊆ F → test S) →
        ∃ h ∈ menu, Disjoint F (names h : Set Key) := by
  classical
  let U (h : Witness) := {u : Key → Bool | ∀ k ∈ names h, u k = false}
  have covers : {u : Key → Bool | ∀ S : Finset Key, ↑S ⊆ marked u → test S} ⊆
      ⋃ h ∈ success, U h := by
    intro u hu
    obtain ⟨h, ok, free⟩ := choose (marked u) hu
    refine mem_iUnion₂.mpr ⟨h, ok, fun k hk => Bool.eq_false_iff.mpr fun yes => ?_⟩
    exact disjoint_left.mp free yes hk
  obtain ⟨A, ok, fin, cover⟩ := (compact test).elim_finite_subcover_image
    (fun h _ => cylinder (names h) false) covers
  refine ⟨fin.toFinset, fun h hh => ok (fin.mem_toFinset.mp hh), fun F valid => ?_⟩
  let u (k : Key) := decide (k ∈ F)
  have eq : marked u = F := by ext k; simp [marked, u]
  obtain ⟨h, ha, free⟩ := mem_iUnion₂.mp (cover (a := u) (by
    change ∀ S : Finset Key, ↑S ⊆ marked u → test S
    rwa [eq]))
  refine ⟨h, fin.mem_toFinset.mpr ha, disjoint_left.mpr fun k hk used => ?_⟩
  exact Bool.eq_false_iff.mp (free k used) (by simpa [u] using hk)

/-- A fixed finite menu suffices for all forbidden sets of cost at most B.
There is no cardinality bound on the forbidden set or the space of names. -/
theorem budget (w : Key → ℝ) (B : ℝ) (names : Witness → Finset Key)
    (success : Set Witness)
    (choose : ∀ F : Set Key, (∀ S : Finset Key, ↑S ⊆ F → ∑ k ∈ S, w k ≤ B) →
      ∃ h ∈ success, Disjoint F (names h : Set Key)) :
    ∃ menu : Finset Witness, ↑menu ⊆ success ∧
      ∀ F : Set Key, (∀ S : Finset Key, ↑S ⊆ F → ∑ k ∈ S, w k ≤ B) →
        ∃ h ∈ menu, Disjoint F (names h : Set Key) :=
  finite_family (fun S => ∑ k ∈ S, w k ≤ B) names success choose

end APulso.RelayMenu
