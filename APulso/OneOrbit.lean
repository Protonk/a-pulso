import APulso.OrbitSizes
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The four lists of cycle lengths leave only one possible size
for a nonempty orbit. -/

namespace APulso.Incidence

theorem one_orbit {G Y : Type*} [Group G] [Fintype Y] [Nonempty Y] [MulAction G Y]
    (bound : Fintype.card Y ≤ 16745)
    (sizes : ∀ x : Y, CommonSize orbitLengths (MulAction.orbit G x).ncard) :
    (∀ x y : Y, ∃ σ : G, σ • x = y) ∧ Fintype.card Y = 16745 := by
  have count (x : Y) : (MulAction.orbit G x).ncard = 16745 :=
    (orbit_size (sizes x)).resolve_left (Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self x))
  have full (x : Y) : MulAction.orbit G x = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rwa [count,Set.ncard_univ,Nat.card_eq_fintype_card]
  constructor
  · intro x y
    rw [← MulAction.mem_orbit_iff,full]
    exact Set.mem_univ _
  obtain ⟨x⟩ := ‹Nonempty Y›
  simpa only [full,Set.ncard_univ,Nat.card_eq_fintype_card] using count x

theorem others43_indivisible : ∀ n ∈ others43, ¬ 43 ∣ n := by decide

theorem coprime43 : Nat.Coprime 43 16745 := by decide

variable {Y K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Normalize one entry to one. Eigenvectors on the same eigenline
then agree, so a distinguishing list of entries forces distinct labels. -/
theorem independent_evaluations (T : Module.End K V) (c : Y → K) (v : Y → V)
    (one : V →ₗ[K] K) (normalized : ∀ y, one (v y) = 1)
    (distinct : Function.Injective v) (eigen : ∀ y, T (v y) = c y • v y)
    (simple : ∀ a b, c a = c b → ∃ t : K, v a = t • v b) : LinearIndependent K v := by
  have inj : Function.Injective c := by
    intro a b eq
    obtain ⟨t,ht⟩ := simple a b eq
    have z := congrArg one ht
    rw [map_smul,normalized,normalized,smul_eq_mul,mul_one] at z
    exact distinct (ht.trans (by rw [← z,one_smul]))
  apply T.eigenvectors_linearIndependent' c inj
  intro y
  refine ⟨Module.End.mem_eigenspace_iff.mpr (eigen y),?_⟩
  intro zero
  have h := normalized y
  simp [zero] at h

/-- Once the orbit fills the dimension bound, any nonzero linear
functional survives on at least one evaluation. -/
theorem orbit_spans {G : Type*} [Group G] [Fintype Y] [Nonempty Y] [MulAction G Y]
    [FiniteDimensional K V] {v : Y → V} (independent : LinearIndependent K v)
    (dimension : Module.finrank K V = 16745)
    (sizes : ∀ x : Y, CommonSize orbitLengths (MulAction.orbit G x).ncard) :
    (∀ x y : Y, ∃ σ : G, σ • x = y) ∧ ∀ L : V →ₗ[K] K, L ≠ 0 → ∃ x, L (v x) ≠ 0 := by
  obtain ⟨move,count⟩ := one_orbit (independent.fintype_card_le_finrank.trans_eq dimension) sizes
  refine ⟨move,?_⟩
  intro L ne
  by_contra! zero
  have all := independent.span_eq_top_of_card_eq_finrank' (count.trans dimension.symm)
  have vanish : Submodule.span K (Set.range v) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact zero x
  rw [all,top_le_iff] at vanish
  exact ne (LinearMap.ker_eq_top.mp vanish)

end APulso.Incidence
