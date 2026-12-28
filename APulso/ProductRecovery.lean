import APulso.LaunchProducts
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A finite test on the measurement map suffices even when that map
has a kernel. A uniform bound follows for errors in the derivatives. -/

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows Set
noncomputable section
variable {m N : ℕ}

def block (g : Table m) (r : Fin 5 → Fin (m+1)) (c : Fin 5 → Fin (2*m+1)) :
    Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => g (r i) (c j)

def Small (g : Table m) : Prop := ∀ r c, (block g r c).det = 0

theorem small_diff (p q : Profile) (m : ℕ) : Small (table m p - table m q) := by
  intro r c
  let A : Matrix (Fin 5) (Fin 4) ℝ := Matrix.of fun i =>
    ![(seen p (r i)).re, (seen p (r i)).im, -(seen q (r i)).re, -(seen q (r i)).im]
  let B : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun i j =>
    ![(entry p m (c j)).re, (entry p m (c j)).im, (entry q m (c j)).re, (entry q m (c j)).im] i
  have eq : block (table m p - table m q) r c = A * B := by
    ext i j
    simp [block,table,A,B,Matrix.mul_apply,Fin.sum_univ_four,bracket,Complex.mul_re]
    ring
  rw [eq]
  by_contra ne
  have le := (Matrix.rank_mul_le_left A B).trans A.rank_le_width
  rw [Matrix.rank_of_det_ne_zero ne,Fintype.card_fin] at le
  omega

/-- Every nonzero invisible table with a symmetric front block must
have a nonzero five-row minor. This sufficient test makes no claim
about the inertia of a table that escapes it. -/
def Separates (m N : ℕ) : Prop :=
  ∀ g : Table m, Symmetric g → Small g → measure m N g = 0 → g = 0

theorem recover (h : Separates m N) {p q : Profile} (hp : p.width ≤ m) (hq : q.width ≤ m)
    (agree : record N p = record N q) : table m p = table m q := by
  apply sub_eq_zero.mp
  apply h _ _ (small_diff p q m)
  · rw [map_sub,measure_table p hp,measure_table q hq,agree,sub_self]
  intro i j
  simp only [Pi.sub_apply,symmetric p m i j,symmetric q m i j]

/-- A failure of recovery is equivalent to a nonzero invisible
difference of two such product tables. Both witnesses can be launched
in the same wind with exactly the declared support allowance. -/
theorem ambiguous_iff :
    (∃ p q : Profile, p.width = m ∧ q.width = m ∧
        record N p = record N q ∧ table m p ≠ table m q) ↔
    ∃ u v : Fin (2*m+1) → ℂ, measure m N (gram u - gram v) = 0 ∧ gram u ≠ gram v := by
  constructor
  · rintro ⟨p,q,hp,hq,eq,ne⟩
    refine ⟨coords p m,coords q m,?_⟩
    rw [gram_coords,gram_coords,map_sub,measure_table p hp.le,measure_table q hq.le,
      eq,sub_self]
    exact ⟨rfl,ne⟩
  rintro ⟨u,v,eq,ne⟩
  obtain ⟨p,hp,rfl⟩ := realize u
  obtain ⟨q,hq,rfl⟩ := realize v
  rw [gram_coords,gram_coords] at ne eq
  rw [map_sub,measure_table p hp.le,measure_table q hq.le] at eq
  exact ⟨p,q,hp,hq,sub_eq_zero.mp eq,ne⟩

theorem seen_norm (h : Separates m N) {p q : Profile} (hp : p.width ≤ m) (hq : q.width ≤ m)
    (agree : record N p = record N q) {k : ℕ} (hk : k ≤ m) :
    ‖seen p k‖ ^ 2 = ‖seen q k‖ ^ 2 := by
  let i : Fin (m+1) := ⟨k,by omega⟩
  have eq := congrFun (congrFun (recover h hp hq agree) i) (front i)
  change bracket (seen p k) (entry p m k) = bracket (seen q k) (entry q m k) at eq
  simp [entry,hk,bracket,Complex.mul_re] at eq
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  linarith only [eq]

private theorem closed : IsClosed {g : Table m | Symmetric g ∧ Small g} := by
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · unfold Symmetric
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun k =>
      isClosed_eq (by fun_prop) (by fun_prop)
  unfold Small
  simp only [ofPred_forall]
  refine isClosed_iInter fun r => isClosed_iInter fun c =>
    isClosed_eq (Continuous.matrix_det (continuous_matrix ?_)) continuous_const
  intro i j
  change Continuous (fun g : Table m => g (r i) (c j))
  fun_prop

theorem lower_for {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Table m →ₗ[ℝ] E)
    (h : ∀ g, Symmetric g → Small g → L g = 0 → g = 0) : ∃ d : ℝ, 0 < d ∧
    ∀ g : Table m, Symmetric g → Small g → d * ‖g‖ ≤ ‖L g‖ := by
  have compact := (isCompact_sphere (0 : Table m) 1).inter_right closed
  have pos : ∀ g ∈ Metric.sphere (0 : Table m) 1 ∩ {g | Symmetric g ∧ Small g},
      0 < ‖L g‖ := by
    rintro g ⟨unit,sym,small⟩
    apply norm_pos_iff.mpr
    intro zero
    simp [h g sym small zero] at unit
  obtain ⟨d,hd,estimate⟩ := compact.exists_forall_le'
    (L.continuous_of_finiteDimensional.norm.continuousOn) pos
  refine ⟨d,hd,?_⟩
  intro g sym small
  by_cases zero : g = 0
  · simp [zero]
  have ng := norm_pos_iff.mpr zero
  have unit : ‖g‖⁻¹ • g ∈ Metric.sphere (0 : Table m) 1 := by
    simp [norm_smul,ng.ne']
  have hs : Symmetric (‖g‖⁻¹ • g) := by
    intro i k
    simp only [Pi.smul_apply,sym i k]
  have sm : Small (‖g‖⁻¹ • g) := by
    intro r c
    change (‖g‖⁻¹ • block g r c).det = 0
    rw [Matrix.det_smul,small,mul_zero]
  have e := estimate _ ⟨unit,hs,sm⟩
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_eq_div] at e
  exact (le_div_iff₀ ng).mp e

theorem lower (h : Separates m N) : ∃ d : ℝ, 0 < d ∧
    ∀ g : Table m, Symmetric g → Small g → d * ‖g‖ ≤ ‖measure m N g‖ :=
  lower_for (measure m N) h

/-- Both norms are maxima. This controls product errors from errors in
the supplied list, with no bound on the size of the launches. -/
theorem stable (h : Separates m N) : ∃ d : ℝ, 0 < d ∧
    ∀ p q : Profile, p.width ≤ m → q.width ≤ m →
      d * ‖table m p - table m q‖ ≤ ‖record N p - record N q‖ := by
  obtain ⟨d,hd,bound⟩ := lower h
  refine ⟨d,hd,?_⟩
  intro p q hp hq
  rw [← measure_table p hp,← measure_table q hq,← map_sub]
  apply bound _ _ (small_diff p q m)
  intro i j
  simp only [Pi.sub_apply,symmetric p m i j,symmetric q m i j]

end
end APulso.Interference.Cosine.Profile.Products
