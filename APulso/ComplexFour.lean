import APulso.PairPlacement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! The complex four-minor test separates directions on a common pair
of supports. The measurement rows are real, so they act separately
on the real and imaginary parts of the table. -/

namespace APulso.Interference.Cosine.Profile.Products
noncomputable section
variable {m N : ℕ}

def complexTable (a b : Table m) : Matrix (Fin (m+1)) (Fin (2*m+1)) ℂ :=
  Matrix.of fun i j => ⟨a i j,b i j⟩

def ComplexFullFour (m N : ℕ) : Prop :=
  ∀ a b : Table m, Symmetric a → Symmetric b → measure m N a = 0 → measure m N b = 0 →
    (∀ (r : Fin 4 → Fin (m+1)) (c : Fin 4 → Fin (2*m+1)),
      ((complexTable a b).submatrix r c).det = 0) → a = 0 ∧ b = 0

theorem ComplexFullFour.real (test : ComplexFullFour m N) : FullFour m N := by
  intro g invisible low
  refine (test g 0 invisible.1 (fun _ _ => rfl) invisible.2.2 (map_zero _) ?_).1
  intro r c
  change (Complex.ofRealHom.mapMatrix (Matrix.of fun i j => g (r i) (c j))).det = 0
  rw [← RingHom.map_det,low,map_zero]

private theorem singular_shift (C : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ z : ℂ, (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - C).det = 0 := by
  obtain ⟨z,hz⟩ := Complex.exists_root (f := C.charpoly) (by
    rw [Matrix.charpoly_degree_eq_dim,Fintype.card_fin]
    norm_num)
  refine ⟨z,?_⟩
  have eq : Matrix.scalar (Fin 4) z = z • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
  rw [← eq,← Matrix.eval_charpoly]
  exact hz

/-- If g = X Y and k = X C Y, use a complex eigenvalue of C to make
all four-minors of z g − k vanish at once. -/
theorem ComplexFullFour.unique (test : ComplexFullFour m N) : UniqueInFour m N := by
  intro g k hg hk _ space
  obtain ⟨X,Y,C,base,step⟩ := space
  obtain ⟨z,root⟩ := singular_shift (C.map Complex.ofRealHom)
  let a := z.re • g - k
  let b := z.im • g
  have sa : Symmetric a := by
    intro i j
    simp only [a,Pi.sub_apply,Pi.smul_apply,hg.1 i j,hk.1 i j]
  have sb : Symmetric b := by
    intro i j
    simp only [b,Pi.smul_apply,hg.1 i j]
  have ma : measure m N a = 0 := by simp [a,map_sub,hg.2.2,hk.2.2]
  have mb : measure m N b = 0 := by simp [b,hg.2.2]
  have eq : complexTable a b =
      X.map Complex.ofRealHom * (z • (1 : Matrix (Fin 4) (Fin 4) ℂ) - C.map Complex.ofRealHom) *
      Y.map Complex.ofRealHom := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      ← Matrix.map_mul,← Matrix.map_mul,← Matrix.map_mul,← base,← step]
    ext i j
    apply Complex.ext <;> simp [complexTable,a,b]
  refine ⟨z.re,(sub_eq_zero.mp (test a b sa sb ma mb ?_).1).symm⟩
  intro r c
  rw [eq,Matrix.submatrix_mul _ _ r id c Function.bijective_id,
    Matrix.submatrix_mul _ _ r id id Function.bijective_id,Matrix.submatrix_id_id,
    Matrix.det_mul,Matrix.det_mul,root,mul_zero,zero_mul]

end
end APulso.Interference.Cosine.Profile.Products
