import APulso.AbsentProduct
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Fill the missing products of left entries. On a complete square
the two launches are equivalent to a bound on eigenvalue counts. -/

namespace APulso.Interference.Cosine.Profile.Products
open Matrix ThreeRows
noncomputable section

variable {m : ℕ} {ι κ : Type} {A : Matrix ι ι ℝ}

/-- Two positive squares and two negative ones. Zero columns may be
used on either side. -/
def SignedSquares (A : Matrix ι ι ℝ) : Prop :=
  ∃ X Y : Matrix ι (Fin 2) ℝ, A = X * Xᵀ - Y * Yᵀ

theorem SignedSquares.symmetric (h : SignedSquares A) : A.IsSymm := by
  obtain ⟨X,Y,rfl⟩ := h
  unfold Matrix.IsSymm
  rw [transpose_sub,transpose_mul,transpose_mul,transpose_transpose,transpose_transpose]

theorem SignedSquares.restrict (h : SignedSquares A) (r : κ → ι) :
    SignedSquares (A.submatrix r r) := by
  obtain ⟨X,Y,rfl⟩ := h
  exact ⟨X.submatrix r id,Y.submatrix r id,rfl⟩

/-- The visible rows of a full signed product matrix are exactly the
differences of launch tables. Only the lower right block remains to
be chosen once the visible rows and symmetry are prescribed. -/
theorem completion_iff (g : Table m) :
    (∃ u v : LaunchData m, gram u - gram v = g) ↔
      ∃ H : Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℝ,
        H.IsSymm ∧ H.submatrix front id = Matrix.of g ∧ SignedSquares H := by
  constructor
  · rintro ⟨u,v,rfl⟩
    let pair (w : LaunchData m) : Matrix (Fin (2*m+1)) (Fin 2) ℝ :=
      Matrix.of fun i => ![(w i).re,(w i).im]
    have sq : SignedSquares (pair u * (pair u)ᵀ - pair v * (pair v)ᵀ) :=
      ⟨pair u,pair v,rfl⟩
    refine ⟨_,sq.symmetric,?_,sq⟩
    ext i j
    simp [pair,gram,bracket,Complex.mul_re,Matrix.mul_apply,Fin.sum_univ_two]
  rintro ⟨H,_,visible,X,Y,rfl⟩
  refine ⟨fun i => ⟨X i 0,X i 1⟩,fun i => ⟨Y i 0,Y i 1⟩,?_⟩
  funext i j
  have e := congrArg (fun M : Matrix (Fin (m+1)) (Fin (2*m+1)) ℝ => M i j) visible
  simpa [gram,bracket,Complex.mul_re,Matrix.mul_apply,Fin.sum_univ_two] using e

variable [Fintype ι]

/-- Changing or restricting variables preserves the square count. -/
theorem SignedSquares.congr (h : SignedSquares A) (P : Matrix κ ι ℝ) :
    SignedSquares (P * A * Pᵀ) := by
  obtain ⟨X,Y,rfl⟩ := h
  refine ⟨P*X,P*Y,?_⟩
  simp only [Matrix.mul_sub,Matrix.sub_mul,transpose_mul,Matrix.mul_assoc]

variable [DecidableEq ι]

/-- On the positive coordinates the first two columns alone must
span the whole space. The negative part can only increase their cost. -/
private theorem positive_count {d : ι → ℝ} (h : SignedSquares (diagonal d)) :
    Fintype.card {i // 0 < d i} ≤ 2 := by
  let r : {i // 0 < d i} → ι := Subtype.val
  have part := h.restrict r
  rw [submatrix_diagonal _ _ Subtype.val_injective] at part
  obtain ⟨X,Y,eq⟩ := part
  have pos : (diagonal (d ∘ r)).PosDef := PosDef.diagonal fun i => i.property
  have sem : (Y * Yᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose _
  have full := pos.add_posSemidef sem
  rw [eq,sub_add_cancel] at full
  rw [← rank_of_isUnit _ full.isUnit]
  exact (rank_mul_le_left _ _).trans (X.rank_le_card_width.trans (Fintype.card_fin 2).le)

/-- Assign a distinct column to each strictly positive entry. -/
private theorem positive_factor (d : ι → ℝ) (count : Fintype.card {i // 0 < d i} ≤ 2) :
    ∃ X : Matrix ι (Fin 2) ℝ, X * Xᵀ = diagonal (fun i => max (d i) 0) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := {i // 0 < d i}) (β := Fin 2) (by rwa [Fintype.card_fin])
  let X : Matrix ι (Fin 2) ℝ := Matrix.of fun i a =>
    if h : 0 < d i then if e ⟨i,h⟩ = a then Real.sqrt (d i) else 0 else 0
  refine ⟨X,?_⟩
  ext i j
  by_cases hi : 0 < d i
  · by_cases eq : i = j
    · subst j
      simp [Matrix.mul_apply,X,hi,Real.mul_self_sqrt hi.le,max_eq_left hi.le]
    by_cases hj : 0 < d j <;> simp [Matrix.mul_apply,X,hi,hj,eq]
  simp [Matrix.mul_apply,X,hi,max_eq_right (le_of_not_gt hi),diagonal_apply]

private theorem signed_diagonal (d : ι → ℝ) : SignedSquares (diagonal d) ↔
    Fintype.card {i // 0 < d i} ≤ 2 ∧ Fintype.card {i // d i < 0} ≤ 2 := by
  constructor
  · intro h
    refine ⟨positive_count h,?_⟩
    have neg : SignedSquares (diagonal (fun i => -d i)) := by
      obtain ⟨X,Y,eq⟩ := h
      exact ⟨Y,X,by rw [← diagonal_neg,eq,neg_sub]⟩
    simpa only [neg_pos] using positive_count neg
  rintro ⟨p,q⟩
  obtain ⟨X,hX⟩ := positive_factor d p
  obtain ⟨Y,hY⟩ := positive_factor (fun i => -d i) (by simpa only [neg_pos] using q)
  refine ⟨X,Y,?_⟩
  rw [hX,hY]
  ext i j
  by_cases eq : i = j
  · subst j
    simp only [Matrix.sub_apply,diagonal_apply_eq]
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  simp [eq]

/-- Count signs with multiplicity on the full square. The orthogonal
change of basis works in both directions. -/
theorem signedSquares_iff_inertia (hA : A.IsHermitian) : SignedSquares A ↔
    Fintype.card {i // 0 < hA.eigenvalues i} ≤ 2 ∧
    Fintype.card {i // hA.eigenvalues i < 0} ≤ 2 := by
  rw [← signed_diagonal]
  have changeBasis {M : Matrix ι ι ℝ} (h : SignedSquares M)
      (P : unitary (Matrix ι ι ℝ)) :
      SignedSquares (Unitary.conjStarAlgAut ℝ _ P M) := by
    rw [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
    exact h.congr _
  constructor
  · intro h
    have e := changeBasis h (star hA.eigenvectorUnitary)
    rwa [hA.conjStarAlgAut_star_eigenvectorUnitary,RCLike.ofReal_real_eq_id,Function.id_comp] at e
  intro h
  rw [hA.spectral_theorem,RCLike.ofReal_real_eq_id,Function.id_comp]
  exact changeBasis h _

/-- Realizability of a rectangular difference is equivalent to the
existence of a real symmetric completion with at most two eigenvalues
of each strict sign. -/
theorem completion_inertia_iff (g : Table m) :
    (∃ u v : LaunchData m, gram u - gram v = g) ↔
      ∃ (H : Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℝ) (hH : H.IsHermitian),
        H.submatrix front id = Matrix.of g ∧
        Fintype.card {i // 0 < hH.eigenvalues i} ≤ 2 ∧
        Fintype.card {i // hH.eigenvalues i < 0} ≤ 2 := by
  rw [completion_iff]
  constructor
  · rintro ⟨H,sym,visible,sq⟩
    have hH := isHermitian_iff_isSymm.mpr sym
    exact ⟨H,hH,visible,(signedSquares_iff_inertia hH).mp sq⟩
  rintro ⟨H,hH,visible,signs⟩
  exact ⟨H,isHermitian_iff_isSymm.mp hH,visible,(signedSquares_iff_inertia hH).mpr signs⟩

/-- The whole first block A, including the centre. -/
def firstBlock (g : Table m) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  (Matrix.of g).submatrix id front

theorem firstBlock_squares {g : Table m} (h : ∃ u v : LaunchData m, gram u - gram v = g) :
    SignedSquares (firstBlock g) := by
  obtain ⟨H,_,visible,sq⟩ := (completion_iff _).mp h
  rw [firstBlock,← visible]
  exact sq.restrict front

/-- When the left columns add no rank, write them as combinations
of the first columns and use the same combinations to fill the
missing rows. This is the case needed after perturbing A in §1.19.26. -/
theorem no_extra_rank_iff (g : Table m) (same : (Matrix.of g).rank = (firstBlock g).rank) :
    (∃ u v : LaunchData m, gram u - gram v = g) ↔ SignedSquares (firstBlock g) := by
  refine ⟨firstBlock_squares,fun sq => (completion_iff _).mpr ?_⟩
  let A := firstBlock g
  have ranges : LinearMap.range A.mulVecLin = LinearMap.range (Matrix.of g).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ same.le
    rw [range_mulVecLin,range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨front i,rfl⟩
  have coeff (j : Fin (2*m+1)) : ∃ z : Fin (m+1) → ℝ,
      (∀ i, front i = j → z = Pi.single i 1) ∧ A *ᵥ z = (Matrix.of g).col j := by
    by_cases hj : j ∈ Set.range (front (m := m))
    · obtain ⟨i,rfl⟩ := hj
      refine ⟨Pi.single i 1,fun k e => ?_,A.mulVec_single_one i⟩
      rw [show k = i from Fin.ext (congrArg (@Fin.val (2*m+1)) e)]
    have mem : (Matrix.of g).col j ∈ LinearMap.range A.mulVecLin := by
      rw [ranges,range_mulVecLin]
      exact Submodule.subset_span ⟨j,rfl⟩
    obtain ⟨z,hz⟩ := mem
    exact ⟨z,fun i e => (hj ⟨i,e⟩).elim,hz⟩
  choose z fixed expr using coeff
  let P := Matrix.of z
  have one : P.submatrix front id = 1 := by
    ext i j
    change z (front i) j = _
    rw [fixed (front i) i rfl,Pi.single_apply,Matrix.one_apply]
    simp [eq_comm]
  have full := sq.congr P
  refine ⟨_,full.symmetric,?_,full⟩
  rw [Matrix.mul_assoc,submatrix_mul _ _ front id id Function.bijective_id,
    one,Matrix.one_mul,submatrix_id_id]
  ext i j
  exact congrFun (expr j) i

end
end APulso.Interference.Cosine.Profile.Products
