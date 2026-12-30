import APulso.FourProductRows

/-! Four independent coordinates suffice for a plane containing the
columns of the table. The coordinates can be chosen even when every
principal four by four square of the table is singular. -/

namespace APulso.Interference.Cosine.Profile.Products
open Matrix
noncomputable section

variable {m : ℕ}

private theorem independent_rows {α β : Type} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) {k : ℕ} (h : k ≤ M.rank) :
    ∃ r : Fin k → α, LinearIndependent ℝ (M.row ∘ r) := by
  obtain ⟨κ,a,inj,span,lin⟩ := exists_linearIndependent' ℝ M.row
  let := Fintype.ofInjective a inj
  rw [rank_eq_finrank_span_row,← span,finrank_span_eq_card lin] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := κ)
    (by rwa [Fintype.card_fin])
  exact ⟨a ∘ e,lin.comp e e.injective⟩

/-- The vanishing minors of §1.19.19 give exactly the rank bound. -/
theorem small_iff_rank (g : Table m) : Small g ↔ (Matrix.of g).rank ≤ 4 := by
  constructor
  · intro h
    by_contra! lt
    obtain ⟨r,hr⟩ := independent_rows (Matrix.of g) (show 5 ≤ _ from lt)
    let R := (Matrix.of g).submatrix r id
    have full : R.rank = 5 := (LinearIndependent.rank_matrix
      (M := R) hr).trans (Fintype.card_fin 5)
    obtain ⟨c,hc⟩ := independent_rows Rᵀ (show 5 ≤ _ by rw [rank_transpose,full])
    have cols : LinearIndependent ℝ (block g r c).col := hc
    have unit := (isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp cols)
    exact unit.ne_zero (h r c)
  intro h r c
  by_contra ne
  have sub : (block g r c).rank ≤ (Matrix.of g).rank := rank_submatrix_le _ r c
  rw [rank_of_det_ne_zero ne,Fintype.card_fin] at sub
  omega

/-- Take a basis from the rows and enlarge its index set to four
positions. Extra rows are allowed to repeat values, but the indices
must be distinct. -/
private theorem spanning_rows {g : Table m} (size : 4 ≤ m+1) (h : (Matrix.of g).rank ≤ 4) :
    ∃ r : Four m, Function.Injective r ∧
      ∀ i, g i ∈ Submodule.span ℝ (Set.range (g ∘ r)) := by
  classical
  obtain ⟨κ,a,inj,span,lin⟩ := exists_linearIndependent' ℝ g
  let := Fintype.ofInjective a inj
  rw [rank_eq_finrank_span_row] at h
  change Module.finrank ℝ (Submodule.span ℝ (Set.range g)) ≤ 4 at h
  rw [← span,finrank_span_eq_card lin] at h
  have small : (Finset.univ.image a).card ≤ 4 :=
    Finset.card_image_le.trans (Finset.card_univ.trans_le h)
  obtain ⟨s,sub,card⟩ := Finset.exists_superset_card_eq small (by rwa [Fintype.card_fin])
  let e : Fin 4 ≃ s := (Finset.equivFinOfCardEq card).symm
  let r : Four m := fun j => e j
  refine ⟨r,Subtype.val_injective.comp e.injective,fun i => ?_⟩
  have mem : g i ∈ Submodule.span ℝ (Set.range g) := Submodule.subset_span ⟨i,rfl⟩
  rw [← span] at mem
  refine Submodule.span_mono ?_ mem
  rintro _ ⟨x,rfl⟩
  have ha := sub (Finset.mem_image_of_mem a (Finset.mem_univ x))
  exact ⟨e.symm ⟨a x,ha⟩,by simp [r]⟩

/-- Fill the coefficient rows at the chosen indices with the identity,
even if those rows of the table are dependent. Thus U has rank four
and its columns span a space containing all columns of the table. -/
theorem four_plane {g : Table m} (size : 4 ≤ m+1) (h : (Matrix.of g).rank ≤ 4) :
    ∃ (r : Four m) (U : Matrix (Fin (m+1)) (Fin 4) ℝ),
      Function.Injective r ∧ U.submatrix r id = 1 ∧ U.rank = 4 ∧
      LinearMap.range (Matrix.of g).mulVecLin ≤ LinearMap.range U.mulVecLin := by
  obtain ⟨r,inj,span⟩ := spanning_rows size h
  let R := (Matrix.of g).submatrix r id
  have coeff (i : Fin (m+1)) : ∃ u : Fin 4 → ℝ,
      (∀ a, r a = i → u = (1 : Matrix (Fin 4) (Fin 4) ℝ) a) ∧ u ᵥ* R = g i := by
    by_cases mem : i ∈ Set.range r
    · obtain ⟨a,rfl⟩ := mem
      refine ⟨(1 : Matrix (Fin 4) (Fin 4) ℝ) a,fun b e => by rw [inj e],?_⟩
      exact congrArg (fun M : Matrix (Fin 4) _ ℝ => M a) (Matrix.one_mul R)
    obtain ⟨u,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (span i)
    exact ⟨u,fun a e => (mem ⟨a,e⟩).elim,by rw [vecMul_eq_sum]; exact eq⟩
  choose u norm expr using coeff
  let U := Matrix.of u
  have one : U.submatrix r id = 1 := by
    ext a b
    exact congrFun (norm (r a) a rfl) b
  have eq : Matrix.of g = U * R := by
    ext i j
    exact congrFun (expr i).symm j
  refine ⟨r,U,inj,one,?_,?_⟩
  · have le := U.rank_submatrix_le r id
    rw [one,rank_one,Fintype.card_fin] at le
    exact le_antisymm U.rank_le_width le
  rw [eq,mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- The last m columns hold the left entries in §1.19.18. -/
def leftCol (j : Fin m) : Fin (2*m+1) := ⟨m+1+j.val,by omega⟩

/-- When the basis is normalized at r, restricting to r reads the
coordinates of any column in the plane. -/
theorem plane_rows {g : Table m} {r : Four m} {U : Matrix (Fin (m+1)) (Fin 4) ℝ}
    (one : U.submatrix r id = 1)
    (inside : LinearMap.range (Matrix.of g).mulVecLin ≤ LinearMap.range U.mulVecLin)
    {α : Type} (c : α → Fin (2*m+1)) :
    (Matrix.of g).submatrix id c = U * (Matrix.of g).submatrix r c := by
  ext i j
  have col : (Matrix.of g).col (c j) ∈ LinearMap.range (Matrix.of g).mulVecLin := by
    rw [range_mulVecLin]
    exact Submodule.subset_span ⟨c j,rfl⟩
  obtain ⟨x,hx⟩ := inside col
  change U *ᵥ x = (Matrix.of g).col (c j) at hx
  have e : x = ((Matrix.of g).submatrix r c).col j := by
    calc
      _ = U.submatrix r id *ᵥ x := by rw [one,one_mulVec]
      _ = _ := funext fun a => congrFun hx (r a)
  rw [e] at hx
  exact congrFun hx.symm i

/-- The first block uses the symmetric core. The second uses all the
remaining columns at the chosen rows. Neither formula divides by the
determinant of the core. -/
theorem plane_blocks {g : Table m} {r : Four m} {U : Matrix (Fin (m+1)) (Fin 4) ℝ}
    (sym : Symmetric g) (one : U.submatrix r id = 1)
    (inside : LinearMap.range (Matrix.of g).mulVecLin ≤ LinearMap.range U.mulVecLin) :
    (Matrix.of g).submatrix id front = U * core g r * Uᵀ ∧
    (Matrix.of g).submatrix id leftCol = U * (Matrix.of g).submatrix r leftCol := by
  have corner : (core g r)ᵀ = core g r := Matrix.ext fun a b => sym (r b) (r a)
  have first : (Matrix.of g).submatrix r front = core g r * Uᵀ := by
    rw [← corner,← transpose_mul]
    have cols : (Matrix.of g).submatrix id (front ∘ r) = U * core g r :=
      plane_rows one inside (front ∘ r)
    rw [← cols]
    exact Matrix.ext fun a b => sym (r a) b
  exact ⟨by rw [plane_rows one inside front,first,Matrix.mul_assoc],
    plane_rows one inside leftCol⟩

/-- A choice of four rows and a normalized basis works for every
symmetric table passing the minor test, including its lower ranks. -/
theorem four_chart {g : Table m} (size : 4 ≤ m+1) (sym : Symmetric g) (h : Small g) :
    ∃ (r : Four m) (U : Matrix (Fin (m+1)) (Fin 4) ℝ), Function.Injective r ∧
      U.submatrix r id = 1 ∧
      (Matrix.of g).submatrix id front = U * core g r * Uᵀ ∧
      (Matrix.of g).submatrix id leftCol = U * (Matrix.of g).submatrix r leftCol := by
  obtain ⟨r,U,inj,one,_,inside⟩ := four_plane size ((small_iff_rank _).mp h)
  exact ⟨r,U,inj,one,plane_blocks sym one inside⟩

/-- Coordinates outside the four chosen rows of U, the upper triangle
of C, and the four entries per column of F. -/
abbrev ChartEntry (r : Four m) :=
  ({i : Fin (m+1) // i ∉ Set.range r} × Fin 4) ⊕
    {p : Fin 4 × Fin 4 // p.1 ≤ p.2} ⊕ (Fin 4 × Fin m)

theorem chart_count (r : Four m) (inj : Function.Injective r) :
    Fintype.card (ChartEntry r) = 8*m-2 := by
  have min := Fintype.card_le_of_injective _ inj
  have ten : Fintype.card {p : Fin 4 × Fin 4 // p.1 ≤ p.2} = 10 := by decide
  simp only [ChartEntry,Fintype.card_sum,Fintype.card_prod,ten,Fintype.card_subtype_compl,
    Set.card_range_of_injective inj,Fintype.card_fin]
  simp only [Fintype.card_fin] at min
  omega

private def chartBasis (r : Four m) (x : ChartEntry r → ℝ) :
    Matrix (Fin (m+1)) (Fin 4) ℝ :=
  Matrix.of fun i a => if h : i ∈ Set.range r then
    (1 : Matrix (Fin 4) (Fin 4) ℝ) h.choose a else x (.inl (⟨i,h⟩,a))

private def chartCore (r : Four m) (x : ChartEntry r → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => if h : a ≤ b then x (.inr (.inl ⟨(a,b),h⟩))
    else x (.inr (.inl ⟨(b,a),le_of_not_ge h⟩))

private def chartLeft (r : Four m) (x : ChartEntry r → ℝ) : Matrix (Fin 4) (Fin m) ℝ :=
  Matrix.of fun a j => x (.inr (.inr (a,j)))

/-- For each of finitely many index choices, the real parameters
supply an entire table by matrix multiplication. -/
def chartTable (r : Four m) (x : ChartEntry r → ℝ) : Table m :=
  let U := chartBasis r x
  fun i j => if h : j.val ≤ m then (U * chartCore r x * Uᵀ) i ⟨j.val,by omega⟩
    else (U * chartLeft r x) i ⟨j.val-(m+1),by omega⟩

theorem continuous_chartTable (r : Four m) : Continuous (chartTable r) := by
  have basis (i a) : Continuous (fun x => chartBasis r x i a) := by
    simp only [chartBasis,of_apply]
    split <;> fun_prop
  have square (a b) : Continuous (fun x => chartCore r x a b) := by
    simp only [chartCore,of_apply]
    split <;> fun_prop
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [chartTable,Matrix.mul_apply,transpose_apply,chartLeft,of_apply]
  split <;> fun_prop

private theorem chart_covers {g : Table m} (size : 4 ≤ m+1) (sym : Symmetric g) (h : Small g) :
    ∃ r : Four m, Function.Injective r ∧ g ∈ Set.range (chartTable r) := by
  obtain ⟨r,U,inj,one,A,B⟩ := four_chart size sym h
  let x : ChartEntry r → ℝ := Sum.elim (fun p => U p.1 p.2)
    (Sum.elim (fun p => core g r p.val.1 p.val.2) (fun p => g (r p.1) (leftCol p.2)))
  have basis : chartBasis r x = U := by
    ext i a
    simp only [chartBasis,of_apply]
    split
    · rename_i mem
      have eq := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M mem.choose a) one.symm
      simpa only [submatrix_apply,mem.choose_spec,id_eq] using eq
    rfl
  have square : chartCore r x = core g r := by
    ext a b
    simp only [chartCore,of_apply]
    split
    · rfl
    exact sym (r b) (r a)
  have left : chartLeft r x = (Matrix.of g).submatrix r leftCol := rfl
  refine ⟨r,inj,x,?_⟩
  funext i j
  simp only [chartTable,basis,square,left,← A,← B,submatrix_apply,of_apply,id_eq]
  split
  · rfl
  congr 1
  exact Fin.ext (by simp only [leftCol]; omega)

/-- The charts describe exactly the tables passing the symmetry and
rank tests. Realization by two launches has additional sign conditions. -/
theorem chart_iff {g : Table m} (size : 4 ≤ m+1) :
    Symmetric g ∧ Small g ↔ ∃ r : Four m, Function.Injective r ∧ g ∈ Set.range (chartTable r) := by
  refine ⟨fun h => chart_covers size h.1 h.2,?_⟩
  rintro ⟨r,_,x,rfl⟩
  let U := chartBasis r x
  constructor
  · have C : (chartCore r x)ᵀ = chartCore r x := by
      ext a b
      simp only [chartCore,transpose_apply,of_apply]
      split_ifs with h k
      · have e := le_antisymm h k
        subst b
        rfl
      · rfl
      · rfl
      · omega
    have sym : (U * chartCore r x * Uᵀ)ᵀ = U * chartCore r x * Uᵀ := by
      rw [transpose_mul,transpose_mul,transpose_transpose,C,Matrix.mul_assoc]
    intro i j
    simp only [chartTable,front,dif_pos (Nat.le_of_lt_succ j.isLt),
      dif_pos (Nat.le_of_lt_succ i.isLt)]
    exact congrArg (fun M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => M j i) sym
  let R : Matrix (Fin 4) (Fin (2*m+1)) ℝ := Matrix.of fun a j =>
    if h : j.val ≤ m then (chartCore r x * Uᵀ) a ⟨j.val,by omega⟩
    else chartLeft r x a ⟨j.val-(m+1),by omega⟩
  have eq : Matrix.of (chartTable r x) = U * R := by
    ext i j
    simp only [chartTable,of_apply,Matrix.mul_assoc]
    by_cases h : j.val ≤ m <;> simp [Matrix.mul_apply,R,U,h]
  rw [small_iff_rank,eq]
  exact (rank_mul_le_left _ _).trans U.rank_le_width

end
end APulso.Interference.Cosine.Profile.Products
