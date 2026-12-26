import APulso.RowFit
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Fit the first n rows of an evolving profile by the first n evolving
columns at each time. When the last coefficient is stationary, the
same coefficients also fit the next row. -/

namespace APulso.Slice.Exact
open Set Filter Matrix
open scoped Topology
noncomputable section

private def block (U : Columns) (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => U k.val i.val t

private def coeff (U : Columns) (v : Trace) (n : ℕ) (k : Fin n) (t : ℝ) :=
  (block U n t).det⁻¹ * (block U n t).cramer (fun i => v i.val t) k

/-- Last coefficient in the unique fit through row j at time t. -/
def last (U : Columns) (v : Trace) : Trace :=
  fun j => coeff U v (j+1) (Fin.last j)

variable {A : Rates} {U : Columns} {v : Trace} {t : ℝ}

private theorem Frame.invertible (frame : Frame A U) (n : ℕ) (ht : 0 ≤ t) :
    (block U n t).det ≠ 0 := by
  intro zero
  obtain ⟨x,ne,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  exact ne (funext (frame.kernel n t ht x (fun i => congrFun h i)))

private theorem Frame.solve (frame : Frame A U) (v : Trace) (n : ℕ) (ht : 0 ≤ t) :
    block U n t *ᵥ (fun k => coeff U v n k t) = fun i => v i.val t := by
  let M := block U n t
  let y (i : Fin n) := v i.val t
  change M *ᵥ (M.det⁻¹ • M.cramer y) = y
  rw [mulVec_smul,mulVec_cramer,inv_smul_smul₀ (frame.invertible n ht)]

private theorem Frame.row (frame : Frame A U) (v : Trace) (n i : ℕ)
    (hi : i < n) (ht : 0 ≤ t) :
    ∑ k : Fin n, U k.val i t * coeff U v n k t = v i t :=
  congrFun (frame.solve v n ht) ⟨i,hi⟩

theorem Frame.solution (frame : Frame A U) (_hv : Evolves A v) (J : ℕ) (ht : 0 ≤ t) :
    ∃ x : Fin (J+1) → ℝ, ∀ i : Fin (J+1),
      ∑ k : Fin (J+1), U k.val i.val t * x k = v i.val t :=
  ⟨fun k => coeff U v (J+1) k t,fun i => frame.row v _ _ i.isLt ht⟩

theorem Frame.fits (frame : Frame A U) (_hv : Evolves A v) (J : ℕ)
    (ht : 0 ≤ t) (x : Fin (J+1) → ℝ)
    (h : ∀ i : Fin (J+1), ∑ k : Fin (J+1), U k.val i.val t * x k = v i.val t) :
    last U v J t = x (Fin.last J) := by
  have eq : block U (J+1) t *ᵥ x = fun i => v i.val t := funext h
  exact congrFun (Matrix.mulVec_injective_of_det_ne_zero (frame.invertible _ ht)
    ((frame.solve v _ ht).trans eq.symm)) (Fin.last J)

theorem Frame.initial (frame : Frame A U) (hv : Evolves A v) (j : ℕ) :
    last U v j 0 = v j 0 := by
  apply frame.fits hv j le_rfl (fun k => v k.val 0)
  intro i
  simp [frame.init,← Fin.ext_iff]

theorem Frame.first (frame : Frame A U) (hv : Evolves A v) (ht : 0 ≤ t) :
    last U v 0 t = v 0 t / U 0 0 t := by
  have pos := frame.invertible 1 ht
  rw [Matrix.det_fin_one] at pos
  change U 0 0 t ≠ 0 at pos
  apply frame.fits hv 0 ht (fun _ => v 0 t / U 0 0 t)
  intro i
  have e : i = 0 := by omega
  rw [e,Fin.sum_univ_one,Fin.val_zero,mul_div_cancel₀ _ pos]

private def Regular (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t

private theorem Evolves.regular (hv : Evolves A v) (j : ℕ) : Regular (v j) :=
  ⟨hv.cont j,fun t ht => (hv.law j t ht).differentiableAt⟩

private theorem det_regular {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i k, Regular (fun t => M t i k)) : Regular (fun t => (M t).det) := by
  simp only [Matrix.det_apply']
  constructor
  · exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => (h (σ i) i).1)
  intro t ht
  exact DifferentiableAt.fun_sum fun σ _ => differentiableAt_const _ |>.fun_mul
    (DifferentiableAt.fun_finsetProd fun i _ => (h (σ i) i).2 t ht)

private theorem Frame.regular (frame : Frame A U) (hv : Evolves A v)
    (n : ℕ) (k : Fin n) : Regular (coeff U v n k) := by
  have base : Regular (fun t => (block U n t).det) :=
    det_regular fun i j => (frame.col j.val).regular i.val
  have num : Regular (fun t => (block U n t).cramer (fun i => v i.val t) k) := by
    simp only [Matrix.cramer_apply]
    apply det_regular
    intro i j
    by_cases eq : j = k
    · simp only [eq,Matrix.updateCol_self]
      exact hv.regular _
    simp only [Matrix.updateCol_ne eq]
    exact (frame.col _).regular _
  exact ⟨(base.1.inv₀ (fun _ ht => frame.invertible _ ht)).mul num.1,fun t ht =>
    ((base.2 t ht).fun_inv (frame.invertible n ht.le)).fun_mul (num.2 t ht)⟩

/-- Differentiate a fitted row. Its own and lower-neighbor terms
cancel. The only possible discrepancy comes from the row above it. -/
private theorem Frame.row_rate (frame : Frame A U) (hv : Evolves A v) (n i : ℕ)
    (hi : i < n) (ht : 0 < t) :
    ∑ k : Fin n, U k.val i t * deriv (coeff U v n k) t =
      A.upper i t * (v (i+1) t - ∑ k : Fin n, U k.val (i+1) t * coeff U v n k t) := by
  have eq : (fun s => ∑ k : Fin n, U k.val i s * coeff U v n k s) =ᶠ[𝓝 t] v i :=
    (lt_mem_nhds ht).mono fun _ hs => frame.row v n i hi hs.le
  have rate := HasDerivAt.fun_sum (u := Finset.univ) fun (k : Fin n) _ =>
    ((frame.col k.val).law i t ht).fun_mul ((frame.regular hv n k).2 t ht).hasDerivAt
  have same := (rate.congr_of_eventuallyEq eq.symm).unique (hv.law i t ht)
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at same
  rw [frame.row v n (i-1) (by omega) ht.le,frame.row v n i hi ht.le] at same
  linarith only [same]

/-- The last derivative vanishes only when the entire vector of
coefficients is stationary. Use the block one size smaller. -/
private theorem Frame.stationary (frame : Frame A U) (hv : Evolves A v) (j : ℕ)
    (ht : 0 < t) (zero : deriv (last U v j) t = 0) :
    ∀ k : Fin (j+1), deriv (coeff U v (j+1) k) t = 0 := by
  let d (k : Fin (j+1)) := deriv (coeff U v (j+1) k) t
  have endpt : d (Fin.last j) = 0 := zero
  have low (i : Fin j) : ∑ k : Fin j, U k.val i.val t * d k.castSucc = 0 := by
    have rate := frame.row_rate hv (j+1) i.val (by omega) ht
    rw [frame.row v (j+1) (i.val+1) (by omega) ht.le,sub_self,mul_zero] at rate
    change ∑ k : Fin (j+1), U k.val i.val t * d k = 0 at rate
    rw [Fin.sum_univ_castSucc,endpt,mul_zero,add_zero] at rate
    exact rate
  exact Fin.lastCases (motive := fun k => d k = 0) endpt
    (frame.kernel j t ht.le (fun k => d k.castSucc) low)

/-- At a stationary fit the first omitted row also agrees, since its
coefficient in the preceding equation is nonzero. Appending a zero
therefore solves the next system. -/
theorem Frame.transfer (frame : Frame A U) (hv : Evolves A v) : Transfer (last U v) := by
  refine ⟨fun j => (frame.regular hv (j+1) (Fin.last j)).1,
    fun j => (frame.regular hv (j+1) (Fin.last j)).2,?_⟩
  intro j t ht zero
  have rate := frame.row_rate hv (j+1) j (by omega) ht
  simp only [frame.stationary hv j ht zero,mul_zero,Finset.sum_const_zero] at rate
  have next := sub_eq_zero.mp ((mul_eq_zero.mp rate.symm).resolve_left (A.coupled j t ht))
  let x : Fin (j+2) → ℝ :=
    Fin.snoc (α := fun _ => ℝ) (fun k => coeff U v (j+1) k t) 0
  have fit (i : Fin (j+2)) : ∑ k : Fin (j+2), U k.val i.val t * x k = v i.val t := by
    rw [Fin.sum_univ_castSucc]
    simp only [x,Fin.snoc_last,Fin.snoc_castSucc,Fin.val_castSucc,mul_zero,add_zero]
    by_cases hi : i.val < j+1
    · exact frame.row v _ _ hi ht.le
    rw [show i.val = j+1 by omega]
    exact next.symm
  rw [frame.fits hv (j+1) ht.le x fit]
  exact Fin.snoc_last _ _

end
end APulso.Slice.Exact
