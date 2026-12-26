import APulso.DateMatrix

/-! The inverse problem at scale h^n extends to h = 0. In the
limit all targets act through a single coefficient, their highest
interpolation coefficient at the fixed offsets. -/

namespace APulso.Coalescing
open Filter Set Matrix
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} (L : Fin (n+2) → ℝ) (F : Fin (n+2) → ℝ → ℝ)
    (s : Fin (n+1) → ℝ) (T h : ℝ)

/-- Inputs for a zero fixed reading and dated values h^n y. -/
def response := (scaled L F s T h)⁻¹ * target s h

def limiting := (jet L F T)⁻¹ * target s 0

variable {L F s T h}

theorem response_limit (hs : Function.Injective s)
    (hf : ∀ j, ContDiffOn ℝ ∞ (F j) (Ioi 0)) (ht : 0 < T)
    (det : (jet L F T).det ≠ 0) :
    Tendsto (response L F s T) (𝓝[>] 0) (𝓝 (limiting L F s T)) := by
  have inv : Tendsto (fun h => (scaled L F s T h)⁻¹) (𝓝[>] 0) (𝓝 (jet L F T)⁻¹) :=
    (continuousAt_matrix_inv (jet L F T)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ det)).tendsto.comp
        (scaled_limit L hs hf ht)
  have rhs := ((target_continuous s).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [response,limiting,mul_apply]
  refine tendsto_finsetSum _ fun k _ => ?_
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp inv i) k).mul
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp rhs k) j)

theorem limiting_ne (hs : Function.Injective s) (det : (jet L F T).det ≠ 0) :
    limiting L F s T ≠ 0 := by
  have eq : jet L F T * limiting L F s T = target s 0 :=
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr det)
  intro h
  rw [h,Matrix.mul_zero] at eq
  exact target_ne hs eq.symm

/-- In coordinates given by L and the Taylor coefficients, only the
last entry of the limiting response can be nonzero. -/
theorem limiting_coordinates (s : Fin (n+1) → ℝ) (det : (jet L F T).det ≠ 0)
    (y : Fin (n+1) → ℝ) :
    jet L F T *ᵥ (limiting L F s T *ᵥ y) =
      Pi.single (Fin.last (n+1)) (weights s y (Fin.last n)) := by
  rw [mulVec_mulVec,limiting,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr det)]
  funext i
  cases i using Fin.cases with
  | zero =>
    have off : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by simp
    simp [off,target,mulVec,dotProduct]
  | succ i =>
    rw [target_last,Pi.single_apply,← Fin.succ_last]
    simp only [Fin.succ_inj]
    split
    · subst i
      rfl
    rfl

/-- For all small positive spacings this single matrix handles every
target. Its entries specify the unique solution in the chosen basis. -/
theorem response_iff (hs : Function.Injective s)
    (hf : ∀ j, ContDiffOn ℝ ∞ (F j) (Ioi 0)) (ht : 0 < T)
    (det : (jet L F T).det ≠ 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (x : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ),
      x = response L F s T h *ᵥ y ↔
      (∑ j, L j * x j = 0) ∧ ∀ i, ∑ j, F j (dates s T h i) * x j = h^n * y i := by
  have cd : Continuous (fun A : Matrix (Fin (n+2)) (Fin (n+2)) ℝ => A.det) :=
    continuous_id.matrix_det
  have lim := (cd.tendsto _).comp (scaled_limit L hs hf ht)
  filter_upwards [lim.eventually_ne det,self_mem_nhdsWithin] with h good hp x y
  have nz : (scaled L F s T h).det ≠ 0 := good
  rw [← scaled_iff hs (show 0 < h from hp).ne']
  have eq : scaled L F s T h *ᵥ (response L F s T h *ᵥ y) = target s h *ᵥ y := by
    rw [mulVec_mulVec,response,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr nz)]
  rw [← eq]
  exact (mulVec_injective_of_det_ne_zero nz).eq_iff.symm

/-- A nonzero limit controls two sides of the calibration. All bounded
targets require bounded inputs. One fixed unit target continues to
require a definite input in at least one coordinate. -/
theorem matrix_bounds {p q : ℕ} {R : ℝ → Matrix (Fin p) (Fin q) ℝ}
    {M : Matrix (Fin p) (Fin q) ℝ} (lim : Tendsto R (𝓝[>] 0) (𝓝 M)) (ne : M ≠ 0) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∃ (i : Fin p) (j : Fin q),
      ∀ᶠ h in 𝓝[>] (0:ℝ), u ≤ |R h i j| ∧
        ∀ y : Fin q → ℝ, (∀ j, |y j| ≤ 1) → ∀ i, |(R h *ᵥ y) i| ≤ v := by
  obtain ⟨i,j,nz⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! zero
    exact ne (Matrix.ext zero)
  let b (i : Fin p) := ∑ j, (|M i j| + 1)
  have entry (i j) : Tendsto (fun h => |R h i j|) (𝓝[>] 0) (𝓝 |M i j|) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) j).abs
  have all : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i j, |R h i j| < |M i j| + 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (entry i j).eventually (gt_mem_nhds (lt_add_one _))
  have pos := abs_pos.mpr nz
  refine ⟨|M i j| / 2,‖b‖ + 1,half_pos pos,by positivity,i,j,?_⟩
  filter_upwards [all,(entry i j).eventually (lt_mem_nhds (half_lt_self pos))]
    with h upper lower
  refine ⟨lower.le,fun y hy k => ?_⟩
  have cap : b k ≤ ‖b‖ + 1 :=
    (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm b k).trans (le_add_of_nonneg_right zero_le_one))
  apply le_trans _ cap
  simp only [mulVec,dotProduct,b]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro l _
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hy l)).trans (upper k l).le

end
end APulso.Coalescing
