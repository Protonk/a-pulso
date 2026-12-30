import APulso.ProductLimit
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! On bounded launches the auxiliary observation recovers the table
with a square-root bound. A family on the unit ball attains that scale.
These estimates concern only `omitLimit`. -/

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows Set Module Filter Topology
noncomputable section

private theorem approaching_norm {s : ℝ} (hs : s^2 ≤ 1) : ‖approaching s‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [approaching,Real.norm_eq_abs,hs]
  have lower := (norm_le_pi_norm (approaching s 0) 0).trans (norm_le_pi_norm (approaching s) 0)
  simpa [show approaching s 0 0 = 1 from rfl] using lower

private theorem approaching_observed (s : ℝ) : ‖omitLimit (approaching s)‖ = s^2 := by
  change ‖approaching s - approaching s 0 0 • approaching 0‖ = _
  rw [show approaching s 0 0 = 1 from rfl,one_smul]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (sq_nonneg s)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (sq_nonneg s)).mpr
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [approaching,Real.norm_eq_abs,sq_nonneg]
  have lower := (norm_le_pi_norm ((approaching s - approaching 0) 1) 1).trans
    (norm_le_pi_norm (approaching s - approaching 0) 1)
  simpa [approaching,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s)] using lower

/-- Scale both launches so every coordinate has modulus at most one.
The gap at the centre now shrinks with the table gap. -/
theorem omitLimit_family {s : ℝ} (hs : s ∈ Icc 0 1) :
    ∃ u v : LaunchData 2, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ u 0 = ⟨s,0⟩ ∧ v 0 = 0 ∧
      gram u - gram v = s^2 • approaching s ∧ ‖gram u - gram v‖ = s^2 ∧
      ‖omitLimit (gram u) - omitLimit (gram v)‖ = s^4 := by
  let u : LaunchData 2 := ![⟨s,0⟩,0,0,0,0]
  let v : LaunchData 2 := ![0,⟨s^2,0⟩,⟨0,s^2⟩,⟨-1,0⟩,⟨0,-1⟩]
  have h2 : s^2 ≤ 1 := pow_le_one₀ hs.1 hs.2
  have h4 : (s^2)^2 ≤ 1 := pow_le_one₀ (sq_nonneg s) h2
  have eq : gram u - gram v = s^2 • approaching s := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [u,v,gram,bracket,front,Complex.mul_re,approaching]
    ring
  refine ⟨u,v,?_,?_,rfl,rfl,eq,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply le_of_sq_le_sq _ zero_le_one
    fin_cases i <;> norm_num [u,Complex.sq_norm,Complex.normSq_apply]
    nlinarith
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply le_of_sq_le_sq _ zero_le_one
    fin_cases i <;> norm_num [v,Complex.sq_norm,Complex.normSq_apply] <;> nlinarith
  · rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s),approaching_norm h2,mul_one]
  rw [← map_sub,eq,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s),
    approaching_observed]
  ring

/-- Every exponent above one half fails on the unit ball. -/
theorem omitLimit_sharp {α : ℝ} (ha : 1/2 < α) (C : ℝ) :
    ∃ u v : LaunchData 2, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧
      C * ‖omitLimit (gram u) - omitLimit (gram v)‖^α < ‖gram u - gram v‖ := by
  have pos : 0 < 4*α-2 := by linarith
  have small : Tendsto (fun s : ℝ => C * s^(4*α-2)) (𝓝[>] 0) (𝓝 0) := by
    have c := ((Real.continuous_rpow_const pos.le).const_mul C).tendsto 0
    rw [Real.zero_rpow pos.ne',mul_zero] at c
    exact tendsto_nhdsWithin_of_tendsto_nhds c
  obtain ⟨s,hs,lt⟩ := (Eventually.and (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
    (small.eventually (gt_mem_nhds zero_lt_one))).exists
  obtain ⟨u,v,hu,hv,_,_,_,gap,obs⟩ := omitLimit_family (Ioo_subset_Icc_self hs)
  have eq : (s^4)^α = s^(4*α-2) * s^2 := by
    rw [← Real.rpow_natCast_mul hs.1.le,show (↑(4 : ℕ) : ℝ) * α = 4*α-2+2 by push_cast; ring,
      Real.rpow_add hs.1]
    norm_num
  refine ⟨u,v,hu,hv,?_⟩
  rw [obs,gap,eq,← mul_assoc]
  exact mul_lt_of_lt_one_left (sq_pos_of_pos hs.1) lt

theorem omitLimit_not_lipschitz (C : ℝ) :
    ∃ u v : LaunchData 2, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧
      C * ‖omitLimit (gram u) - omitLimit (gram v)‖ < ‖gram u - gram v‖ := by
  simpa using omitLimit_sharp (α := 1) (by norm_num) C

/- Extend the three observed rows to a symmetric array. Each of the two
launches contributes two real factors to this five-column array. -/
private def full (u v : LaunchData 2) (i j : Fin 5) : ℝ :=
  bracket (u i) (u j) - bracket (v i) (v j)

private theorem full_symm (u v : LaunchData 2) (i j : Fin 5) : full u v i j = full u v j i := by
  simp [full,bracket,Complex.mul_re]
  ring

private theorem full_kernel (u v : LaunchData 2) :
    ∃ x : Fin 5 → ℝ, ‖x‖ = 1 ∧ ∀ i, ∑ j, full u v i j * x j = 0 := by
  let A : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun i j =>
    ![(u j).re,(u j).im,(v j).re,(v j).im] i
  have dim : finrank ℝ (Fin 4 → ℝ) < finrank ℝ (Fin 5 → ℝ) := by simp
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) dim)
  let x := ‖z‖⁻¹ • z
  have zero : A.mulVecLin x = 0 := by
    rw [show x = ‖z‖⁻¹ • z from rfl,map_smul,LinearMap.mem_ker.mp hz,smul_zero]
  have ur : ∑ j : Fin 5, (u j).re * x j = 0 := congrFun zero 0
  have ui : ∑ j : Fin 5, (u j).im * x j = 0 := congrFun zero 1
  have vr : ∑ j : Fin 5, (v j).re * x j = 0 := congrFun zero 2
  have vi : ∑ j : Fin 5, (v j).im * x j = 0 := congrFun zero 3
  refine ⟨x,?_,fun i => ?_⟩
  · simp [x,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  simp [full,bracket,Complex.mul_re,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,ur,ui,vr,vi]

variable {u v : LaunchData 2} {R : ℝ}

private theorem full_bound (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (i j : Fin 5) :
    |full u v i j| ≤ 2 * R^2 := by
  have single (a : LaunchData 2) (ha : ‖a‖ ≤ R) : |bracket (a i) (a j)| ≤ R^2 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_star,sq]
    exact mul_le_mul ((norm_le_pi_norm _ _).trans ha) ((norm_le_pi_norm _ _).trans ha)
      (norm_nonneg _) ((norm_nonneg _).trans ha)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (single u hu) (single v hv))

private theorem centre_bound (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    |full u v 0 0| ≤ R^2 := by
  have diag (a : ℂ) : bracket a a = ‖a‖^2 := by
    simp [bracket,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]
  rw [full,diag,diag,abs_sub_le_iff]
  exact ⟨(sub_le_self _ (sq_nonneg _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ _).trans hu) 2),
    (sub_le_self _ (sq_nonneg _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ _).trans hv) 2)⟩

variable {h δ : ℝ} {x : Fin 5 → ℝ}

private theorem residual_sum {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, |a i| ≤ h)
    (hb : ∀ i, |b i| ≤ 1) : |∑ i, a i * b i| ≤ n * h := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have step (i : Fin n) : |a i * b i| ≤ h := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb i)).trans (ha i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)

/- The first three equations of the kernel vector bound columns 0, 3, 4. -/
private theorem front_bound (hx : ∀ j, |x j| ≤ 1)
    (ker : ∀ i, ∑ j, full u v i j * x j = 0)
    (obs : ∀ i j, |full u v (front (m := 2) i) j - δ * approaching 0 i j| ≤ h)
    (i : Fin 3) :
    |δ| * |x (![0,3,4] i)| ≤ 5 * h := by
  have le := residual_sum (obs i) hx
  simp only [sub_mul,Finset.sum_sub_distrib,ker,zero_sub,abs_neg,Nat.cast_ofNat] at le
  rw [← abs_mul]
  rw [Fin.sum_univ_five] at le
  fin_cases i <;> simpa [approaching] using le

/- In each of the two remaining equations the first three entries are
already observed by symmetry. Bound the last two by the launch radius. -/
private theorem back_bound (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (hx : ∀ j, |x j| ≤ 1)
    (ker : ∀ i, ∑ j, full u v i j * x j = 0)
    (obs : ∀ i j, |full u v (front (m := 2) i) j - δ * approaching 0 i j| ≤ h)
    (i j : Fin 5) (col : ∑ k : Fin 3, approaching 0 k j * x (front (m := 2) k) = x i) :
    |δ| * |x i| ≤ 3 * h + 2 * R^2 * |x 3| + 2 * R^2 * |x 4| := by
  let a := ∑ k : Fin 3,
    (full u v (front (m := 2) k) j - δ * approaching 0 k j) * x (front (m := 2) k)
  have first : |a| ≤ 3 * h := by
    simpa only [Nat.cast_ofNat] using residual_sum (n := 3) (fun k => obs k j)
      (fun k => hx (front (m := 2) k))
  have eq : a + full u v j 3 * x 3 + full u v j 4 * x 4 = -(δ * x i) := by
    unfold a
    simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,col]
    have row := ker j
    rw [Fin.sum_univ_five] at row
    rw [Fin.sum_univ_three,full_symm u v _ j,full_symm u v _ j,full_symm u v _ j]
    change (full u v j 0 * x 0 + full u v j 1 * x 1 + full u v j 2 * x 2 - δ * x i) +
      full u v j 3 * x 3 + full u v j 4 * x 4 = _
    linarith only [row]
  have last (k : Fin 5) : |full u v j k * x k| ≤ 2 * R^2 * |x k| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (full_bound hu hv j k) (abs_nonneg _)
  rw [← abs_mul,← abs_neg,← eq]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add first (last 3))) (last 4))

private theorem square_bound (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R)
    (dc : |δ| ≤ R^2) (hn : 0 ≤ h)
    (obs : ∀ i j, |full u v (front (m := 2) i) j - δ * approaching 0 i j| ≤ h) :
    |δ|^2 ≤ 23 * R^2 * h := by
  obtain ⟨x,unit,ker⟩ := full_kernel u v
  have hx (j) : |x j| ≤ 1 := by
    rw [← Real.norm_eq_abs,← unit]
    exact norm_le_pi_norm _ _
  have first := front_bound hx ker obs
  have small (i : Fin 5) (le : |δ| * |x i| ≤ 5 * h) :
      |δ|^2 * |x i| ≤ 23 * R^2 * h := by
    rw [sq,mul_assoc]
    apply (mul_le_mul dc le (by positivity) (sq_nonneg _)).trans
    linarith only [mul_nonneg (sq_nonneg R) hn]
  have last (i j : Fin 5) (col : ∑ k : Fin 3, approaching 0 k j * x (front (m := 2) k) = x i) :
      |δ|^2 * |x i| ≤ 23 * R^2 * h := by
    have le := back_bound hu hv hx ker obs i j col
    have three : |δ| * |x 3| ≤ 5 * h := first 1
    have four : |δ| * |x 4| ≤ 5 * h := first 2
    rw [sq,mul_assoc]
    apply (mul_le_mul_of_nonneg_left le (abs_nonneg δ)).trans
    linarith only [mul_le_mul_of_nonneg_right dc hn,
      mul_le_mul_of_nonneg_left three (sq_nonneg R),mul_le_mul_of_nonneg_left four (sq_nonneg R)]
  have all : ‖|δ|^2 • x‖ ≤ 23 * R^2 * h := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 23 * R^2 * h)).mpr
    intro i
    rw [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    fin_cases i
    · exact small 0 (first 0)
    · exact last 1 3 (by simp [Fin.sum_univ_three,approaching,front])
    · exact last 2 4 (by simp [Fin.sum_univ_three,approaching,front])
    · exact small 3 (first 1)
    · exact small 4 (first 2)
  rwa [norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at all

/-- The square of the missing centre is controlled by the observed difference. -/
theorem omitLimit_centre_sq (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    |(gram u - gram v) 0 0|^2 ≤ 23 * R^2 * ‖omitLimit (gram u) - omitLimit (gram v)‖ := by
  rw [← map_sub]
  apply square_bound hu hv (centre_bound hu hv) (norm_nonneg _)
  intro i j
  rw [← Real.norm_eq_abs]
  let w := omitLimit (gram u - gram v)
  exact (norm_le_pi_norm (w i) j).trans (norm_le_pi_norm w i)

/-- The inverse on the tables of launches of radius R is Hölder of
exponent one half in the coordinate sup norms. -/
theorem omitLimit_holder (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖gram u - gram v‖ ≤ 7 * R * Real.sqrt ‖omitLimit (gram u) - omitLimit (gram v)‖ := by
  let g := gram u - gram v
  let δ := g 0 0
  let h := ‖omitLimit g‖
  have rn := (norm_nonneg _).trans hu
  have hn : 0 ≤ h := norm_nonneg _
  have centre : |δ| ≤ R^2 := centre_bound hu hv
  have large : ‖g‖ ≤ 2 * R^2 := by
    have pos : 0 ≤ 2 * R^2 := by positivity
    refine (pi_norm_le_iff_of_nonneg pos).mpr fun i =>
      (pi_norm_le_iff_of_nonneg pos).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact full_bound hu hv (front (m := 2) i) j
  have size : ‖δ • approaching 0‖ = |δ| := by
    rw [norm_smul,approaching_norm (by norm_num),mul_one,Real.norm_eq_abs]
  have cost : h ≤ 3 * R^2 := by
    apply (norm_sub_le g (δ • approaching 0)).trans
    rw [size]
    linarith only [large,centre]
  have root : h ≤ 2 * R * Real.sqrt h := by
    have le : Real.sqrt h ≤ 2 * R :=
      Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [cost,sq_nonneg R]⟩
    simpa only [← sq,Real.sq_sqrt hn] using mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg h)
  have missing : |δ| ≤ 5 * R * Real.sqrt h := by
    have bound : |δ|^2 ≤ 23 * R^2 * h := by
      simpa only [← map_sub] using omitLimit_centre_sq hu hv
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hn]
    linarith only [bound,mul_nonneg (sq_nonneg R) hn]
  rw [← map_sub]
  apply (norm_le_norm_sub_add g (δ • approaching 0)).trans
  rw [size]
  change h + |δ| ≤ 7 * R * Real.sqrt h
  linarith only [root,missing]

end
end APulso.Interference.Cosine.Profile.Products
