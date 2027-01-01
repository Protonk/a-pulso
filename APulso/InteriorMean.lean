import APulso.PeriodicInput

/-! Average a normal velocity on one face of a period cube. The face
average removes every mode with a nonzero tangential frequency.
Incompressibility removes the normal component of each remaining
nonconstant mode. Thus this average reads the spatial mean. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.TorusSeries Toromi.PeriodicStability Set
open scoped ContDiff InnerProductSpace
noncomputable section

namespace InteriorMean

private def tangent (j : Fin 3) (k : Lattice) : Lattice :=
  (if j = 0 then 0 else k.1, if j = 1 then 0 else k.2.1, if j = 2 then 0 else k.2.2)

private theorem axial {k : Lattice} {j : Fin 3} {v : CVec}
    (nz : k ≠ 0) (axis : tangent j k = 0) (sol : inner ℂ (freq k) v = 0) : v j = 0 := by
  obtain ⟨p,q,r⟩ := k
  fin_cases j <;> simp [tangent] at axis <;> obtain ⟨rfl,rfl⟩ := axis <;>
    simp at nz <;> simpa [PiLp.inner_apply,freq,Fin.sum_univ_three,RCLike.inner_apply,nz] using sol

private def face (lo : Point) (j : Fin 3) (x : Point) : Point :=
  lo + Function.update x j 0

private theorem phase (lo : Point) (j : Fin 3) (x : Point) (k : Lattice) :
    character k (face lo j x) = character k lo * character (tangent j k) x := by
  have split : angle k (face lo j x) = angle k lo + angle (tangent j k) x := by
    fin_cases j <;> simp [face,Function.update_apply,angle,tangent,vector,Fin.sum_univ_three] <;>
      ring
  rw [character,split,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

private def mode (lo : Point) (j : Fin 3) (a : Coeffs) (k : Lattice) :
    C(↥Extract.cube, ℂ) :=
  ⟨fun x => character k (face lo j x.val) * a k j, by
    simp_rw [phase]
    have cont : Continuous (angle (tangent j k)) :=
      continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
    have arg := Complex.continuous_ofReal.comp cont
    exact (continuous_const.mul
      (((arg.const_mul Complex.I).cexp).comp continuous_subtype_val)).mul continuous_const⟩

private theorem read_mode (lo : Point) (j : Fin 3) (a : Coeffs)
    (sol : ∀ k, inner ℂ (freq k) (a k) = 0) (k : Lattice) :
    Extract.read 0 (mode lo j a k) = if k = 0 then a 0 j else 0 := by
  let b (p : Lattice) := if p = tangent j k then character k lo * a k j else 0
  have summ : Summable fun p => ‖b p‖ :=
    summable_of_ne_finset_zero (s := {tangent j k})
      (fun p hp => by simp [b,show p ≠ tangent j k by simpa using hp])
  have repr (x : ↥Extract.cube) : mode lo j a k x = series b (0 + x.val) := by
    rw [zero_add,series,tsum_eq_single (tangent j k)]
    · change character k (face lo j x.val) * a k j = _
      rw [phase]
      simp only [b,if_true]
      ring
    intro p hp
    simp [b,hp]
  rw [Extract.shifted summ 0 0 _ repr]
  have unit0 : character 0 0 = 1 := by simp [character,angle]
  rw [unit0,one_mul]
  by_cases h : k = 0
  · subst k
    have z : tangent j 0 = 0 := by fin_cases j <;> rfl
    simp [b,z,character,angle,vector,Fin.sum_univ_three]
  rw [if_neg h]
  by_cases axis : tangent j k = 0
  · simp [b,axial h axis (sol k)]
  simp [b,Ne.symm axis]

/-- Absolute summability permits averaging on a face term by term. -/
theorem normal_mean (lo : Point) {a : Coeffs} (summ : Summable (profile 0 a))
    (sol : ∀ k, inner ℂ (freq k) (a k) = 0) (j : Fin 3)
    (zero : ∀ x ∈ Icc lo (fun i => lo i + 2 * Real.pi), x j = lo j → velocity a j x = 0) :
    a 0 j = 0 := by
  have sm : Summable (mode lo j a) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ summ
    intro k
    simp only [profile,pow_zero,one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    change ‖character k (face lo j x.val) * a k j‖ ≤ ‖a k‖
    rw [norm_mul,unit,one_mul]
    exact PiLp.norm_apply_le _ _
  have vanishes : ∑' k, mode lo j a k = 0 := by
    apply ContinuousMap.ext
    intro x
    let ev : C(↥Extract.cube, ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ x
    refine (ev.map_tsum sm).trans (zero (face lo j x.val) ?_ ?_)
    · constructor
      · intro i
        change lo i ≤ lo i + Function.update x.val j 0 i
        rw [le_add_iff_nonneg_right,Function.update_apply]
        exact ite_nonneg le_rfl (x.property.1 i)
      intro i
      change lo i + Function.update x.val j 0 i ≤ lo i + 2 * Real.pi
      rw [add_le_add_iff_left,Function.update_apply]
      split
      · positivity
      exact x.property.2 i
    · simp [face]
  have value := (Extract.read 0).map_tsum sm
  rw [vanishes,map_zero] at value
  simp_rw [read_mode lo j a sol] at value
  simpa using value.symm

end InteriorMean

/-- One lower face per coordinate suffices. The centered period cube uses
`lo = fun _ => -Real.pi`. Only the normal component is tested on each face. -/
theorem mean_zero_of_face (lo : Point) {F : Fin 3 → Point → ℂ}
    (smooth : ∀ j, ContDiff ℝ ∞ (F j))
    (period : ∀ j x i, F j (line x i (2 * Real.pi)) = F j x)
    (real : ∀ j x, (F j x).im = 0)
    (div : ∀ x, ∑ i, dx i (F i) x = 0)
    (face : ∀ j, ∀ x ∈ Icc lo (fun i => lo i + 2 * Real.pi), x j = lo j → F j x = 0) :
    ∀ j, Interpretation.fourierCoeff (fun x y z => F j (TorusExtraction.point x y z))
      (EndpointConversion.wave 0) = 0 := by
  obtain ⟨a,eq,_,summ⟩ := periodic_coefficients smooth period real
  have sol := solenoidal_of_divergence summ (by rw [eq]; exact div)
  intro j
  rw [← eq,TorusExtraction.extract_velocity _ (summ 0)]
  exact InteriorMean.normal_mean lo (summ 0) sol j (by rw [eq]; exact face j)

end
end APulso
