import APulso.ForcedLinear

/-! Pass from the forced mild equation to the right derivative of each
Fourier coefficient. Only continuity of the source at that key is used. -/

namespace APulso.Forced
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.MildState Toromi.LocalH3
open Toromi.TimeDuhamel Toromi.MildRestart Toromi.MildEquation Set
noncomputable section

variable {T : ℝ}

/-- Differentiate one heat convolution by the integrating factor. -/
private theorem heat_ode {w f : ℝ → CVec} (cf : Continuous f) (a : CVec) (r : ℝ)
    (eq : ∀ t ∈ Icc 0 T, w t = Real.exp (-t*r) • a +
      ∫ s in (0:ℝ)..t, Real.exp (-(t-s)*r) • f s) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt w ((-r) • w t + f t) (Ici t) t := by
  let q s := Real.exp (s*r) • f s
  let Q s := a + ∫ x in (0:ℝ)..s, q x
  have formula (s : ℝ) (hs : s ∈ Icc 0 T) : w s = Real.exp (-s*r) • Q s := by
    rw [eq s hs]
    dsimp only [Q]
    rw [smul_add, ← intervalIntegral.integral_smul]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [q]
    rw [smul_smul, ← Real.exp_add, show -(s-x)*r = -s*r + x*r by ring]
  have cq : Continuous q := (Real.continuous_exp.comp
    (continuous_id.mul continuous_const)).smul cf
  have dQ : HasDerivAt Q (q t) t :=
    (intervalIntegral.integral_hasDerivAt_right (cq.intervalIntegrable 0 t)
      cq.stronglyMeasurable.stronglyMeasurableAtFilter cq.continuousAt).const_add a
  have de : HasDerivAt (fun s : ℝ => Real.exp (-s*r)) (Real.exp (-t*r)*(-r)) t := by
    simpa using ((hasDerivAt_id t).neg.mul_const r).exp
  have at_t := formula t ⟨ht.1, ht.2.le⟩
  have id : Real.exp (-t*r) • q t + (Real.exp (-t*r)*(-r)) • Q t =
      (-r) • w t + f t := by
    rw [at_t]
    simp only [q, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]
    rw [mul_neg, mul_comm (Real.exp _), add_comm]
  rw [← id]
  exact ((de.smul dQ).hasDerivWithinAt.congr formula at_t).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ht)

variable {g : ℝ → State} {a : State} {u : Path State T}

private theorem mode_equation (hT : 0 ≤ T) (cg : Continuous g)
    (mild : u = linear a cg T + integrate hT kernel u u) (k : Lattice)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => evaluation k (atTime hT u s))
      ((-(length k)^2) • evaluation k (atTime hT u t) +
        (force k (atTime hT u t) + evaluation k (g t))) (Ici t) t := by
  let F s := force k (atTime hT u s)
  let G s := evaluation k (g s)
  have cF : Continuous F := (continuous_force k).comp (continuous_atTime hT u)
  have cG : Continuous G := (evaluation k).continuous.comp cg
  apply heat_ode (cF.add cG) (evaluation k a) (length k^2) _ ht
  intro x hx
  let y : Icc (0:ℝ) T := ⟨x, hx⟩
  have eq := congrArg (fun v : Path State T => evaluation k (v y)) mild
  simp only [ContinuousMap.add_apply, map_add, linear_mode, extracted_integral] at eq
  rw [atTime, projIcc_of_mem _ hx]
  change evaluation k (u y) = _
  rw [eq]
  let E (s : ℝ) := Real.exp (-(x-s)*length k^2)
  have cE : Continuous E := by unfold E; fun_prop
  have rev := intervalIntegral.integral_comp_sub_left (a := 0) (b := x)
    (fun s => E s • F s) x
  simp only [E, sub_sub_cancel, sub_self, sub_zero] at rev
  change _ + (∫ s in (0:ℝ)..x, Real.exp (-s*length k^2) • F (x-s)) =
    _ + ∫ s in (0:ℝ)..x, E s • (F s + G s)
  rw [rev]
  simp only [smul_add]
  rw [intervalIntegral.integral_add (f := fun s => E s • F s) (g := fun s => E s • G s)
    ((cE.smul cF).intervalIntegrable _ _)
    ((cE.smul cG).intervalIntegrable _ _)]
  exact (add_right_comm _ _ _).trans (add_assoc _ _ _)

private theorem force_raw (k : Lattice) (x : State) :
    (length k^3)⁻¹ • force k x = bilinear (raw x) (raw x) k := by
  rw [force_mode, weighted]
  by_cases hk : k = 0
  · have hz := (product_admissible (raw_admissible x) (raw_admissible x) (raw_converges x x)).1
    rw [hk, hz, smul_zero, smul_zero]
  exact inv_smul_smul₀ (pow_ne_zero _ (zero_lt_one.trans_le (frequency_gap hk)).ne') _

theorem equation (hT : 0 ≤ T) (cg : Continuous g)
    (mild : u = linear a cg T + integrate hT kernel u u) (k : Lattice)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => raw (atTime hT u s) k)
      (vectorField 1 (raw (atTime hT u t)) k + raw (g t) k) (Ici t) t := by
  have d := (mode_equation hT cg mild k ht).const_smul (length k^3)⁻¹
  rw [smul_add, smul_add, force_raw, smul_comm, ← add_assoc] at d
  rw [vectorField, one_smul]
  exact d

theorem initial (hT : 0 ≤ T) (cg : Continuous g)
    (mild : u = linear a cg T + integrate hT kernel u u) :
    atTime hT u 0 = a := by
  let start : Icc (0:ℝ) T := ⟨0, le_rfl, hT⟩
  have eq := congrArg (fun v : Path State T => v start) mild
  simp only [ContinuousMap.add_apply, physical_lag,
    show (start:ℝ) = 0 from rfl, intervalIntegral.integral_same, add_zero] at eq
  change u start = freeState 0 a + ∫ s in (0:ℝ)..0, freeState (0-s) (g s) at eq
  rw [intervalIntegral.integral_same, add_zero] at eq
  rw [atTime, projIcc_of_mem _ (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)]
  exact eq.trans (Subtype.ext (heatMap_zero a.val))

end
end APulso.Forced
