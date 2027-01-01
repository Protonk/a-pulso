import APulso.UnitPeriod
import APulso.InteriorMean
import APulso.CutLarge

/-! A test of a proposed periodic breakdown from rest. All input
hypotheses are on the physical fields in the unit cell. The velocity
need only vanish in its normal component on three faces. -/

namespace APulso.UnitPeriod
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open Toromi.TorusSeries TerminalRows CutFlow Real Filter Set
open scoped ContDiff Topology
noncomputable section

variable {U F : Field} {P : Scalar} {K : Set Space}

/-- The centered physical cube is closed. An interior support hypothesis
on its intersection with the support of the lift suffices. -/
theorem faces (inside : K ⊆ {y | ∀ i, |y i| < 1 / 2})
    (support : ∀ t ∈ Ico (0:ℝ) 1,
      tsupport (fun y => U (t,y)) ∩ {y | ∀ i, |y i| ≤ 1 / 2} ⊆ K)
    (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) (j : Fin 3)
    (x : Point) (hx : x ∈ Icc (fun _ => -π) (fun _ => -π + 2 * π)) (edge : x j = -π) :
    lift U t j x = 0 := by
  have eq : |lab x j| = 1 / 2 := by
    rw [lab_apply,edge,abs_mul,abs_of_pos (inv_pos.mpr c_pos),abs_neg,abs_of_pos pi_pos,
      inv_mul_eq_div,div_eq_iff c_pos.ne',c]
    ring
  have cube (i : Fin 3) : |lab x i| ≤ 1 / 2 := by
    have bound : |x i| ≤ π :=
      abs_le.mpr ⟨hx.1 i,(hx.2 i).trans (by ring_nf; exact le_rfl)⟩
    rw [lab_apply,abs_mul,abs_of_pos (inv_pos.mpr c_pos),inv_mul_eq_div,div_le_iff₀ c_pos,c]
    linarith
  have vanishes : U (t,lab x) = 0 := by
    by_contra ne
    have mem : lab x ∈ tsupport (fun y => U (t,y)) := subset_closure ne
    exact eq.not_lt (inside (support t ht ⟨mem,cube⟩) j)
  simp [lift,vanishes]

/-- The physical motion reaches every earlier request. At the first
miss, a finite set of modes witnesses the loss after every permitted
deletion. Fix the earlier date and the allowance before finding the set. -/
def FirstMiss (U F : Field) : Prop :=
  ∃ u g : ℝ → State, Run u g 0 1 ∧ (u 0).val = 0 ∧
    (∀ t ∈ Ico (0:ℝ) 1, velocity (u t).val = lift U t) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ k, (g t).val k = projection k (spatialMode (lift F t) k)) ∧
    (∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × Point => velocity (g z.1).val j z.2)
      (Icc (0:ℝ) 1 ×ˢ univ)) ∧
    (∀ t ∈ Ico (0:ℝ) 1, (forcedEndpoint g 0 t (u 0)).isSome) ∧
    (∀ t ≥ 1, forcedEndpoint g 0 t (u 0) = none) ∧
    (∀ r ∈ Ico (0:ℝ) 1, ∃ᶠ t in 𝓝[<] (1:ℝ),
      matchedThreshold ≤ Real.sqrt (1-t) * matchedRate u g r t) ∧
    ∀ r ∈ Ico (0:ℝ) 1, ∀ L : ℝ, ∃ᶠ t in 𝓝[<] (1:ℝ), r < t ∧ t < 1 ∧
      ∃ A : Finset Lattice, ∀ D : Finset Lattice, D.card * Real.sqrt (1-t) ≤ L →
        1/262144000 ≤ Real.sqrt (1-t) * ∑ k ∈ A \ D, matched u g r t k

/-- Only the equations, periodicity, smoothness, support of the velocity,
initial datum and unbounded speeds enter. The nonexistence of a global
solution is not an input. -/
theorem breakdown
    (hu : ContDiffOn ℝ ∞ U (Ico (0:ℝ) 1 ×ˢ univ))
    (hp : ContDiffOn ℝ ∞ P (Ico (0:ℝ) 1 ×ˢ univ))
    (hf : ContDiff ℝ ∞ F)
    (up : ∀ t ∈ Ico (0:ℝ) 1, ∀ x i, U (t,x + axis i) = U (t,x))
    (pp : ∀ t ∈ Ico (0:ℝ) 1, ∀ x i, P (t,x + axis i) = P (t,x))
    (fp : ∀ t ∈ Ici (0:ℝ), ∀ x i, F (t,x + axis i) = F (t,x))
    (inside : K ⊆ {y | ∀ i, |y i| < 1 / 2})
    (support : ∀ t ∈ Ico (0:ℝ) 1,
      tsupport (fun y => U (t,y)) ∩ {y | ∀ i, |y i| ≤ 1 / 2} ⊆ K)
    (initial : ∀ x, U (0,x) = 0)
    (div : ∀ t ∈ Ico (0:ℝ) 1, ∀ x, divergence U t x = 0)
    (eq : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x, residual (c⁻¹ ^ 2) U P t x = F (t,x))
    (high : ∀ B : ℝ, ∃ t ∈ Ico (0:ℝ) 1, ∃ y, B < ‖U (t,y)‖) : FirstMiss U F := by
  have period (t) (ht : t ∈ Ico (0:ℝ) 1) (j x i) :
      lift U t j (line x i (2 * π)) = lift U t j x := by
    rw [lift,lift,lab_period,up t ht]
  have mean (t) (ht : t ∈ Ico (0:ℝ) 1) : spatialMode (lift U t) 0 = 0 := by
    have sm (j) : ContDiff ℝ ∞ (lift U t j) :=
      contDiffOn_univ.mp ((lift_smooth hu j).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht,mem_univ _⟩))
    ext j
    exact mean_zero_of_face (fun _ => -π) sm (period t ht) (fun _ _ => rfl)
      (lift_divergence hu div ht) (faces inside support t ht) j
  have flow : PhysicalFlow (lift U) (pressure P) (lift F) 0 1 := by
    refine ⟨zero_lt_one,lift_smooth hu,pressure_smooth hp,lift_smooth hf.contDiffOn,
      period,?_,?_,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,mean,
      fun _ ht => lift_divergence hu div ht,momentum hu hp eq⟩
    · intro t ht x i
      rw [pressure,pressure,lab_period,pp t ht]
    · intro t ht j x i
      rw [lift,lift,lab_period,fp t ht.1]
  obtain ⟨u,g,run,same,project,smooth,_⟩ := flow.run
  have miss : ¬ TerminalJoin.Joins u g 0 1 := no_join_of_speed same (lift_high high)
  obtain ⟨before,after⟩ := run.endpoint_cutoff miss
  refine ⟨u,g,run,?_,same,project,smooth,before,after,
    fun _ hr => missed_matched_bound run hr miss,fun r hr L => ?_⟩
  · have sm := (OpeningWeight.sobolev_fourier 0 _ (u 0).property.1.1
      (lower_order (u 0).property.1.1 (by decide) (u 0).property.2)).1
    funext k
    ext j
    rw [← TorusExtraction.extract_velocity _ sm, same 0 (left_mem_Ico.mpr zero_lt_one)]
    simp [lift,initial,Interpretation.fourierCoeff,Interpretation.mean1]
  · rw [show (1:ℝ)/262144000 = 1/8192/32000 by norm_num]
    exact matched_bound_of_slope run (by norm_num) (missed_slope_bound run miss) hr L

end
end APulso.UnitPeriod
