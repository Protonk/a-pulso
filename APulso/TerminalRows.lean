import APulso.RelayLate
import APulso.OutputMass
import APulso.TripError

/-! Every fixed Fourier coefficient has a left limit at a finite
terminal time. The estimates concern only the attained prefixes. The
limiting array need not be supplied as a State. -/

namespace APulso.TerminalRows
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter
open scoped Topology InnerProductSpace
noncomputable section

/-- No value or equation for u at T enters these hypotheses. -/
structure Run (u g : ℝ → State) (s T : ℝ) : Prop where
  lt : s < T
  force : ContinuousOn (fun r => hilbert5 (g r)) (Icc s T)
  arc : ∀ t ∈ Ico s T, Arc u (fun r => (g r).val) s t

/-- The left filter ignores the unspecified value of u at T. -/
def trace (u : ℝ → State) (T : ℝ) : Coeffs :=
  fun k => limUnder (𝓝[<] T) (fun t => (u t).val k)

/-- The heat, nonlinear and forcing bounds for a single row. -/
def speed (u g : ℝ → State) (s T : ℝ) (k : Lattice) : ℝ :=
  let M := RelayLate.reserve (u s) g s T
  length k ^ 2 * Real.sqrt M + length k * M +
    sSup ((fun r => ‖(g r).val k‖) '' Icc s T)

variable {u g v : ℝ → State} {s T t r : ℝ}

theorem Run.force3 (h : Run u g s T) :
    ContinuousOn (fun r => hilbert3 (g r)) (Icc s T) :=
  ((lowerOperator 2).continuous.comp_continuousOn h.force).congr fun _ _ =>
    (Primitive.lower5 _).symm

theorem Run.energy_le (h : Run u g s T) (ht : t ∈ Ico s T) :
    energy (u t) ≤ RelayLate.reserve (u s) g s T :=
  (show RelayLate.Prefix (u s) g s T t u from
    ⟨Ico_subset_Icc_self ht, rfl, h.arc t ht⟩).energy_le h.force3

theorem Run.row (h : Run u g s T) (ht : t ∈ Ico s T) (k : Lattice) :
    ‖(u t).val k‖ ≤ Real.sqrt (RelayLate.reserve (u s) g s T) := by
  have a : HasSum (fun q => ‖(u t).val q‖^2) (energy (u t)) := by
    simpa [profile, Brocot.energy_eq] using Brocot.squares (u t) 0 (by decide)
  exact Real.le_sqrt_of_sq_le ((a.summable.le_tsum k (fun _ _ => sq_nonneg _)).trans
    (a.tsum_eq.trans_le (h.energy_le ht)))

/-- The nonlinear bound uses the length of the output, regardless
of how long either input to the convolution may be. -/
theorem Run.rate (h : Run u g s T) (ht : t ∈ Ico s T) (k : Lattice) :
    ‖vectorField 1 (u t).val k + (g t).val k‖ ≤ speed u g s T k := by
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [vectorField, one_smul, PeriodicStability.laplacian]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_smul, norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h.row ht k) (sq_nonneg _)
    · exact (Trip.nonlinear _ _).trans
        (mul_le_mul_of_nonneg_left (h.energy_le ht) (norm_nonneg _))
  · exact le_csSup (isCompact_Icc.bddAbove_image (OutputMass.row_cont h.force3 k).norm)
      (mem_image_of_mem _ (Ico_subset_Icc_self ht))

private theorem Run.forward (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico s T)
    (le : r ≤ t) (k : Lattice) :
    ‖(u t).val k - (u r).val k‖ ≤ speed u g s T k * (t-r) := by
  have a := (h.arc t ht).restrict hr.1 le_rfl
  exact norm_image_sub_le_of_norm_deriv_right_le_segment (OutputMass.row_cont a.regular k)
    (fun v hv => a.equation v hv k)
    (fun v hv => h.rate ⟨hr.1.trans hv.1, hv.2.trans ht.2⟩ k) t (right_mem_Icc.mpr le)

/-- One constant works on every attained prefix. -/
theorem Run.increment (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Ico s T)
    (k : Lattice) : ‖(u t).val k - (u r).val k‖ ≤ speed u g s T k * |t-r| := by
  rcases le_total r t with le | le
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]
    exact h.forward hr ht le k
  rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr le)]
  exact h.forward ht hr le k

theorem Run.lipschitz (h : Run u g s T) (k : Lattice) :
    LipschitzOnWith (speed u g s T k).toNNReal (fun t => (u t).val k) (Ico s T) := by
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro t ht r hr
  rw [Real.norm_eq_abs]
  exact (h.increment hr ht k).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
    (abs_nonneg _))

theorem Run.tendsto (h : Run u g s T) (k : Lattice) :
    Tendsto (fun r => (u r).val k) (𝓝[<] T) (𝓝 (trace u T k)) := by
  have c : Cauchy (𝓝[<] T) := cauchy_nhds.mono nhdsWithin_le_nhds
  exact (c.map_of_le (h.lipschitz k).uniformContinuousOn
    (le_principal_iff.mpr (Ico_mem_nhdsLT h.lt))).le_nhds_lim

/-- The error bound uses the remaining time, even if there is no
attained interval with right endpoint T. -/
theorem Run.error (h : Run u g s T) (hr : r ∈ Ico s T) (k : Lattice) :
    ‖trace u T k - (u r).val k‖ ≤ speed u g s T k * (T-r) := by
  have a : Tendsto (fun t => t - r) (𝓝[<] T) (𝓝 (T-r)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  refine le_of_tendsto_of_tendsto ((h.tendsto k).sub tendsto_const_nhds).norm
    (tendsto_const_nhds.mul a) ?_
  filter_upwards [Ico_mem_nhdsLT hr.2] with t ht
  exact h.forward hr ⟨hr.1.trans ht.1, ht.2⟩ ht.1 k

theorem Run.unique (h : Run u g s T) {a : Coeffs}
    (ha : ∀ k, Tendsto (fun r => (u r).val k) (𝓝[<] T) (𝓝 (a k))) :
    a = trace u T :=
  funext fun k => tendsto_nhds_unique (ha k) (h.tendsto k)

theorem Run.existsUnique (h : Run u g s T) :
    ∃! a : Coeffs, ∀ k, Tendsto (fun r => (u r).val k) (𝓝[<] T) (𝓝 (a k)) :=
  ⟨trace u T, h.tendsto, fun _ ha => h.unique ha⟩

/-- The topology here is the product topology on Fourier arrays. -/
theorem Run.tendsto_coeffs (h : Run u g s T) :
    Tendsto (fun r => (u r).val) (𝓝[<] T) (𝓝 (trace u T)) :=
  tendsto_pi_nhds.mpr h.tendsto

/-- Agreement on a left neighborhood suffices. In particular the
assigned values at and beyond T may be changed freely. -/
theorem Run.trace_congr (h : Run u g s T) (agree : v =ᶠ[𝓝[<] T] u) :
    trace v T = trace u T := by
  funext k
  exact ((h.tendsto k).congr' (agree.symm.mono fun _ e =>
    congrArg (fun x : State => x.val k) e)).limUnder_eq

/-- The limiting array has zero mean, Fourier reality and
transversality. This assertion has no Sobolev regularity premise
at the endpoint. -/
theorem Run.admissible (h : Run u g s T) : PeriodicStability.admissible (trace u T) := by
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (h.tendsto 0) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun t => (u t).property.1.1.symm))
  · intro k
    have c : Continuous conjVec :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
        (continuous_pi fun i => continuous_star.comp (PiLp.continuous_apply 2 _ i))
    exact tendsto_nhds_unique (h.tendsto (-k)) (((c.tendsto _).comp (h.tendsto k)).congr'
      (Eventually.of_forall fun t => ((u t).property.1.2.1 k).symm))
  · intro k
    have c : Continuous (fun z : CVec => inner ℂ (freq k) z) :=
      continuous_const.inner (𝕜 := ℂ) continuous_id
    exact tendsto_nhds_unique ((c.tendsto _).comp (h.tendsto k)) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun t => ((u t).property.1.2.2 k).symm))

/-- Any attained extension has precisely these terminal coefficients. -/
theorem Run.trace_eq (h : Run u g s T) (agree : EqOn v u (Ico s T))
    (arc : Arc v (fun r => (g r).val) s T) :
    trace u T = (v T).val := by
  refine (h.unique ?_).symm
  intro k
  have atT := OutputMass.row_cont arc.regular k T (right_mem_Icc.mpr h.lt.le)
  have incl : 𝓝[<] T ≤ 𝓝[Icc s T] T := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Icc_mem_nhdsLT h.lt))
  refine (atT.tendsto.mono_left incl).congr' ?_
  filter_upwards [Ico_mem_nhdsLT h.lt] with t ht
  exact congrArg (fun x : State => x.val k) (agree ht)

end
end APulso.TerminalRows
