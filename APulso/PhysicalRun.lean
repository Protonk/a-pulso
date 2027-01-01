import APulso.PeriodicInput
import APulso.PeriodicBreakdown
import APulso.ProjectMomentum
import Toromi.LifetimeComparisonProjection

/-! From periodic fields in paper units to an actual run. The solution
is given only before T. The prescribed force is smooth through T and
may contain a gradient. Only the velocity is assumed to have mean zero. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open Toromi.TorusSeries TerminalRows CutFlow Filter Set
open scoped ContDiff InnerProductSpace Topology
noncomputable section

/-- Read one vector coefficient of a physical field on the periodic cover. -/
def spatialMode (F : Fin 3 → Point → ℂ) (k : Lattice) : CVec :=
  WithLp.toLp 2 fun j => Interpretation.fourierCoeff
    (fun x y z => F j (TorusExtraction.point x y z)) (EndpointConversion.wave k)

/-- Physical data on the two time intervals. No pressure gauge or
Fourier convergence assumption is needed. -/
structure PhysicalFlow (V : ℝ → Fin 3 → Point → ℂ) (P : ℝ → Point → ℂ)
    (F : ℝ → Fin 3 → Point → ℂ) (s T : ℝ) : Prop where
  lt : s < T
  velocity_smooth : ∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × Point => V z.1 j z.2) (Ico s T ×ˢ univ)
  pressure_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Point => P z.1 z.2) (Ico s T ×ˢ univ)
  force_smooth : ∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × Point => F z.1 j z.2) (Icc s T ×ˢ univ)
  velocity_period : ∀ t ∈ Ico s T, ∀ j x i, V t j (line x i (2 * Real.pi)) = V t j x
  pressure_period : ∀ t ∈ Ico s T, ∀ x i, P t (line x i (2 * Real.pi)) = P t x
  force_period : ∀ t ∈ Icc s T, ∀ j x i, F t j (line x i (2 * Real.pi)) = F t j x
  velocity_real : ∀ t ∈ Ico s T, ∀ j x, (V t j x).im = 0
  force_real : ∀ t ∈ Icc s T, ∀ j x, (F t j x).im = 0
  mean : ∀ t ∈ Ico s T, spatialMode (V t) 0 = 0
  divergence : ∀ t ∈ Ico s T, ∀ x, ∑ i, dx i (V t i) x = 0
  momentum : Momentum V P F s T

namespace PhysicalFlow

variable {V F : ℝ → Fin 3 → Point → ℂ} {P : ℝ → Point → ℂ}
    {s T H : ℝ} {u : ℝ → State} {f : ℝ → Coeffs}

private theorem slice {W : ℝ × Point → ℂ} {I : Set ℝ}
    (h : ContDiffOn ℝ ∞ W (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ ∞ (fun x : Point => W (t,x)) :=
  contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨ht,mem_univ _⟩))

private theorem force_modes (h : PhysicalFlow V P F s T) :
    ∃ f : ℝ → Coeffs, (∀ t ∈ Icc s T, velocity (f t) = F t) ∧
      (∀ t ∈ Icc s T, ∀ k, f t (-k) = conjVec (f t k)) ∧
      (∀ n, Rows (Icc s T) n f) ∧
      ∀ t ∈ Icc s T, f t = spatialMode (F t) := by
  choose! f same real sm using fun t (ht : t ∈ Icc s T) =>
    periodic_coefficients (F := F t) (fun j => slice (h.force_smooth j) ht)
      (h.force_period t ht) (h.force_real t ht)
  refine ⟨f,same,real,fun n => Rows.of_components fun j => ?_,fun t ht => ?_⟩
  · apply smooth_coefficients h.lt (fun t ht => component _ j (sm t ht 0))
    apply (h.force_smooth j).congr
    exact fun z hz => congrFun (congrFun (same z.1 hz.1) j) z.2
  · rw [← same t ht]
    funext k
    ext j
    exact (TorusExtraction.extract_velocity _ (sm t ht 0) k j).symm

private theorem prefix_arc (h : PhysicalFlow V P F s T)
    (same : ∀ t ∈ Ico s T, velocity (u t).val = V t)
    (raw : ∀ t ∈ Icc s T, velocity (f t) = F t)
    (rows : Rows (Icc s T) 0 f) (hH : H ∈ Ioo s T) :
    Arc u (fun t k => projection k (f t k)) s H := by
  have inc : Icc s H ⊆ Ico s T := fun _ ht => ⟨ht.1,ht.2.trans_lt hH.2⟩
  have sub := inc.trans Ico_subset_Icc_self
  choose! p sm eq using fun t (ht : t ∈ Ico s T) =>
    periodic_synthesis (F := P t) (slice h.pressure_smooth ht) (h.pressure_period t ht)
  have hv : ∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × Point => velocity (u z.1).val j z.2)
      (Icc s H ×ˢ univ) := fun j =>
    ((h.velocity_smooth j).mono (prod_mono inc (Subset.refl _))).congr
      (fun z hz => congrFun (congrFun (same z.1 (inc hz.1)) j) z.2)
  have hp := smooth_coefficients (a := p) hH.1 (fun t ht => sm t (inc ht))
    ((h.pressure_smooth.mono (prod_mono inc (Subset.refl _))).congr
      (fun z hz => congrFun (eq z.1 (inc hz.1)) z.2)) 0
  have hf : Rows (Icc s H) 0 f := by
    refine ⟨?_,fun k => (rows.cont k).mono sub⟩
    intro n
    obtain ⟨C,cap⟩ := rows.rapid n
    exact ⟨C,fun t ht => cap t (sub ht)⟩
  apply Momentum.arc hH.1 (physical_rows hH.1 hv 1) hf hp
  intro t ht j x
  have inside : t ∈ Ioo s T := ⟨ht.1,ht.2.trans hH.2⟩
  have before := Ioo_subset_Ico_self inside
  dsimp only
  rw [same t before,eq t before,raw t (Ico_subset_Icc_self before)]
  apply (h.momentum t inside j x).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds inside.1 inside.2] with y hy
  rw [same y (Ioo_subset_Ico_self hy)]

/-- Momentum at frequency zero determines the force mean. Continuity of
the force alone takes this identity to the missing date. -/
private theorem mean_force (st : s < T) (rows : Rows (Icc s T) 0 f)
    (arcs : ∀ H ∈ Ioo s T, Arc u (fun t k => projection k (f t k)) s H) :
    ∀ t ∈ Icc s T, f t 0 = 0 := by
  have zero : EqOn (fun t => f t 0) (fun _ => 0) (Ioo s T) := by
    intro t ht
    obtain ⟨H,lt,hi⟩ := exists_between ht.2
    have d := (arcs H ⟨ht.1.trans lt,hi⟩).equation t ⟨ht.1.le,lt⟩ 0
    have z : HasDerivWithinAt (fun r => (u r).val 0) 0 (Ici t) t := by
      simp only [fun r => (u r).property.1.1]
      exact (hasDerivAt_const t (0:CVec)).hasDerivWithinAt
    have e := (uniqueDiffWithinAt_Ici t).eq_deriv _ d z
    simpa [projection,(Lifetime.field_legal (u t)).1,
      show freq 0 = 0 by ext i; fin_cases i <;> simp [freq]] using e
  exact fun _ ht => zero.of_subset_closure (rows.cont 0) continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo st.ne]) ht

private theorem project_real (k : Lattice) (v : CVec) :
    projection (-k) (conjVec v) = conjVec (projection k v) := by
  have fk : freq (-k) = -freq k := by ext j; fin_cases j <;> simp [freq]
  have c : inner ℂ (freq k) (conjVec v) = star (inner ℂ (freq k) v) := by
    simp [PiLp.inner_apply,freq,conjVec,Fin.sum_univ_three,RCLike.inner_apply,mul_comm]
  have cf : conjVec (freq k) = freq k := by ext j; fin_cases j <;> simp [freq,conjVec]
  have sub (a b : CVec) : conjVec (a-b) = conjVec a - conjVec b := by ext j; simp [conjVec]
  have mul (a : ℂ) (b : CVec) : conjVec (a • b) = star a • conjVec b := by ext j; simp [conjVec]
  simp only [projection,fk,MildState.length_neg,inner_neg_left,c,sub,mul,cf]
  simp [neg_div]

/-- One state path works on every shorter interval. The force is the
Leray projection of the given field, including at the final date. -/
theorem run (h : PhysicalFlow V P F s T) :
    ∃ u g : ℝ → State, Run u g s T ∧
      (∀ t ∈ Ico s T, velocity (u t).val = V t) ∧
      (∀ t ∈ Icc s T, ∀ k, (g t).val k = projection k (spatialMode (F t) k)) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × Point => velocity (g z.1).val j z.2)
        (Icc s T ×ˢ univ)) ∧
      ∀ t ∈ Icc s T, spatialMode (F t) 0 = 0 := by
  have state (t) (ht : t ∈ Ico s T) : ∃ a : State, velocity a.val = V t :=
    periodic_state (fun j => slice (h.velocity_smooth j) ht) (h.velocity_period t ht)
      (h.velocity_real t ht) (fun j => congrArg (fun v : CVec => v j) (h.mean t ht))
      (h.divergence t ht)
  obtain ⟨initial,_⟩ := state s (left_mem_Ico.mpr h.lt)
  let : Nonempty State := ⟨initial⟩
  choose! u same using state
  obtain ⟨f,raw,real,rows,coeff⟩ := h.force_modes
  have arcs := fun H (hH : H ∈ Ioo s T) => h.prefix_arc same raw (rows 0) hH
  have z := mean_force h.lt (rows 0) arcs
  have projected (t) (ht : t ∈ Icc s T) :
      ∃ a : State, a.val = fun k => projection k (f t k) := by
    refine ⟨⟨_,⟨?_,?_,fun k => projected_transverse k _⟩,(rows 0).project.regular ht 5⟩,rfl⟩
    · simp [z t ht,projection]
    · intro k
      rw [real t ht]
      exact project_real k _
  choose! g ge using projected
  have smooth (j : Fin 3) : ContDiffOn ℝ ∞ (fun z : ℝ × Point => velocity (g z.1).val j z.2)
      (Icc s T ×ˢ univ) := by
    apply contDiffOn_infty.mpr
    intro n
    apply (((rows n).project.component j).joint h.lt).congr
    intro x hx
    rw [ge x.1 hx.1]
    rfl
  refine ⟨u,g,⟨h.lt,(physical_rows h.lt smooth 0).hilbert5_continuous,?_⟩,same,
    fun t ht k => ?_,smooth,fun t ht => ?_⟩
  · intro H hH
    obtain ⟨K,hk,kt⟩ := exists_between hH.2
    have arc := (arcs K ⟨hH.1.trans_lt hk,kt⟩).restrict le_rfl hk.le
    refine ⟨arc.regular,fun t ht k => ?_⟩
    rw [ge t ⟨ht.1,(ht.2.trans hH.2).le⟩]
    exact arc.equation t ht k
  · rw [ge t ht,coeff t ht]
  · rw [← coeff t ht,z t ht]

/-- Unbounded physical speeds test both the date of failure and the
Fourier loss rate. Only the force is read at T. -/
theorem breakdown (h : PhysicalFlow V P F s T)
    (high : ∀ B : ℝ, ∃ t ∈ Ico s T, ∃ x : Point, B < ‖WithLp.toLp 2 (fun j => V t j x)‖) :
    ∃ u g : ℝ → State, Run u g s T ∧
      (∀ t ∈ Ico s T, velocity (u t).val = V t) ∧
      (∀ t ∈ Icc s T, ∀ k, (g t).val k = projection k (spatialMode (F t) k)) ∧
      (∀ t ∈ Ico s T, (forcedEndpoint g s t (u s)).isSome) ∧
      (∀ t ≥ T, forcedEndpoint g s t (u s) = none) ∧
      ∀ r ∈ Ico s T, ∃ᶠ t in 𝓝[<] T,
        matchedThreshold ≤ Real.sqrt (T-t) * matchedRate u g r t := by
  obtain ⟨u,g,run,same,project,_,_⟩ := h.run
  exact ⟨u,g,run,same,project,run.speed_obstruction same high⟩

end PhysicalFlow
end
end APulso
