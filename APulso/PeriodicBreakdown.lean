import APulso.CutThreshold
import APulso.PointSpeed
import APulso.SmoothArrival

/-! Independent state representations of a single physical velocity on
closed prefixes determine one run on the half-open interval. Unbounded
point speeds locate the first missing date of that run. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open Toromi.TorusSeries TerminalRows TerminalJoin CutFlow Set Filter
open scoped ContDiff Topology

variable {u v g : ℝ → State} {s T : ℝ} {V : ℝ → Fin 3 → Point → ℂ}

/-- On a single time slice the physical velocity determines the whole state. -/
theorem state_eq_of_velocity_eq {a b : State} (same : velocity a.val = velocity b.val) :
    a = b := by
  apply Subtype.ext
  funext k
  ext j
  have read (w : State) :
      Interpretation.fourierCoeff (fun x y z => velocity w.val j (TorusExtraction.point x y z))
        (EndpointConversion.wave k) = w.val k j :=
    TorusExtraction.extract_velocity _ (OpeningWeight.sobolev_fourier 0 _ w.property.1.1
      (lower_order w.property.1.1 (by decide) w.property.2)).1 k j
  rw [← read a, ← read b, same]

/-- An arc only uses the values on its closed interval, including when
testing right derivatives strictly before the final date. -/
theorem Arc.congr {f : ℝ → Coeffs} (arc : Arc v f s T) (same : EqOn u v (Icc s T)) :
    Arc u f s T := by
  refine ⟨arc.regular.congr (fun _ ht => congrArg hilbert3 (same ht)), ?_⟩
  intro t ht k
  rw [same (Ico_subset_Icc_self ht)]
  apply (arc.equation t ht k).congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [Icc_mem_nhdsGE_of_mem ht] with y hy
  rw [same hy]

/-- Choose the state at each attained date from a prefix extending beyond it.
Agreement of the physical fields gives agreement on each closed prefix. -/
theorem run_of_arc_prefixes (st : s < T)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc s T))
    (prefixes : ∀ H ∈ Ioo s T, ∃ v, Arc v (fun t => (g t).val) s H ∧
      ∀ t ∈ Icc s H, velocity (v t).val = V t) :
    ∃ u, Run u g s T ∧ ∀ t ∈ Ico s T, velocity (u t).val = V t := by
  have closed (H : ℝ) (hH : H ∈ Ico s T) :
      ∃ v, Arc v (fun t => (g t).val) s H ∧ ∀ t ∈ Icc s H, velocity (v t).val = V t := by
    obtain ⟨K,hk,kt⟩ := exists_between hH.2
    obtain ⟨v,arc,eq⟩ := prefixes K ⟨hH.1.trans_lt hk,kt⟩
    exact ⟨v,arc.restrict le_rfl hk.le,fun t ht => eq t (Icc_subset_Icc_right hk.le ht)⟩
  let : Nonempty State := ⟨g s⟩
  choose! v arc eq using closed
  let u (t : ℝ) := v t t
  have same (t : ℝ) (ht : t ∈ Ico s T) : velocity (u t).val = V t :=
    eq t ht t (right_mem_Icc.mpr ht.1)
  refine ⟨u,⟨st,cg,?_⟩,same⟩
  intro H hH
  apply (arc H hH).congr
  intro t ht
  exact state_eq_of_velocity_eq ((same t ⟨ht.1,ht.2.trans_lt hH.2⟩).trans (eq H hH t ht).symm)

/-- Only the projected force must be smooth through T. Every velocity and
pressure hypothesis stops at a strictly earlier date. -/
theorem run_of_periodic_prefixes (st : s < T)
    (force : ∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × Point => velocity (g z.1).val j z.2)
      (Icc s T ×ˢ univ))
    (prefixes : ∀ H ∈ Ioo s T, ∃ v, PeriodicPair v (fun t => (g t).val) s H ∧
      ∀ t ∈ Icc s H, velocity (v t).val = V t) :
    ∃ u, Run u g s T ∧ ∀ t ∈ Ico s T, velocity (u t).val = V t := by
  apply run_of_arc_prefixes st (physical_rows st force 0).hilbert5_continuous
  intro H hH
  obtain ⟨v,pair,eq⟩ := prefixes H hH
  refine ⟨v,pair.arc hH.1 (physical_rows hH.1 (g := g) ?_ 0),eq⟩
  exact fun j => (force j).mono (prod_mono (Icc_subset_Icc_right hH.2.le) (Subset.refl _))

/-- A run which cannot join has its exact cutoff at T. Restriction rules
out every later request even when the force is prescribed farther. -/
theorem TerminalRows.Run.endpoint_cutoff (h : Run u g s T) (miss : ¬ Joins u g s T) :
    (∀ t ∈ Ico s T, (forcedEndpoint g s t (u s)).isSome) ∧
    ∀ t ≥ T, forcedEndpoint g s t (u s) = none := by
  constructor
  · intro t ht
    rw [(h.arc t ht).endpoint ht.1 rfl]
    rfl
  intro t ht
  apply (forcedEndpoint_eq_none_iff (h.lt.le.trans ht)).mpr
  rintro ⟨v,start,arc⟩
  apply miss
  refine ⟨v,?_,arc.restrict le_rfl ht⟩
  intro y hy
  exact ((arc.restrict le_rfl (hy.2.le.trans ht)).unique (h.arc y hy) start) ⟨hy.1,le_rfl⟩

/-- A joining arc would bound the speed at every point of every prefix.
The points witnessing unbounded speed may vary with the date. -/
theorem no_join_of_speed
    (same : ∀ t ∈ Ico s T, velocity (u t).val = V t)
    (high : ∀ B : ℝ, ∃ t ∈ Ico s T, ∃ x : Point, B < ‖WithLp.toLp 2 (fun j => V t j x)‖) :
    ¬ Joins u g s T := by
  rintro ⟨v,eq,arc⟩
  obtain ⟨B,_,bound⟩ := arc.mass_bound
  obtain ⟨t,ht,x,big⟩ := high B
  rw [← same t ht, ← eq ht] at big
  exact big.not_ge ((velocity_le_wiener (v t) x).trans (bound t (Ico_subset_Icc_self ht)))

theorem TerminalRows.Run.speed_obstruction (h : Run u g s T)
    (same : ∀ t ∈ Ico s T, velocity (u t).val = V t)
    (high : ∀ B : ℝ, ∃ t ∈ Ico s T, ∃ x : Point, B < ‖WithLp.toLp 2 (fun j => V t j x)‖) :
    (∀ t ∈ Ico s T, (forcedEndpoint g s t (u s)).isSome) ∧
    (∀ t ≥ T, forcedEndpoint g s t (u s) = none) ∧
    ∀ r ∈ Ico s T, ∃ᶠ t in 𝓝[<] T,
      matchedThreshold ≤ Real.sqrt (T-t) * matchedRate u g r t := by
  have miss : ¬ Joins u g s T := no_join_of_speed same high
  obtain ⟨before,after⟩ := h.endpoint_cutoff miss
  exact ⟨before,after,fun _ hr => missed_matched_bound h hr miss⟩

/-- For the same physical field on every shorter interval, unbounded speed
forces a miss at T and arbitrarily late threshold crossings for each fixed r.
No value assigned to the physical field or the state path at T enters. -/
theorem periodic_breakdown (st : s < T)
    (force : ∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × Point => velocity (g z.1).val j z.2)
      (Icc s T ×ˢ univ))
    (prefixes : ∀ H ∈ Ioo s T, ∃ v, PeriodicPair v (fun t => (g t).val) s H ∧
      ∀ t ∈ Icc s H, velocity (v t).val = V t)
    (high : ∀ B : ℝ, ∃ t ∈ Ico s T, ∃ x : Point, B < ‖WithLp.toLp 2 (fun j => V t j x)‖) :
    ∃ u, Run u g s T ∧ (∀ t ∈ Ico s T, velocity (u t).val = V t) ∧
      (∀ t ∈ Ico s T, (forcedEndpoint g s t (u s)).isSome) ∧
      (∀ t ≥ T, forcedEndpoint g s t (u s) = none) ∧
      ∀ r ∈ Ico s T, ∃ᶠ t in 𝓝[<] T,
        matchedThreshold ≤ Real.sqrt (T-t) * matchedRate u g r t := by
  obtain ⟨u,h,same⟩ := run_of_periodic_prefixes st force prefixes
  exact ⟨u,h,same,h.speed_obstruction same high⟩

end APulso
