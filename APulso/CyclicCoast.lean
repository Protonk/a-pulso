import APulso.CoastDistance
import APulso.HeatMoments
import APulso.Negative
import APulso.TimeInterior
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A global reference coast controls each fixed Fourier row uniformly
in time. A single observed difference suffices to distinguish two
coasts away from isolated positive dates on their common interval. -/

namespace APulso.CyclicCoast
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set Filter Topology
noncomputable section

variable {a b : State} {t : ℝ}

theorem positive (small : 3 * minusOne (a.val - b.val) < observable b) :
    0 < observable a := by
  linarith only [small, (abs_le.mp (observable_lipschitz a b)).1]

/-- The final reference discount is a common lower bound at every date. -/
theorem distance (small : 3 * minusOne (a.val - b.val) < observable b) (ht : 0 ≤ t) :
    minusOne ((PeriodicIVP.flow.value a t).val - (PeriodicIVP.flow.value b t).val) ≤
      minusOne (a.val - b.val) / observable b := by
  have hb : 0 < observable b := (mul_nonneg (by norm_num) (minusOne_nonneg _)).trans_lt small
  have ta := (exactWeight a).global_of_pos (positive small) t ht
  have tb := (exactWeight b).global_of_pos hb t ht
  have floor : observable b ≤ Real.exp (-flowAction b t) := G_le_prefix _ tb
  exact (le_div_iff₀' hb).mpr ((mul_le_mul_of_nonneg_right floor (minusOne_nonneg _)).trans
    (coast_distance a b ta tb (small.trans_le floor)))

private theorem row (x y : State) (k : Lattice) :
    ‖x.val k - y.val k‖ ≤ length k * minusOne (x.val - y.val) := by
  by_cases hk : k = 0
  · rw [hk, x.property.1.1, y.property.1.1, sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) (minusOne_nonneg _)
  have h := NegativeBound.state (stateDifference x y) {k}
  rw [Finset.sum_singleton] at h
  change (length k)⁻¹ * ‖x.val k - y.val k‖ ≤ minusOne (x.val - y.val) at h
  exact (inv_mul_le_iff₀ (zero_lt_one.trans_le (frequency_gap hk))).mp h

theorem row_bound (small : 3 * minusOne (a.val - b.val) < observable b)
    (ht : 0 ≤ t) (k : Lattice) :
    ‖(PeriodicIVP.flow.value a t).val k - (PeriodicIVP.flow.value b t).val k‖ ≤
      length k * (minusOne (a.val - b.val) / observable b) :=
  (row _ _ k).trans (mul_le_mul_of_nonneg_left (distance small ht) (norm_nonneg _))

variable {ι : Type*} {l : Filter ι} {v : ι → State}

private theorem close (hb : 0 < observable b)
    (lim : Tendsto (fun i => minusOne ((v i).val - b.val)) l (𝓝 0)) :
    ∀ᶠ i in l, 3 * minusOne ((v i).val - b.val) < observable b :=
  (lim.const_mul 3).eventually (gt_mem_nhds (by simpa using hb))

theorem eventually_positive (hb : 0 < observable b)
    (lim : Tendsto (fun i => minusOne ((v i).val - b.val)) l (𝓝 0)) :
    ∀ᶠ i in l, 0 < observable (v i) :=
  (close hb lim).mono fun _ h => positive h

theorem eventually_global (hb : 0 < observable b)
    (lim : Tendsto (fun i => minusOne ((v i).val - b.val)) l (𝓝 0)) :
    ∀ᶠ i in l, PeriodicIVP.flow.limit (v i) = none :=
  (eventually_positive hb lim).mono fun _ h => global_of_pos _ h

theorem uniform (hb : 0 < observable b)
    (lim : Tendsto (fun i => minusOne ((v i).val - b.val)) l (𝓝 0)) (k : Lattice) :
    TendstoUniformlyOn (fun i t => (PeriodicIVP.flow.value (v i) t).val k)
      (fun t => (PeriodicIVP.flow.value b t).val k) l (Ici 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have bound := (lim.div_const (observable b)).const_mul (length k)
  rw [zero_div, mul_zero] at bound
  filter_upwards [close hb lim, bound.eventually (gt_mem_nhds hε)] with i small short
  intro t ht
  rw [dist_comm, dist_eq_norm]
  exact (row_bound small ht k).trans_lt short

private theorem horizon {u : State} {r : ℝ} (hr : r ∈ (flowPrefix u).attained) :
    ∃ H, r < H ∧ Ico 0 H ⊆ (flowPrefix u).attained := by
  cases endTime : PeriodicIVP.flow.limit u with
  | none =>
    exact ⟨r+1, lt_add_one _, fun _ h => ⟨h.1, by simp [before, endTime]⟩⟩
  | some H =>
    exact ⟨H, hr.2 _ endTime, fun _ h => ⟨h.1, by simp [before, endTime, h.2]⟩⟩

private theorem analytic (u : State) (k : Lattice) :
    AnalyticOnNhd ℝ (fun r => (PeriodicIVP.flow.value u r).val k)
      (Ioi 0 ∩ (flowPrefix u).attained) := by
  intro r hr
  obtain ⟨H,late,live⟩ := horizon hr.2
  exact Brocot.coefficient_analytic live k r ⟨hr.1,late⟩

/-- The exceptional dates may depend on the approximation. The original
coast only needs to attain the one date witnessing a difference. -/
theorem isolated (hb : 0 < observable b)
    (lim : Tendsto (fun i => minusOne ((v i).val - b.val)) l (𝓝 0))
    {u : State} {k : Lattice} (ht : 0 < t) (live : t ∈ (flowPrefix u).attained)
    (apart : (PeriodicIVP.flow.value u t).val k ≠ (PeriodicIVP.flow.value b t).val k) :
    ∀ᶠ i in l, 0 < observable (v i) ∧
      ∀ᶠ r in codiscreteWithin (Ioi 0 ∩ (flowPrefix u).attained),
        (PeriodicIVP.flow.value u r).val k ≠ (PeriodicIVP.flow.value (v i) r).val k := by
  have atDate := (uniform hb lim k).tendsto_at (show t ∈ Ici 0 from ht.le)
  filter_upwards [eventually_positive hb lim, atDate.eventually_ne apart.symm] with i hi diff
  have conn : (Ioi 0 ∩ (flowPrefix u).attained).OrdConnected := by
    refine ⟨fun _ hx _ hy _ hr => ⟨lt_of_lt_of_le hx.1 hr.1, ?_⟩⟩
    exact (exactWeight u).live_prefix (hx.2.1.trans hr.1) hr.2 hy.2
  have other : AnalyticOnNhd ℝ (fun r => (PeriodicIVP.flow.value (v i) r).val k)
      (Ioi 0 ∩ (flowPrefix u).attained) :=
    fun r hr => analytic (v i) k r ⟨hr.1, (exactWeight _).global_of_pos hi r hr.2.1⟩
  exact ⟨hi, ((analytic u k).eqOn_or_eventually_ne_of_preconnected other conn.isPreconnected)
    |>.resolve_left fun eq => diff (eq ⟨ht,live⟩).symm⟩

open FourierProducts Diameters

/-- If every row were given by heat decay, the nonlinear term would
be exactly the heat series of the groups at release. -/
theorem heat_sum {u w : State} (k : Lattice)
    (heat : ∀ j, w.val j = Real.exp (-length j ^ 2 * t) • u.val j) :
    (∑' n : ℕ, Real.exp (-(n : ℝ) * t) • grouped u k n) = bilinear w.val w.val k := by
  have support (ρ : ℝ) (off : ρ ∉ Set.range (Nat.cast : ℕ → ℝ)) : grouped w k ρ = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    exfalso
    apply off
    refine ⟨gap (k-q) 0 + gap q 0, ?_⟩
    rw [Nat.cast_add, gap_eq, gap_eq, sub_zero, sub_zero]
    exact mem_ends.mp hq
  have sum := ((Nat.cast_injective (R := ℝ)).hasSum_iff support).mpr (grouped_sum w k)
  refine Eq.trans ?_ sum.tsum_eq
  apply tsum_congr
  intro n
  simp only [Function.comp_apply, grouped, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [incoming_eq, incoming_eq, heat (k-q), heat q, map_smul, map_smul, smul_apply,
    smul_smul, ← Real.exp_add, ← mem_ends.mp hq, incomingDecay]
  ring_nf

/-- A nonzero group rules out a heat history on any initial interval.
The row departing from heat may differ from the output of that group. -/
theorem departs {u : State} {k : Lattice} {ρ δ : ℝ} (active : grouped u k ρ ≠ 0)
    (hd : 0 < δ) :
    ∃ s ∈ Ioo 0 δ, s ∈ (flowPrefix u).attained ∧ ∃ j : Lattice, j ≠ 0 ∧
      (PeriodicIVP.flow.value u s).val j ≠ Real.exp (-length j ^ 2 * s) • u.val j := by
  obtain ⟨H,hH,live⟩ := horizon (flowPrefix u).zero_mem
  obtain ⟨s,hs,nonzero⟩ := HeatMoments.grouped_nonzero active (lt_min hd hH)
  by_contra! all
  have heat (r) (hr : r ∈ Ioo 0 (min δ H)) (j : Lattice) :
      (PeriodicIVP.flow.value u r).val j = Real.exp (-length j ^ 2 * r) • u.val j := by
    by_cases hj : j = 0
    · rw [hj, (PeriodicIVP.flow.value u r).property.1.1, u.property.1.1, smul_zero]
    exact all r ⟨hr.1, (lt_min_iff.mp hr.2).1⟩ (live ⟨hr.1.le, (lt_min_iff.mp hr.2).2⟩) j hj
  rw [heat_sum k (heat s hs)] at nonzero
  have d : HasDerivAt (fun r => (PeriodicIVP.flow.value u r).val k)
      (PeriodicStability.laplacian (PeriodicIVP.flow.value u s).val k) s := by
    rw [PeriodicStability.laplacian, heat s hs k, smul_smul, mul_comm]
    have h := ((hasDerivAt_id' s).const_mul (-length k ^ 2)).exp.smul_const (u.val k)
    rw [mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact heat r hr k
  have law := OpeningWeight.coefficient_right PeriodicIVP.flow u k hs.1.le
    (live (show s ∈ Ico 0 H from ⟨hs.1.le,(lt_min_iff.mp hs.2).2⟩)).2
  have eq := (uniqueDiffWithinAt_Ici s).eq_deriv (Ici s) d.hasDerivWithinAt law
  rw [vectorField, one_smul] at eq
  exact nonzero (add_left_cancel (eq.symm.trans (add_zero _).symm))

/-- For each candidate row j, take a global reference whose j-th row
follows the launch heat law. Approximate the reference in W₋₁. One j
then distinguishes the original coast from all sufficiently close
approximations, with isolated exceptional dates for each approximation. -/
theorem separates {u : State} {k : Lattice} {ρ : ℝ} (active : grouped u k ρ ≠ 0)
    (b : Lattice → State) (v : Lattice → ι → State)
    (hb : ∀ j, j ≠ 0 → 0 < observable (b j))
    (heat : ∀ j, j ≠ 0 → ∀ r : ℝ, 0 < r →
      (PeriodicIVP.flow.value (b j) r).val j = Real.exp (-length j ^ 2 * r) • u.val j)
    (lim : ∀ j, j ≠ 0 →
      Tendsto (fun i => minusOne ((v j i).val - (b j).val)) l (𝓝 0)) :
    ∃ j : Lattice, j ≠ 0 ∧ ∀ᶠ i in l, 0 < observable (v j i) ∧
      ∀ᶠ r in codiscreteWithin (Ioi 0 ∩ (flowPrefix u).attained),
        (PeriodicIVP.flow.value u r).val j ≠ (PeriodicIVP.flow.value (v j i) r).val j := by
  obtain ⟨r,hr,live,j,hj,apart⟩ := departs active zero_lt_one
  refine ⟨j, hj, isolated (hb j hj) (lim j hj) hr.1 live ?_⟩
  rwa [heat j hj r hr.1]

end
end APulso.CyclicCoast
