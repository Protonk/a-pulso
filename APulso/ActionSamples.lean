import APulso.Intervals

/-! A finite set of action samples controls all short windows. The
limiting action need only satisfy a strict bound on longer windows. -/

namespace APulso.History
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Set Filter
open scoped Topology

theorem accrued_mono {a b : State} (w : History a b) : Monotone w.accrued := by
  induction w with
  | start => exact monotone_const
  | kick _ _ ih => exact ih
  | @coast u w h live ih =>
    have reached {t : ℝ} (ht : w.elapsed ≤ t) :
        min (t - w.elapsed) h ∈ (flowPrefix u).attained :=
      (exactWeight u).live_prefix (le_min (sub_nonneg.mpr ht) live.1) (min_le_right _ _) live
    intro x y xy
    rw [accrued, accrued]
    by_cases early : y ≤ w.elapsed
    · rw [if_pos (xy.trans early), if_pos early]
      exact ih xy
    rw [if_neg early]
    have hy := reached (le_of_not_ge early)
    split
    next past =>
      have prev := ih past
      rw [accrued_end _ le_rfl] at prev
      have nn := (flowPrefix u).mono (flowPrefix u).zero_mem hy hy.1
      rw [(flowPrefix u).action_zero] at nn
      exact prev.trans (le_add_of_nonneg_right nn)
    next later =>
      exact add_le_add le_rfl ((flowPrefix u).mono (reached (le_of_not_ge later)) hy
        (min_le_min_right h (sub_le_sub_right xy _)))

/-- Pointwise convergence transfers the window bound by checking finitely
many enlarged intervals. Each short window fits into one of them. -/
theorem eventually_window {ι : Type*} {l : Filter ι} {a : State} {endState : ι → State}
    (w : ∀ i, History a (endState i)) {T Δ η : ℝ} {A : ℝ → ℝ} (hΔ : 0 < Δ)
    (time : ∀ᶠ i in l, (w i).elapsed = T)
    (conv : ∀ t ∈ Set.Icc 0 T, Filter.Tendsto (fun i => (w i).accrued t) l (𝓝 (A t)))
    (win : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ T → v-u ≤ 3*Δ → A v - A u < η) :
    ∀ᶠ i in l, (w i).Window Δ η := by
  obtain ⟨s, sub, fin, cover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a := 0) (b := T)).totallyBounded Δ hΔ
  let L (c : ℝ) := max 0 (c - Δ)
  let R (c : ℝ) := min T (c + 2*Δ)
  have samples : ∀ᶠ i in l, ∀ c ∈ s, (w i).accrued (R c) - (w i).accrued (L c) < η := by
    apply fin.eventually_all.mpr
    intro c hc
    have lo : 0 ≤ L c := le_max_left _ _
    have hi : R c ≤ T := min_le_left _ _
    have order : L c ≤ R c :=
      (max_le (sub hc).1 (by linarith)).trans (le_min (sub hc).2 (by linarith))
    have width : R c - L c ≤ 3 * Δ := by
      unfold L R
      linarith [min_le_right T (c + 2*Δ), le_max_right 0 (c - Δ)]
    exact ((conv _ ⟨lo.trans order, hi⟩).sub (conv _ ⟨lo, order.trans hi⟩)).eventually_lt_const
      (win _ _ lo order hi width)
  filter_upwards [time, samples] with i clock bound
  intro u v hu uv hv short
  rw [clock] at hv
  obtain ⟨c, hc, near⟩ := mem_iUnion₂.mp (cover ⟨hu, uv.trans hv⟩)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at near
  have left : L c ≤ u := max_le hu (by linarith)
  have right : v ≤ R c := le_min hv (by linarith)
  exact (sub_le_sub (accrued_mono _ right) (accrued_mono _ left)).trans (bound c hc).le

end APulso.History
