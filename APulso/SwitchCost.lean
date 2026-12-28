import APulso.EarlyRelease

/-! Compare two switch dates at the same clock time. The earlier
coast has already spent part of its action. -/

namespace APulso.Release
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
variable {g u : ℝ → State} {s r H : ℝ} {C : ℝ → ℝ}

/-- The discount still to come at r on the coast launched at s.
We use it only for attained coasts and s ≤ r ≤ H. -/
def remaining (u : ℝ → State) (H s r : ℝ) : ℝ :=
  coastValue (H-r) (fun _ => 1) (PeriodicIVP.flow.value (u s) (r-s))

/-- Positive extra cost of keeping the force on from s to r,
comparing the two coasts over the common interval [r,H]. -/
def rise (C : ℝ → ℝ) (u : ℝ → State) (H s r : ℝ) : ℝ :=
  max 0 (C (reading u H r) - C (remaining u H s r))

theorem reading_pos (live : H-s ∈ (flowPrefix (u s)).attained) :
    0 < reading u H s := by
  rw [reading,coastValue_of_live _ live,mul_one]
  exact exp_pos _

theorem reading_le_remaining (sr : s ≤ r) (rh : r ≤ H)
    (live : H-s ∈ (flowPrefix (u s)).attained) :
    reading u H s ≤ remaining u H s r ∧ remaining u H s r ≤ 1 := by
  have part := (exactWeight (u s)).live_prefix (sub_nonneg.mpr sr) (sub_le_sub_right rh s) live
  have cut := coastValue_split (fun _ => 1) (u s) (sub_nonneg.mpr sr) (sub_nonneg.mpr rh)
  rw [show r-s+(H-r) = H-s by ring,coastValue_of_live _ part] at cut
  have range := stable_one.coast_range (H-r) (PeriodicIVP.flow.value (u s) (r-s))
  rw [reading,cut]
  exact ⟨mul_le_of_le_one_left range.1 (discount_le_one part),range.2⟩

/-- The costs telescope from below. Each comparison uses only
the two named releases. -/
theorem sum_rise (anti : AntitoneOn C (Ioc 0 1))
    (live : ∀ s ∈ Ico 0 H, H-s ∈ (flowPrefix (u s)).attained)
    {n : ℕ} {t : ℕ → ℝ} (mono : Monotone t) (start : 0 ≤ t 0) (last : t n < H) :
    C (reading u H (t n)) - C (reading u H (t 0)) ≤
      ∑ i ∈ Finset.range n, rise C u H (t i) (t (i+1)) := by
  rw [← Finset.sum_range_sub (fun i => C (reading u H (t i))) n]
  refine Finset.sum_le_sum fun i hi => ?_
  have sr := mono (Nat.le_succ i)
  have rh := (mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans_lt last
  have ls := live (t i) ⟨start.trans (mono (Nat.zero_le i)),sr.trans_lt rh⟩
  obtain ⟨le,top⟩ := reading_le_remaining sr rh.le ls
  have pos := reading_pos ls
  have lower := anti ⟨pos,le.trans top⟩ ⟨pos.trans_le le,top⟩ le
  exact le_trans (sub_le_sub_left lower _) (le_max_right _ _)

/-- If all earlier releases reach H but the forced motion misses,
every list from a fixed start to a sufficiently late date incurs
arbitrarily large total rise. This holds on any decreasing cost
scale diverging at zero. -/
theorem unbounded_rise (hH : 0 < H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (earlier : ∀ s ∈ Ico 0 H, Arc u (fun t => (g t).val) 0 s)
    (miss : forcedEndpoint g 0 H (u 0) = none)
    (live : ∀ s ∈ Ico 0 H, H-s ∈ (flowPrefix (u s)).attained)
    (anti : AntitoneOn C (Ioc 0 1)) (large : Tendsto C (𝓝[>] 0) atTop)
    (hs : s ∈ Ico 0 H) (M : ℝ) :
    ∀ᶠ b in 𝓝[<] H, ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → t 0 = s → t n = b →
      M < ∑ i ∈ Finset.range n, rise C u H (t i) (t (i+1)) := by
  have lim : Tendsto (reading u H) (𝓝[<] H) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨missed_zero hH cg earlier miss,?_⟩
    filter_upwards [Ico_mem_nhdsLT hH] with b hb
    exact reading_pos (live b hb)
  have high := (large.comp lim).eventually (eventually_gt_atTop (M + C (reading u H s)))
  filter_upwards [Ioo_mem_nhdsLT hs.2,high] with b hb big
  intro n t mono first last
  have bound := sum_rise anti live mono (first.symm ▸ hs.1) (last.symm ▸ hb.2)
  rw [first,last] at bound
  exact lt_of_lt_of_le (lt_sub_iff_add_lt.mpr big) bound

end
end APulso.Release
