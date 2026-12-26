import APulso.CoastFlat
import APulso.CoastRecord
import APulso.FlatKick

/-! One predetermined kick amplitude per delay. Along this experiment
the feedback left after dividing by any candidate leading power of
the amplitude is negligible compared with every power of the delay. -/

namespace APulso.Nine
open Toromi.SuccessorProcedure Set Filter
open scoped Topology
noncomputable section

variable {s H J : ℝ} {κ : ℝ → ℝ}

private theorem tends_zero (small : ∀ m : ℕ,
    Tendsto (fun t => κ t / (t-H)^m) (𝓝[>] H) (𝓝 0))
    (ne : ∀ᶠ t in 𝓝[>] H, κ t ≠ 0) :
    Tendsto κ (𝓝[>] H) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using small 0, ne⟩

private theorem flat_cost (h : ℝ → ℝ) (s J : ℝ) (n m : ℕ) (small : ∀ r : ℕ,
    Tendsto (fun t => κ t / (t-H)^r) (𝓝[>] H) (𝓝 0)) :
    Tendsto (fun t => (J-s)^n * feedbackCost h (κ t) s J / (t-H)^m) (𝓝[>] H) (𝓝 0) := by
  have lim : Tendsto κ (𝓝[>] H) (𝓝 0) := by simpa using small 0
  let B := ∫ x in s..J, |input h s x|
  have den : Tendsto (fun t => 1 - |κ t| * (J-s)) (𝓝[>] H) (𝓝 1) := by
    simpa using (lim.abs.mul_const (J-s)).const_sub 1
  have r := (((small m).abs.mul_const (J-s)).mul
    ((tendsto_const_nhds (x := B)).div den one_ne_zero)).const_mul ((J-s)^n)
  simp only [abs_zero,zero_mul,mul_zero] at r
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [abs_div, abs_of_pos (pow_pos (sub_pos.mpr (show H < t from ht)) m)]
  simp only [Pi.div_apply,feedbackCost,B]
  ring

/-- Zeros at accumulating clocks, one amplitude per clock, force the
entire coefficient traces to vanish from H onwards. -/
theorem orders_of_scheduled_zeros {h : ℝ → ℝ} {l : List ℝ} {z : ℝ → ℤ → ℝ → ℂ}
    (ch : Continuous h) (rates : RealRates H l h) (st : s ≤ H) (hj : H < J)
    (small : ∀ m : ℕ, Tendsto (fun t => κ t / (t-H)^m) (𝓝[>] H) (𝓝 0))
    (ne : ∀ᶠ t in 𝓝[>] H, κ t ≠ 0)
    (zeros : ∃ᶠ t in 𝓝[>] H, RowSystem (z t) h (κ t) s J ∧ z t 1 t = 0)
    (n : ℕ) : EqOn (order h s n 1) 0 (Ici H) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra nz
    obtain ⟨_,rr⟩ := order_rates ch rates s n 1
    obtain ⟨m,c,hc,lower⟩ := rr.lower_power nz
    have tiny := (flat_cost h s J n m small).eventually_lt_const hc
    have valid := (tends_zero small ne).eventually (small_feedback s J)
    have window : ∀ᶠ t in 𝓝[>] H, H < t ∧ t < J := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hj)]
        with t a b using ⟨a,b⟩
    obtain ⟨t,⟨row,zero⟩,⟨ht,tj⟩,⟨nt,cap⟩,lo,hi⟩ :=
      (zeros.and_eventually (window.and (valid.and (lower.and tiny)))).exists
    have bound := row.order_le_of_zero ch nt cap n 1 ⟨st.trans ht.le,tj.le⟩ zero
      (fun k hk => ih k hk ht.le)
    exact (not_lt_of_ge (lo.trans bound)) ((div_lt_iff₀ (pow_pos (sub_pos.mpr ht) m)).mp hi)

variable {a a' b b' : ℝ → ℝ} {u v : ℝ → ℝ → State}

/-- Choose the relation between kick and delay before seeing either
profile. Every sufficiently short trial separates a fixed distinct pair. -/
theorem scheduled_separation
    (da : ∀ t, HasDerivAt a (a' t) t) (db : ∀ t, HasDerivAt b (b' t) t)
    (st : s < H) (hj : H < J) (hu : OffFamily a a' s H J u) (hv : OffFamily b b' s H J v)
    (different : ¬ EqOn a b (Icc s H))
    (small : ∀ m : ℕ, Tendsto (fun t => κ t / (t-H)^m) (𝓝[>] H) (𝓝 0))
    (ne : ∀ᶠ t in 𝓝[>] H, κ t ≠ 0) :
    ∀ᶠ t in 𝓝[>] H, test (u (κ t) t) ≠ test (v (κ t) t) := by
  have ca := continuous_iff_continuousAt.mpr fun t => (da t).continuousAt
  have cb := continuous_iff_continuousAt.mpr fun t => (db t).continuousAt
  let h := afterOff a H - afterOff b H
  have rates := afterOff_sub_rates ca cb H
  let z := fun t => change (u (κ t)) (afterOff a H) (κ t) -
    change (v (κ t)) (afterOff b H) (κ t)
  apply not_frequently.mp
  intro eq
  have hits : ∃ᶠ t in 𝓝[>] H, RowSystem (z t) h (κ t) s J ∧ z t 1 t = 0 := by
    have data := (tends_zero small ne).eventually ((hu.rows da st.le hj.le).and
      ((hv.rows db st.le hj.le).and (small_feedback s J)))
    refine (eq.and_eventually (data.and (Eventually.and self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hj))))).mono ?_
    rintro t ⟨hit,⟨x,y,nz,cap⟩,ht,tj⟩
    have sh := st.le.trans (le_of_lt (show H < t from ht))
    have tj' := (show t < J from tj).le
    have d := row_difference (u := u) (v := v) x y nz (sh.trans tj') cap
    have dt := row_difference (u := u) (v := v) (x.restrict tj') (y.restrict tj') nz sh
      ((mul_le_mul_of_nonneg_left (sub_le_sub_right tj' s) (abs_nonneg _)).trans_lt cap)
    exact ⟨d.1,dt.2.mp hit⟩
  have ch := (continuous_afterOff ca H).sub (continuous_afterOff cb H)
  have all := orders_of_scheduled_zeros ch rates st.le hj small ne hits
  have zero := profile_of_later_orders ch st hj (fun n t ht => all (2*n) ht.1)
  apply different
  intro x hx
  simpa [afterOff_left _ hx.2,sub_eq_zero] using zero hx

/-- At delay d > 0 use the single kick exp(-1/d). Every sequence of
positive delays tending to zero eventually separates distinct profiles. -/
theorem one_kick_per_delay
    (da : ∀ t, HasDerivAt a (a' t) t) (db : ∀ t, HasDerivAt b (b' t) t)
    (st : s < H) (hj : H < J) (hu : OffFamily a a' s H J u) (hv : OffFamily b b' s H J v)
    (different : ¬ EqOn a b (Icc s H)) :
    ∀ᶠ t in 𝓝[>] H, test (u (flatKick H t) t) ≠ test (v (flatKick H t) t) :=
  scheduled_separation da db st hj hu hv different (flatKick_small H)
    (.of_forall fun _ => (Real.exp_pos _).ne')

/-- An exact record at arbitrarily short prescribed delays is equivalent
to the whole profile on the interval from intervention to switch-off. -/
theorem delayed_record_iff
    (da : ∀ t, HasDerivAt a (a' t) t) (db : ∀ t, HasDerivAt b (b' t) t)
    (st : s < H) (hj : H < J) (hu : OffFamily a a' s H J u) (hv : OffFamily b b' s H J v) :
    (∃ᶠ t in 𝓝[>] H, test (u (flatKick H t) t) = test (v (flatKick H t) t)) ↔
      EqOn a b (Icc s H) := by
  constructor
  · intro hit
    by_contra different
    exact hit (one_kick_per_delay da db st hj hu hv different)
  intro same
  have lim := tends_zero (flatKick_small H) (.of_forall fun _ => (Real.exp_pos _).ne')
  apply Eventually.frequently
  filter_upwards [lim.eventually (hu.and hv), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hj)] with t h ht hJ
  have start := (h.1.beforeOff st.le hj.le).same_terminal (h.2.beforeOff st.le hj.le)
    da db st.le same
  exact congrArg test ((h.1.unforced st.le).unique (h.2.unforced st.le) start
    (show t ∈ Icc H J from ⟨le_of_lt ht,le_of_lt hJ⟩))

end
end APulso.Nine
