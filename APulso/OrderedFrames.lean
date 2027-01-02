import APulso.CutSlope

/-! Read just two numbers at each retained frame. On any sequence
approaching the end in order, charge each decrease in energy at the
squared slope of the earlier frame. No duration enters the sum. -/

namespace APulso.OrderedFrames
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Brocot TerminalRows TerminalJoin Filter MeasureTheory Set
open scoped Topology
noncomputable section

def charge (v w : State) : ℝ := slopeSize v * max (energy v - energy w) 0

theorem charge_nonneg (v w : State) : 0 ≤ charge v w :=
  mul_nonneg (sq_nonneg _) (le_max_right _ _)

variable {u g : ℝ → State} {s T t q : ℝ}

private theorem force_cap (run : Run u g s T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico s T, ∀ q ∈ Ico t T,
      energy (u q) + (∫ z in t..q, slopeSize (u z)) ≤ energy (u t) + (q-t)*B := by
  let f (z : ℝ) := ‖lowerOperator 4 (hilbert3 (g z))‖ ^ 2
  have cf : ContinuousOn f (Icc s T) :=
    ((lowerOperator 4).continuous.comp_continuousOn run.force3).norm.pow 2
  obtain ⟨B,cap⟩ := isCompact_Icc.bddAbove_image cf
  have bound (z) (hz : z ∈ Icc s T) : f z ≤ B := cap (mem_image_of_mem _ hz)
  refine ⟨B, (sq_nonneg _).trans (bound s (left_mem_Icc.mpr run.lt.le)), ?_⟩
  intro t ht q hq
  have sub := Icc_subset_Icc ht.1 hq.2.le
  have arc := (run.arc q ⟨ht.1.trans hq.1,hq.2⟩).restrict ht.1 le_rfl
  apply (arc.slope_bound hq.1 (run.force3.mono sub)).trans
  apply add_le_add_right
  have cmp := intervalIntegral.integral_mono_on (μ := volume) hq.1
    ((cf.mono sub).intervalIntegrable_of_Icc hq.1) (intervalIntegrable_const (c := B))
    (fun z hz => bound z (sub hz))
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using cmp

/-- On a miss each sufficiently late pair costs at least a fixed
multiple of the fraction of remaining time spent between the frames. -/
theorem missed_pair (run : Run u g s T) (miss : ¬ Joins u g s T) :
    ∃ r ∈ Ico s T, ∀ t ∈ Ico r T, ∀ q ∈ Ico t T,
      (q-t) * (1/8192)^2 / 2 ≤ (T-t) * charge (u t) (u q) := by
  obtain ⟨B,_,cap⟩ := force_cap run
  have small : Tendsto (fun z => Real.sqrt (T-z) * B) (𝓝[<] T) (𝓝 0) := by
    have l : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    simpa using (l.const_sub T).sqrt.mul_const B
  obtain ⟨r,hr,good⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Ico_mem_nhdsLT run.lt) ((CutFlow.missed_slope_bound run miss).and
      (small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < (1/8192)/2)))))
  refine ⟨r,(good (left_mem_Ico.mpr hr)).1,?_⟩
  intro t ht q hq
  obtain ⟨st,high,low⟩ := good ht
  let ρ := Real.sqrt (T-t)
  have rp : 0 < ρ := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have arc := (run.arc q ⟨st.1.trans hq.1,hq.2⟩).restrict st.1 le_rfl
  have lower (z) (hz : z ∈ Icc t q) : 1/8192 ≤ ρ * slopeSize (u z) :=
    ((good (show z ∈ Ico r T from ⟨ht.1.trans hz.1,hz.2.trans_lt hq.2⟩)).2.1).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_sub_left hz.1 T)) (sq_nonneg _))
  have le := intervalIntegral.integral_mono_on (μ := volume) hq.1
    (intervalIntegrable_const (c := (1/8192:ℝ)))
    ((arc.slope_cont.const_mul ρ).intervalIntegrable_of_Icc hq.1) lower
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at le
  have cost : (q-t) * (1/8192) / 2 ≤ ρ * max (energy (u t) - energy (u q)) 0 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) rp.le)
    have cheap : ρ * B ≤ (1/8192)/2 := le_of_lt low
    linarith only [le,mul_le_mul_of_nonneg_left (cap t st q hq) rp.le,
      mul_le_mul_of_nonneg_left cheap (sub_nonneg.mpr hq.1)]
  have sq : ρ^2 = T-t := Real.sq_sqrt (sub_nonneg.mpr ht.2.le)
  change 1/8192 ≤ ρ * slopeSize (u t) at high
  unfold charge
  rw [← sq]
  have nn : 0 ≤ q-t := sub_nonneg.mpr hq.1
  have ny : 0 ≤ slopeSize (u t) := sq_nonneg _
  linarith only [mul_le_mul high cost (by positivity) (by positivity)]

/-- The dates have disappeared. The reader only uses consecutive states. -/
def tally (v : ℕ → State) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, charge (v i) (v (i+1))

private theorem step (v : ℕ → State) (n : ℕ) :
    tally v (n+1) = tally v n + charge (v n) (v (n+1)) :=
  Finset.sum_range_succ _ _

variable {τ : ℕ → ℝ}

private theorem paid (run : Run u g s T) (join : Joins u g s T)
    (time : ∀ n, τ n ∈ Ico s T) (inc : Monotone τ) :
    ∃ B, ∀ n, tally (u ∘ τ) n ≤ B := by
  obtain ⟨C,nn,cap⟩ := force_cap run
  obtain ⟨v,eq,arc⟩ := join
  obtain ⟨M,bound⟩ := isCompact_Icc.bddAbove_image arc.slope_cont
  have upper (n) : slopeSize (u (τ n)) ≤ M := by
    rw [← eq (time n)]
    exact bound (mem_image_of_mem _ (Ico_subset_Icc_self (time n)))
  have mn : 0 ≤ M := (sq_nonneg _).trans (upper 0)
  have one (n) : charge (u (τ n)) (u (τ (n+1))) ≤ M *
      (energy (u (τ n)) - energy (u (τ (n+1))) + (τ (n+1) - τ n)*C) := by
    have le := inc (Nat.le_succ n)
    have nonneg := intervalIntegral.integral_nonneg (μ := volume) (f := fun z => slopeSize (u z))
      le (fun _ _ => sq_nonneg _)
    unfold charge
    exact mul_le_mul (upper n)
      (max_le (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr le) nn))
        (by linarith only [nonneg,cap _ (time n) _ ⟨le,(time (n+1)).2⟩]))
      (le_max_right _ _) mn
  have total (n) : tally (u ∘ τ) n ≤ M *
      (energy (u (τ 0)) - energy (u (τ n)) + (τ n - τ 0)*C) := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      rw [step]
      exact (add_le_add ih (one n)).trans_eq (by ring)
  refine ⟨M * (energy (u (τ 0)) + (T - τ 0)*C),fun n => (total n).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add (sub_le_self _ (energy_nn _))
    (mul_le_mul_of_nonneg_right (sub_le_sub (time n).2.le le_rfl) nn)) mn

/-- Arbitrary thinning is allowed, including repeated frames, provided
the samples still tend to T from below in order. -/
theorem joins_iff_bounded (run : Run u g s T) (time : ∀ n, τ n ∈ Ico s T)
    (inc : Monotone τ) (lim : Tendsto τ atTop (𝓝 T)) :
    Joins u g s T ↔ ∃ B, ∀ n, tally (u ∘ τ) n ≤ B := by
  refine ⟨fun join => paid run join time inc, ?_⟩
  rintro ⟨B,bound⟩
  by_contra miss
  obtain ⟨r,hr,cost⟩ := missed_pair run miss
  let S := tally (u ∘ τ)
  have mono : Monotone S := monotone_nat_of_le_succ fun n => by
    unfold S
    rw [step]
    exact le_add_of_nonneg_right (charge_nonneg _ _)
  have bd : BddAbove (range S) := ⟨B,forall_mem_range.mpr bound⟩
  let c : ℝ := (1/8192)^2 / 2
  have cp : 0 < c := by unfold c; norm_num
  obtain ⟨i,late,near⟩ := ((lim.eventually_const_lt hr.2).and
    ((tendsto_atTop_ciSup mono bd).eventually_const_lt
      (sub_lt_self _ (half_pos cp)))).exists
  have pay (j : ℕ) (ij : i ≤ j) :
      (τ j - τ i)*c ≤ (T - τ i)*(S j - S i) := by
    induction j, ij using Nat.le_induction with
    | base => simp
    | succ j ij ih =>
      have bill := cost _ ⟨late.le.trans (inc ij),(time j).2⟩ _
        ⟨inc (Nat.le_succ j),(time (j+1)).2⟩
      have enlarge := mul_le_mul_of_nonneg_right (sub_le_sub_left (inc ij) T)
        (charge_nonneg (u (τ j)) (u (τ (j+1))))
      have add : S (j+1) = S j + charge (u (τ j)) (u (τ (j+1))) := step _ _
      rw [add]
      unfold c at ih ⊢
      linarith only [ih,bill,enlarge]
  obtain ⟨j,jlate,ij⟩ := ((lim.eventually_const_lt (show (τ i + T)/2 < T by
    linarith only [(time i).2])).and (eventually_ge_atTop i)).exists
  have small : S j - S i < c/2 := by linarith only [near,le_ciSup bd j]
  have half : (T - τ i) / 2 < τ j - τ i := by linarith only [jlate]
  apply (pay j ij).not_gt
  calc
    _ < (T - τ i) * (c/2) := mul_lt_mul_of_pos_left small (sub_pos.mpr (time i).2)
    _ = (T - τ i) / 2 * c := by ring
    _ < _ := mul_lt_mul_of_pos_right half cp

end
end APulso.OrderedFrames
