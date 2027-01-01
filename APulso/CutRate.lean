import APulso.CutClock
import APulso.CutBand
import APulso.CutWeightSum
import APulso.CutScoreRate

/-! A bound on the absolute sum of the signed row integrals forces
continuation. The comparison uses the actual motion on a closed prefix. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Set MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r t b : ℝ}

open TerminalJoin

variable {h c ε : ℝ}

private theorem watch_ends (run : Run u g s T) (ht : t ∈ Ico s T)
    (hh : 0 < h) (short : h ≤ T-t) (F : Finset Lattice) :
    -totalAbs u T t ≤ watchSum u T h t F ∧
    watchSum u T h t F ≤ h/(T-t) * (energy (u t) + totalAbs u T t) := by
  have pos := hh.trans_le short
  have sm := (rows run ht).summable.abs.sum_le_tsum F (fun _ _ => abs_nonneg _)
  have e := ((LineSupply.energy_sum (u t)).summable.sum_le_tsum F
    (fun _ _ => sq_nonneg _)).trans_eq (LineSupply.energy_sum (u t)).tsum_eq
  constructor
  · apply (neg_le_neg sm).trans
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have a : 0 ≤ 2 * length p ^ 2 := by positivity
    have w := (watch_le a hh short).trans (div_le_one_of_le₀ short pos.le)
    have nn := watch_nonneg a hh short
    have d := le_abs_self (∫ q in t..T, out (u q) {p})
    nlinarith only [mul_nonneg nn (sq_nonneg ‖(u t).val p‖), d, mul_le_mul_of_nonneg_left d nn,
      mul_le_mul_of_nonneg_right w (abs_nonneg (∫ q in t..T, out (u q) {p}))]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add e sm) (div_nonneg hh.le pos.le))
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have a : 0 ≤ 2 * length p ^ 2 := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (watch_nonneg a hh short))
      (mul_le_mul_of_nonneg_right (watch_le a hh short) (add_nonneg (sq_nonneg _) (abs_nonneg _)))
    exact sub_le_iff_le_add.mpr (by
      linarith only [neg_le_abs (∫ q in t..T, out (u q) {p})])

private theorem price {x y τ : ℝ} (hp : 0 < τ) (hh : 0 < h)
    (dx : x ≤ ε * Real.sqrt τ) (dy : Real.sqrt τ * y ≤ ε) :
    2*h/τ^2 * x + h/τ * y ≤ 3*ε*h / (τ * Real.sqrt τ) := by
  have rp := Real.sqrt_pos.mpr hp
  have ry := (le_div_iff₀ rp).mpr ((mul_comm _ _).trans_le dy)
  refine (add_le_add (mul_le_mul_of_nonneg_left dx (by positivity : 0 ≤ 2*h/τ^2))
    (mul_le_mul_of_nonneg_left ry (by positivity : 0 ≤ h/τ))).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring


/-- The allowance ε = c/1000 used in the weighted sum of §1.42.11. -/
def workThreshold : ℝ := 1 / 8192 / 1000

theorem workThreshold_pos : 0 < workThreshold := by norm_num [workThreshold]

private theorem late_bounds (run : Run u g s T)
    (small : ∀ᶠ t in 𝓝[<] T, totalAbs u T t ≤ ε * Real.sqrt (T-t))
    (high : ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (T-t) * Brocot.slopeSize (u t)) (he : 0 < ε) :
    ∃ r ∈ Ico s T, ∀ t ∈ Ico r T,
      c ≤ Real.sqrt (T-t) * Brocot.slopeSize (u t) ∧
      totalAbs u T t ≤ ε * Real.sqrt (T-t) ∧
      Real.sqrt (T-t) * (energy (u t) + energy (g t)) ≤ ε := by
  obtain ⟨G,hG⟩ := isCompact_Icc.bddAbove_image (RelayCost.energy_cont run.force3)
  let M := RelayLate.reserve (u s) g s T + G
  have lim : Tendsto (fun t => Real.sqrt (T-t) * M) (𝓝[<] T) (𝓝 0) := by
    have idt : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    simpa using (idt.const_sub T).sqrt.mul_const M
  obtain ⟨r,hr,good⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Ico_mem_nhdsLT run.lt) (high.and (small.and
      (lim.eventually (gt_mem_nhds he)))))
  refine ⟨r,(good (left_mem_Ico.mpr hr)).1,fun t ht => ?_⟩
  obtain ⟨hy,hi,lo,force⟩ := good ht
  refine ⟨hi,lo,le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (run.energy_le hy) ?_) (Real.sqrt_nonneg _)) (le_of_lt force)⟩
  exact hG (mem_image_of_mem _ (Ico_subset_Icc_self hy))

/-- The weighted comparison in §1.42.11 works with any positive
lower bound c on the scaled squared slope throughout a final interval. -/
theorem not_totalAbs_bound_of_slope (run : Run u g s T) (hc : 0 < c)
    (high : ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (T-t) * Brocot.slopeSize (u t)) :
    ¬ ∀ᶠ t in 𝓝[<] T, totalAbs u T t ≤ c/1000 * Real.sqrt (T-t) := by
  intro small
  have he : 0 < c/1000 := by positivity
  obtain ⟨r,hr,good⟩ := late_bounds run small high he
  let A := energy (u r) + totalAbs u T r
  have lim : Tendsto (fun h => Real.sqrt h / (T-r) * A) (𝓝[>] 0) (𝓝 0) := by
    have idt : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (idt.sqrt.div_const (T-r)).mul_const A
  obtain ⟨h,⟨hh,short⟩,slim⟩ := (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show 0 < (T-r)/2 by linarith [hr.2])) |>.and
      (lim.eventually (gt_mem_nhds he))).exists
  have left : r ≤ T-2*h := by linarith
  have right : T-h ∈ Ico r T := ⟨by linarith,by linarith⟩
  obtain ⟨F,band⟩ := finite_slope run hc hh (hr.1.trans left)
    (fun t ht => (good t ⟨left.trans ht.1,ht.2.trans_lt right.2⟩).1)
  refine clock_impossible (Q := fun y => watchSum u T h y F) hc hh (ε := c/1000) rfl left
    (watchSum_continuous run hr.1 hh (by linarith) F) ?_ ?_ ?_
  · refine (watch_ends run hr hh (by linarith) F).2.trans ?_
    have v := mul_le_mul_of_nonneg_right (le_of_lt slim) (Real.sqrt_nonneg h)
    change h / (T-r) * A ≤ _
    refine le_trans (le_of_eq ?_) v
    rw [show Real.sqrt h / (T-r) * A * Real.sqrt h =
      (Real.sqrt h * Real.sqrt h) / (T-r) * A by ring, Real.mul_self_sqrt hh.le]
  · have endBound := (good (T-h) right).2.1
    rw [sub_sub_cancel] at endBound
    exact (neg_le_neg endBound).trans
      (watch_ends run ⟨hr.1.trans right.1,right.2⟩ hh (by linarith) F).1
  · intro y hy
    have hy' : y ∈ Ico r T := ⟨hy.1,hy.2.trans right.2⟩
    obtain ⟨v,dv,bound⟩ := watchSum_rate run ⟨hr.1.trans hy.1,hy'.2⟩ hh (by linarith [hy.2]) F
    obtain ⟨dx,dy⟩ := (good y hy').2
    refine ⟨v,dv,bound.trans (sub_le_sub (price (sub_pos.mpr hy'.2) hh dx dy) ?_)⟩
    split
    · have l := band y ⟨by linarith,hy.2.le⟩
      rw [show c / (48 * Real.sqrt h) = 1/12 * (c / (4 * Real.sqrt h)) by ring]
      exact mul_le_mul_of_nonneg_left l (by norm_num)
    · exact le_rfl

/-- A single absolute allowance for the work integrals suffices.
The starting date for the estimate can depend on the run. -/
theorem joins_of_totalAbs_bound (run : Run u g s T)
    (small : ∀ᶠ t in 𝓝[<] T, totalAbs u T t ≤ workThreshold * Real.sqrt (T-t)) :
    Joins u g s T := by
  by_contra miss
  exact not_totalAbs_bound_of_slope run (by norm_num) (missed_slope_bound run miss) small

/-- The square root rate on the signed work integrals suffices to join the
prescribed run. The argument never differentiates an infinite sum. -/
theorem joins_of_small (run : Run u g s T) (small : Small T (totalAbs u T)) :
    Joins u g s T :=
  joins_of_totalAbs_bound run (small _ workThreshold_pos)

theorem totalAbs_criterion (run : Run u g s T) :
    Joins u g s T ↔ Small T (totalAbs u T) :=
  ⟨small_totalAbs_of_joins run, joins_of_small run⟩

/-- Only one common split is needed at a time. Its starting date is fixed. -/
theorem extra_criterion (run : Run u g s T) (hr : r ∈ Ico s T) :
    Joins u g s T ↔ Small T (fun t => extra u r t T) :=
  (totalAbs_criterion run).trans (small_iff_totalAbs run hr).symm

end
end APulso.CutFlow
