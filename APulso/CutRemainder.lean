import APulso.CutScoreRate
import APulso.SignedOverlap

/-! The signed work lists in §§1.42.3–4. The two overlaps in (146)
give the exact remainder in the absolute sum of §4.5. Their limit
uses only summability at the fixed start and decay of each row. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r t : ℝ}

/-- Signed outward work. At the terminal date this is the list d(r). -/
def outWork (u : ℝ → State) (r t : ℝ) (p : Lattice) : ℝ :=
  ∫ q in r..t, out (u q) {p}

theorem outWork_eq (u : ℝ → State) (r t : ℝ) (p : Lattice) :
    outWork u r t p = -(∫ q in r..t, LineWork.work (u q) p) := by
  simp [outWork, out, intervalIntegral.integral_neg]

/-- The contribution of one row to the two overlaps in (146). -/
def rowOverlap (u : ℝ → State) (r t T : ℝ) (p : Lattice) : ℝ :=
  SignedOverlap.term (outWork u r T p) (outWork u t T p)

/-- The common part of the two terminal lists, counted separately for each sign. -/
def workOverlap (u : ℝ → State) (r t T : ℝ) : ℝ :=
  SignedOverlap.overlap (outWork u r T) (outWork u t T)

theorem workOverlap_eq (h : Run u g s T) (hr : r ∈ Ico s T) (t : ℝ) :
    workOverlap u r t T = (∑' p, min (loss u r T p) (loss u t T p)) +
      ∑' p, min (gain u r T p) (gain u t T p) :=
  SignedOverlap.overlap_eq (rows h hr).summable (outWork u t T)

private theorem work_lists (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Icc r T) :
    Summable (outWork u t T) ∧
      ∀ p, outWork u r t p = outWork u r T p - outWork u t T p := by
  rcases ht.2.eq_or_lt with rfl | lt
  · have z : outWork u t t = 0 := by ext p; simp [outWork]
    simp [z]
    exact summable_zero
  exact ⟨(rows h ⟨hr.1.trans ht.1,lt⟩).summable,
    fun p => eq_sub_iff_add_eq.mpr (work_split h hr ⟨ht.1,lt⟩ p)⟩

/-- Subtract the overlap from the late gain before summing.
The remainder is the change in the old loss, back from T to t. -/
theorem gain_sub_rowOverlap (h : Run u g s T) (hr : r ∈ Ico s T)
    (ht : t ∈ Icc r T) (p : Lattice) :
    gain u t T p - rowOverlap u r t T p = loss u r t p - loss u r T p := by
  change _ = max (outWork u r t p) 0 - max (outWork u r T p) 0
  rw [(work_lists h hr ht).2 p]
  exact SignedOverlap.neg_part_sub_term ..

/-- The error in the absolute sum before the split is minus twice the overlap. -/
theorem totalAbs_split (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Icc r T) :
    totalAbs u t r = totalAbs u T r + totalAbs u T t - 2 * workOverlap u r t T := by
  obtain ⟨sm, sub⟩ := work_lists h hr ht
  refine Eq.trans ?_ (SignedOverlap.tsum_abs_sub_eq (rows h hr).summable sm)
  exact tsum_congr fun p => congrArg abs (sub p)

/-- The extra score at the common date is V(t) minus the same overlap. -/
theorem extra_eq_totalAbs_sub_overlap (h : Run u g s T) (hr : r ∈ Ico s T) (ht : t ∈ Icc r T) :
    extra u r t T = totalAbs u T t - workOverlap u r t T := by
  obtain ⟨sm, sub⟩ := work_lists h hr ht
  have first : score u r t = ∑' p, max (outWork u t T p - outWork u r T p) 0 := by
    refine tsum_congr fun p => ?_
    change max (-outWork u r t p) 0 = _
    rw [sub p, neg_sub]
  rw [extra, first]
  exact SignedOverlap.tsum_gain_eq (rows h hr).summable sm

theorem workOverlap_limit (h : Run u g s T) (hr : r ∈ Ico s T) :
    Tendsto (fun t => workOverlap u r t T) (𝓝[<] T) (𝓝 0) :=
  SignedOverlap.tendsto_overlap_zero (b := fun t => outWork u t T)
    (rows h hr).summable (row_late h)

/-- The absolute sums split asymptotically even if the gap is positive. -/
theorem totalAbs_remainder_limit (h : Run u g s T) (hr : r ∈ Ico s T) :
    Tendsto (fun t => totalAbs u t r - (totalAbs u T r + totalAbs u T t))
      (𝓝[<] T) (𝓝 0) := by
  have lim := ((workOverlap_limit h hr).const_mul 2).neg
  rw [mul_zero, neg_zero] at lim
  refine lim.congr' ?_
  filter_upwards [Icc_mem_nhdsLT hr.2] with t ht
  rw [totalAbs_split h hr ht]
  ring

/-- Move the start of the final interval up to T. -/
theorem totalAbs_limit (h : Run u g s T) :
    Tendsto (totalAbs u T) (𝓝[<] T) (𝓝 (TerminalMass.gap u g s T)) := by
  have lim := (tendsto_const_nhds (x := TerminalMass.gap u g s T)).add ((late h).const_mul 2)
  rw [mul_zero, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT h.lt] with t ht
  exact (totalAbs_eq h ht).symm

/-- Applied to totalAbs_limit, this gives (147) by the absolute sum argument. -/
theorem extra_limit_of_totalAbs (h : Run u g s T) (hr : r ∈ Ico s T) {d : ℝ}
    (lim : Tendsto (totalAbs u T) (𝓝[<] T) (𝓝 d)) :
    Tendsto (fun t => extra u r t T) (𝓝[<] T) (𝓝 d) := by
  have diff := lim.sub (workOverlap_limit h hr)
  rw [sub_zero] at diff
  refine diff.congr' ?_
  filter_upwards [Icc_mem_nhdsLT hr.2] with t ht
  exact (extra_eq_totalAbs_sub_overlap h hr ht).symm

end
end APulso.CutFlow
