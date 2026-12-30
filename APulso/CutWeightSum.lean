import APulso.CutWeightRow

/-! Test a finite family of rows on the same interval. The error is
controlled by the absolute sum of the integrated signed outflows. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T h t r b : ℝ}

def watchSum (u : ℝ → State) (T h t : ℝ) (F : Finset Lattice) : ℝ :=
  ∑ p ∈ F, watch (2 * length p ^ 2) h (T - t) *
    (‖(u t).val p‖^2 - (∫ q in t..T, out (u q) {p}))

theorem watchSum_continuous (run : Run u g s T) (hr : s ≤ r)
    (pos : 0 < h) (le : h ≤ T - b) (F : Finset Lattice) :
    ContinuousOn (fun t => watchSum u T h t F) (Icc r b) := by
  have bt : b < T := sub_pos.mp (pos.trans_le le)
  apply continuousOn_finsetSum
  intro p _
  have c := intervalIntegral.continuousOn_primitive_interval'
    (integrable run ⟨le_rfl,run.lt⟩ {p}) right_mem_uIcc
  rw [uIcc_of_le run.lt.le] at c
  have d : ContinuousOn (fun t => ∫ q in t..T, out (u q) {p}) (Icc r b) := by
    apply (c.neg.mono (Icc_subset_Icc hr bt.le)).congr
    intro y _
    simp only [Pi.neg_apply, ← intervalIntegral.integral_symm T]
  apply ContinuousOn.mul
  · intro t ht
    exact (watch_deriv (show 0 ≤ 2 * length p ^ 2 by positivity) pos
      (le.trans (sub_le_sub_left ht.2 T))).continuousAt.continuousWithinAt
  apply ContinuousOn.sub _ d
  intro t ht
  have arc := run.arc b ⟨hr.trans (ht.1.trans ht.2),bt⟩
  exact (((OutputMass.row_cont arc.regular p).norm.pow 2).mono (Icc_subset_Icc_left hr)) t ht

private theorem watchRate_sum_le (run : Run u g s T) (ht : t ∈ Ico s T)
    (pos : 0 < h) (le : h ≤ T - t) (F : Finset Lattice) :
    (∑ p ∈ F, watchRate u g T h t p) ≤
      2 * h / (T - t)^2 * (∑' p, |∫ q in t..T, out (u q) {p}|) +
      h / (T - t) * (energy (u t) + energy (g t)) -
      (if T - t ≤ 2*h then (1/12:ℝ) * (∑ p ∈ F, profile 1 (u t).val p ^ 2) else 0) := by
  have e (x : State) : (∑ p ∈ F, ‖x.val p‖^2) ≤ energy x :=
    ((LineSupply.energy_sum x).summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq
      (LineSupply.energy_sum x).tsum_eq
  have d := (rows run ht).summable.abs.sum_le_tsum F (fun _ _ => abs_nonneg _)
  have tp := pos.trans_le le
  refine (Finset.sum_le_sum (s := F) (fun p _ => watchRate_le u g pos le p)).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  apply sub_le_sub
  · exact add_le_add (mul_le_mul_of_nonneg_left d (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add (e _) (e _)) (by positivity))
  by_cases near : T - t ≤ 2*h <;> simp [near, Finset.mul_sum]

/-- At the last scale, the derivative pays for a fixed fraction of
the selected slope. This includes the date with exactly h remaining. -/
theorem watchSum_rate (run : Run u g s T) (ht : t ∈ Ico s T)
    (pos : 0 < h) (le : h ≤ T - t) (F : Finset Lattice) :
    ∃ v : ℝ, HasDerivWithinAt (fun y => watchSum u T h y F) v (Ici t) t ∧
      v ≤ 2 * h / (T - t)^2 * (∑' p, |∫ q in t..T, out (u q) {p}|) +
        h / (T - t) * (energy (u t) + energy (g t)) -
        (if T - t ≤ 2*h then (1/12:ℝ) * (∑ p ∈ F, profile 1 (u t).val p ^ 2) else 0) :=
  ⟨_, HasDerivWithinAt.fun_sum (u := F) (fun p _ => watchRow_rate run ht pos le p),
    watchRate_sum_le run ht pos le F⟩

end
end APulso.CutFlow
