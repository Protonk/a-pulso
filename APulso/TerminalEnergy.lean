import APulso.TerminalRows
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The energy balance has a finite limit as the attained dates tend
to T from the left. The prescribed force is known up to T. The two
time integrals ignore any value assigned to the path there. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Brocot Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

/-- Total energy at the left limit, computed by the two time integrals. -/
def TerminalMass.closing (u g : ℝ → State) (s T : ℝ) : ℝ :=
  energy (u s) + 2 * (∫ t in s..T, Arc.forceWork (u t) (g t)) -
    2 * (∫ t in s..T, slopeSize (u t))

namespace TerminalRows.Run
variable {u g : ℝ → State} {s T : ℝ}

/-- The allowance for all attained prefixes bounds the integral up to T. -/
theorem slope_integrable (h : Run u g s T) :
    IntervalIntegrable (fun t => slopeSize (u t)) volume s T := by
  let b (t : ℝ) := if t ∈ Ico s T then t else s
  have hb (t : ℝ) : b t ∈ Ico s T := by
    unfold b
    split
    · assumption
    exact ⟨le_rfl,h.lt⟩
  have lim : Tendsto b (𝓝[<] T) (𝓝 T) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ico_mem_nhdsLT h.lt] with t ht using (if_pos ht).symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h.lt.le]
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right
    (I := RelayLate.reserve (u s) g s T)
    (fun t => (h.arc _ (hb t)).slope_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    lim (Eventually.of_forall fun t => ?_)
  rw [← intervalIntegral.integral_of_le (hb t).1]
  have nn (x) : 0 ≤ slopeSize (u x) := sq_nonneg _
  simp only [Real.norm_of_nonneg (nn _)]
  exact (h.arc _ (hb t)).slope_budget (hb t).1 (hb t).2.le h.force3

private theorem work_le (x y : State) :
    ‖Arc.forceWork x y‖ ≤ slopeSize x + ‖lowerOperator 4 (hilbert3 y)‖ ^ 2 := by
  let a := lowerOperator 2 (hilbert3 x)
  let b := lowerOperator 4 (hilbert3 y)
  have eq : ‖a‖ ^ 2 = slopeSize x := by
    have norm := lower_operator_norm x (by decide : 1 ≤ 3)
    rw [show 3-1 = 2 by decide] at norm
    exact congrArg (· ^ 2) norm
  change ‖(inner ℂ a b).re‖ ≤ slopeSize x + ‖b‖ ^ 2
  rw [Real.norm_eq_abs, ← eq]
  exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm a b)).trans
    (by nlinarith only [sq_nonneg (‖a‖-‖b‖), sq_nonneg ‖a‖, sq_nonneg ‖b‖])

theorem work_integrable (h : Run u g s T) :
    IntervalIntegrable (fun t => Arc.forceWork (u t) (g t)) volume s T := by
  have cy : ContinuousOn (fun t => hilbert3 (u t)) (Ioo s T) := by
    intro t ht
    obtain ⟨b,tb,bt⟩ := exists_between ht.2
    exact ((h.arc b ⟨(ht.1.trans tb).le,bt⟩).regular.continuousAt
      (Icc_mem_nhds ht.1 tb)).continuousWithinAt
  have cw : ContinuousOn (fun t => Arc.forceWork (u t) (g t)) (Ioo s T) :=
    Complex.continuous_re.comp_continuousOn
      (((lowerOperator 2).continuous.comp_continuousOn cy).inner
        ((lowerOperator 4).continuous.comp_continuousOn (h.force3.mono Ioo_subset_Icc_self)))
  have cont := ((lowerOperator 4).continuous.comp_continuousOn h.force3).norm.pow 2
  have cf := cont.intervalIntegrable_of_Icc (μ := volume) h.lt.le
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.lt.le]
  have bound := (intervalIntegrable_iff_integrableOn_Ioo_of_le h.lt.le).mp
    (h.slope_integrable.add cf)
  exact Integrable.mono' bound (cw.aestronglyMeasurable measurableSet_Ioo)
    (Eventually.of_forall fun t => work_le (u t) (g t))

private theorem primitive {f : ℝ → ℝ} (lt : s < T) (hf : IntervalIntegrable f volume s T) :
    Tendsto (fun b => ∫ t in s..b, f t) (𝓝[<] T) (𝓝 (∫ t in s..T, f t)) := by
  have hi : IntegrableOn f (uIcc s T) := by
    rw [uIcc_of_le lt.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le lt.le).mp hf
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le lt.le] at hc
  exact (hc T (right_mem_Icc.mpr lt.le)).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT lt) Ico_subset_Icc_self))

theorem energy_limit (h : Run u g s T) :
    Tendsto (fun t => energy (u t)) (𝓝[<] T) (𝓝 (TerminalMass.closing u g s T)) := by
  have work := (primitive h.lt h.work_integrable).const_mul 2
  have slope := (primitive h.lt h.slope_integrable).const_mul 2
  refine ((work.const_add (energy (u s))).sub slope).congr' ?_
  filter_upwards [Ico_mem_nhdsLT h.lt] with t ht
  exact sub_eq_iff_eq_add.mpr ((h.arc t ht).energy_balance ht.1
    (h.force3.mono (Icc_subset_Icc_right ht.2.le))).symm

end TerminalRows.Run
end
end APulso
