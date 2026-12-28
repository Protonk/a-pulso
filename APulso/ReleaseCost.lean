import APulso.ForcedValue
import APulso.VerticalReading

/-! Compare a force with switching it off at the start of an interval.
The weight in the price is computed on the coast alone. -/

namespace APulso.Release
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set Real MeasureTheory
noncomputable section

variable {g u v : ℝ → State} {H s t : ℝ}

/-- Fourth root of the coast discount, on its elapsed clock. -/
def weight (v : ℝ → State) (t : ℝ) : ℝ :=
  exp (-(∫ x in (0:ℝ)..t, wiener (v x).val ^ 2) / 4)

/-- Integrated size of the force, with no cancellation between dates. -/
def impulse (g : ℝ → State) (s t : ℝ) : ℝ :=
  ∫ x in s..t, minusOne (g x).val

/-- The same force measured against the coast from the release state.
Here both paths use elapsed time starting at zero. -/
def price (v g : ℝ → State) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..t, weight v x * minusOne (g x).val

theorem mass_cont (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) :
    ContinuousOn (fun t => minusOne (g t).val) (Icc 0 H) :=
  (path_masses (Primitive.continuous3 cg) (fun t _ => (g t).property.1.1)
    (fun _ _ _ => rfl)).1

theorem weight_cont (hv : Arc v (fun _ => 0) 0 H) (hH : 0 ≤ H) :
    ContinuousOn (weight v) (Icc 0 H) := by
  have c := (path_masses hv.regular (fun t _ => (v t).property.1.1)
    (fun _ _ _ => rfl)).2.1
  have ci := intervalIntegral.continuousOn_primitive_interval'
    ((c.pow 2).intervalIntegrable_of_Icc hH (μ := volume)) (left_mem_uIcc (a := (0:ℝ)) (b := H))
  rw [uIcc_of_le hH] at ci
  exact (ci.neg.div_const 4).rexp

theorem weight_prefix (hv : Arc v (fun _ => 0) 0 H) (ht : t ∈ Icc 0 H) :
    weight v H ≤ weight v t := by
  have low := exp_le_exp.mp (hv.weight_prefix ht)
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right low (by norm_num))

theorem price_prefix (hv : Arc v (fun _ => 0) 0 H)
    (cr : ContinuousOn (fun x => minusOne (g x).val) (Icc 0 H))
    (ht : t ∈ Icc 0 H) : price v g t ≤ price v g H :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le (minusOne_nonneg _))
    (((weight_cont hv (ht.1.trans ht.2)).mul cr).intervalIntegrable_of_Icc (ht.1.trans ht.2))

theorem price_le (hv : Arc v (fun _ => 0) 0 H) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) :
    price v g H ≤ impulse g 0 H := by
  have cr := mass_cont cg
  apply intervalIntegral.integral_mono_on hH
    (((weight_cont hv hH).mul cr).intervalIntegrable_of_Icc hH) (cr.intervalIntegrable_of_Icc hH)
  intro t ht
  apply mul_le_of_le_one_left (minusOne_nonneg _)
  apply exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _))) (by norm_num)

theorem impulse_nonneg (g : ℝ → State) (st : s ≤ t) : 0 ≤ impulse g s t :=
  intervalIntegral.integral_nonneg st (fun _ _ => minusOne_nonneg _)

theorem shift_impulse (g : ℝ → State) (s t : ℝ) :
    impulse (fun x => g (s+x)) 0 (t-s) = impulse g s t := by
  unfold impulse
  rw [intervalIntegral.integral_comp_add_left (fun x => minusOne (g x).val) s,
    add_zero, add_sub_cancel]

theorem shift_cont (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (hs : s ∈ Icc 0 H) :
    ContinuousOn (fun t => hilbert5 (g (s+t))) (Icc 0 (H-s)) :=
  cg.comp (by fun_prop : ContinuousOn (fun t => s+t) (Icc 0 (H-s)))
    (fun t ht => ⟨hs.1.trans (le_add_of_nonneg_right ht.1), by linarith only [ht.2]⟩)

end
end APulso.Release
