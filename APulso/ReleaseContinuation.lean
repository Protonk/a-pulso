import APulso.ReleaseBarrier
import APulso.ReleaseCost
import APulso.ReleaseGap

/-! The coast pays for existence under the force. Only the coast must
initially be known to reach the requested time. -/

namespace APulso.Release
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set MeasureTheory Real
noncomputable section
variable {u v g : ℝ → State} {t H : ℝ}

/-- At first contact the price has to pay for the gap measured on the
coast's clock. In particular this uses the mass of v in the mixed term. -/
theorem at_contact (hu : Arc u (fun x => (g x).val) 0 t)
    (hv : Arc v (fun _ => 0) 0 t) (ht : 0 ≤ t)
    (cr : ContinuousOn (fun x => minusOne (g x).val) (Icc 0 t))
    (init : u 0 = v 0)
    (cap : ∀ x ∈ Icc 0 t, minusOne ((u x).val - (v x).val) ≤ 2) :
    let d := minusOne ((u t).val - (v t).val)
    weight v t * (d * exp (-d / 2)) ≤ price v g t := by
  let w := fun x => (u x).val - (v x).val
  have cw := difference_masses hu.regular hv.regular
  have cv := (path_masses hv.regular (fun x _ => (v x).property.1.1)
    (fun _ _ _ => rfl)).2.1
  refine stopped ht (fun x => wiener (v x).val) (fun x => minusOne (w x))
    (fun x => wiener (w x)) (fun x => plusOne (w x)) (fun x => minusOne (g x).val)
    cv cw.1 cw.2.1 cw.2.2 cr ?_ ?_ ?_ ?_
  · exact fun _ _ => ⟨tsum_nonneg (fun _ => norm_nonneg _), minusOne_nonneg _,
      tsum_nonneg (fun _ => norm_nonneg _),
      tsum_nonneg (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)),
      minusOne_nonneg _⟩
  · exact fun x hx => ⟨wiener_interpolation (stateDifference (u x) (v x)), cap x hx⟩
  · exact fun _ _ ha ab hb => increment (hu.restrict ha hb) (hv.restrict ha hb) ab
      (cr.mono (Icc_subset_Icc ha hb))
  · simp [w,init,minusOne,negativeRow]

/-- One strict inequality at H supplies one cap below two for *all*
prefixes of the forced experiment, before the experiment exists at H. -/
theorem gap_cap (hv : Arc v (fun _ => 0) 0 H) (hH : 0 ≤ H)
    (cr : ContinuousOn (fun x => minusOne (g x).val) (Icc 0 H))
    (small : price v g H < weight v H * (2 * exp (-1))) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 2 ∧ ∀ t ∈ Icc 0 H, ∀ u : ℝ → State, u 0 = v 0 →
      Arc u (fun x => (g x).val) 0 t →
      ∀ x ∈ Icc 0 t, minusOne ((u x).val - (v x).val) ≤ θ := by
  have wp : 0 < weight v H := exp_pos _
  have pp : 0 ≤ price v g H := intervalIntegral.integral_nonneg hH
    (fun _ _ => mul_nonneg (exp_pos _).le (minusOne_nonneg _))
  have pos := mul_pos wp (exp_pos (-1))
  have lt : price v g H / (weight v H * exp (-1)) < 2 :=
    (div_lt_iff₀ pos).mpr (by linarith only [small])
  obtain ⟨θ,low,high⟩ := exists_between lt
  have hp := lt_of_le_of_lt (div_nonneg pp pos.le) low
  refine ⟨θ,hp,high,?_⟩
  intro t ht u init hu
  have c := (difference_masses hu.regular (hv.restrict le_rfl ht.2).regular).1
  apply no_contact c (by simpa [init,minusOne,negativeRow] using hp)
  intro x hx cap
  have xH : x ∈ Icc 0 H := ⟨hx.1,hx.2.trans ht.2⟩
  have bound := at_contact (hu.restrict le_rfl hx.2) (hv.restrict le_rfl xH.2) hx.1
    (cr.mono (Icc_subset_Icc_right xH.2)) init (fun r hr => (cap r hr).trans high.le)
  let d := minusOne ((u x).val - (v x).val)
  have nd : 0 ≤ d := minusOne_nonneg _
  have le : d ≤ 2 := (cap x (right_mem_Icc.mpr hx.1)).trans high.le
  apply (mul_lt_mul_iff_left₀ pos).mp
  calc
    d * (weight v H * exp (-1)) = weight v H * (d * exp (-1)) := by ring
    _ ≤ weight v x * (d * exp (-d / 2)) := by
      apply mul_le_mul (weight_prefix hv xH) _ (by positivity) (exp_pos _).le
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [le])) nd
    _ ≤ price v g H := bound.trans (price_prefix hv cr xH)
    _ < θ * (weight v H * exp (-1)) := (div_lt_iff₀ pos).mp low

/-- A uniform cap on the separation gives a bound on the actual action
on every prefix. This is the input to §1.3.16. -/
theorem forced_of_gap (hv : Arc v (fun _ => 0) 0 H) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    {θ : ℝ} (hθ : 0 < θ) (lt : θ < 2)
    (cap : ∀ t ∈ Icc 0 H, ∀ u : ℝ → State, u 0 = v 0 →
      Arc u (fun x => (g x).val) 0 t →
      ∀ x ∈ Icc 0 t, minusOne ((u x).val - (v x).val) ≤ θ) :
    ∃ u : ℝ → State, u 0 = v 0 ∧ Arc u (fun x => (g x).val) 0 H := by
  have cr := mass_cont cg
  let I := ∫ x in (0:ℝ)..H, wiener (v x).val ^ 2
  let C := (2 + 2 * θ ^ 2 / (1 - θ / 2) ^ 2) * I +
    4 * θ / (1 - θ / 2) * impulse g 0 H
  apply forced_of_discount (left_mem_Icc.mpr hH) cg (v 0) (exp_pos (-C))
  intro t ht u init hu
  have hi : (∫ x in (0:ℝ)..t, wiener (v x).val ^ 2) ≤ I :=
    neg_le_neg_iff.mp (exp_le_exp.mp (hv.weight_prefix ht))
  have hr : impulse g 0 t ≤ impulse g 0 H :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall fun _ => minusOne_nonneg _)
      (cr.intervalIntegrable_of_Icc hH)
  exact exp_le_exp.mpr (neg_le_neg (action hu (hv.restrict le_rfl ht.2) ht.1
    (cr.mono (Icc_subset_Icc_right ht.2)) init hθ lt (cap t ht u init hu) hi hr))

/-- Reaching the horizon under the force follows from one comparison
with the coast up to that same date. No later coast is assumed. -/
theorem forced_of_price (hv : Arc v (fun _ => 0) 0 H) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (small : price v g H < weight v H * (2 * exp (-1))) :
    ∃ u : ℝ → State, u 0 = v 0 ∧ Arc u (fun x => (g x).val) 0 H := by
  have cr := mass_cont cg
  obtain ⟨θ,hθ,lt,cap⟩ := gap_cap hv hH cr small
  exact forced_of_gap hv hH cg hθ lt cap

/-- If the prescribed force cannot reach the horizon, the actual
difference must cross every positive level below two before then.
The cost reported here is paid already at that crossing. -/
theorem crossing (hv : Arc v (fun _ => 0) 0 H) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (miss : ¬ ∃ u : ℝ → State, u 0 = v 0 ∧ Arc u (fun x => (g x).val) 0 H)
    {θ : ℝ} (pos : 0 < θ) (lt : θ < 2) :
    ∃ r ∈ Ioo 0 H, ∃ u : ℝ → State, u 0 = v 0 ∧ Arc u (fun x => (g x).val) 0 r ∧
      minusOne ((u r).val - (v r).val) = θ ∧
      (∀ x ∈ Icc 0 r, minusOne ((u x).val - (v x).val) ≤ θ) ∧
      weight v r * (θ * exp (-θ / 2)) ≤ price v g r := by
  by_contra missing
  apply miss
  apply forced_of_gap hv hH cg pos lt
  intro t ht u init hu
  have short : t < H := ht.2.lt_of_ne (fun e => miss ⟨u,init,e ▸ hu⟩)
  have c := (difference_masses hu.regular (hv.restrict le_rfl ht.2).regular).1
  have zero := (minusOne_sub_eq_zero_iff _ _).mpr init
  apply no_contact c (zero.trans_lt pos)
  intro r hr cap
  by_contra! high
  have eq := le_antisymm (cap r (right_mem_Icc.mpr hr.1)) high
  have late : 0 < r := hr.1.lt_of_ne (by
    intro e
    subst r
    exact pos.ne (zero.symm.trans eq))
  have before := hr.2.trans_lt short
  have arc := hu.restrict le_rfl hr.2
  apply missing
  refine ⟨r,⟨late,before⟩,u,init,arc,eq,cap,?_⟩
  have cost := at_contact arc (hv.restrict le_rfl before.le) hr.1
    ((mass_cont cg).mono (Icc_subset_Icc_right before.le)) init
    (fun x hx => (cap x hx).trans lt.le)
  simpa only [eq] using cost

end
end APulso.Release
