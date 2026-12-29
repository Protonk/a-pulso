import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith

/-! A comparison for squared output mass on each attained interval. A
discount depending on the observed value z is allowed when z is bounded
by a fixed affine function of the accumulated mass. -/

namespace APulso.OutputGauge
open Set MeasureTheory
noncomputable section

structure Gauge (D : ℝ → ℝ) : Prop where
  cont : ContinuousOn D (Ici 1)
  pos : ∀ x ≥ 1, 0 < D x
  mono : MonotoneOn D (Ici 1)

def action (Γ : ℝ → ℝ) (s t : ℝ) := ∫ v in s..t, Γ v ^ 2

def discounted (D Γ z : ℝ → ℝ) (s b : ℝ) := ∫ t in s..b, Γ t ^ 2 / D (z t)

def primitive (D : ℝ → ℝ) (r : ℝ) := ∫ x in (1 : ℝ)..r, 1 / D x

variable {s b C : ℝ} {D Γ z : ℝ → ℝ}

private theorem Gauge.split (g : Gauge D) {x y : ℝ} (hx : 1 ≤ x) (xy : x ≤ y) :
    primitive D y = primitive D x + ∫ r in x..y, 1 / D r := by
  have c : ContinuousOn (fun r => 1 / D r) (Ici 1) :=
    continuousOn_const.div g.cont (fun r hr => (g.pos r hr).ne')
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((c.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx)
    ((c.mono (fun _ h => hx.trans h.1)).intervalIntegrable_of_Icc xy)).symm

theorem Gauge.primitive_mono (g : Gauge D) : MonotoneOn (primitive D) (Ici 1) := by
  intro x hx y _ xy
  rw [g.split hx xy]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg xy fun r hr =>
    (one_div_pos.mpr (g.pos r (le_trans hx hr.1))).le)

private theorem action_cont (sb : s ≤ b) (cΓ : ContinuousOn Γ (Icc s b)) :
    ContinuousOn (action Γ s) (Icc s b) := by
  have cp := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := s) (b := b) (f := fun t => Γ t ^ 2)
    (by rw [uIcc_of_le sb]; exact (cΓ.pow 2).integrableOn_Icc)
  rw [uIcc_of_le sb] at cp
  exact cp

private theorem Gauge.integrable (g : Gauge D) (sb : s ≤ b)
    (cΓ : ContinuousOn Γ (Icc s b)) (cz : ContinuousOn z (Icc s b))
    (lo : ∀ t ∈ Icc s b, 1 ≤ z t) :
    IntervalIntegrable (fun t => Γ t ^ 2 / D (z t)) volume s b :=
  ((cΓ.pow 2).div (g.cont.comp cz lo)
    (fun t ht => (g.pos _ (lo t ht)).ne')).intervalIntegrable_of_Icc sb

/-- Change variables using the accumulated square. No strict increase
or extension past the ends of the attained interval is required. -/
private theorem substitute (D : ℝ → ℝ) (sb : s ≤ b) (cΓ : ContinuousOn Γ (Icc s b))
    (hC : 0 ≤ C) :
    (∫ x in C..C * (1 + action Γ s b), 1 / D x) =
      C * ∫ t in s..b, Γ t ^ 2 / D (C * (1 + action Γ s t)) := by
  let f t := C * (1 + action Γ s t)
  have c : ContinuousOn (fun t => Γ t ^ 2) (Icc s b) := cΓ.pow 2
  have cf : ContinuousOn f (uIcc s b) := by
    rw [uIcc_of_le sb]
    exact ((action_cont sb cΓ).const_add 1).const_mul C
  have df (t : ℝ) (ht : t ∈ Ioo (min s b) (max s b)) :
      HasDerivAt f (C * Γ t ^ 2) t := by
    rw [min_eq_left sb, max_eq_right sb] at ht
    have ci := c.mono Ioo_subset_Icc_self
    have d := intervalIntegral.integral_hasDerivAt_right
      ((c.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      (ci.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (ci.continuousAt (isOpen_Ioo.mem_nhds ht))
    exact (d.const_add 1).const_mul C
  have eq := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun x => 1 / D x) cf df (fun _ _ => mul_nonneg hC (sq_nonneg _))
  rw [show f s = C by simp [f, action]] at eq
  refine eq.symm.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change 1 / D (f t) * (C * Γ t ^ 2) = C * (Γ t ^ 2 / D (f t))
  ring

/-- The primitive evaluated at the upper bound for z is controlled by
the discounted action, even when z decreases along the interval. -/
theorem Gauge.estimate (g : Gauge D) (hC : 1 ≤ C) (sb : s ≤ b)
    (cΓ : ContinuousOn Γ (Icc s b)) (cz : ContinuousOn z (Icc s b))
    (cap : ∀ t ∈ Icc s b, 1 ≤ z t ∧ z t ≤ C * (1 + action Γ s t)) :
    primitive D (C * (1 + action Γ s b)) ≤
      primitive D C + C * discounted D Γ z s b := by
  have nn := zero_le_one.trans hC
  have right : C ≤ C * (1 + action Γ s b) :=
    le_mul_of_one_le_right nn (le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg sb fun t _ => sq_nonneg (Γ t)))
  rw [g.split hC right, substitute D sb cΓ nn]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ nn)
  let f t := C * (1 + action Γ s t)
  have cf : ContinuousOn f (Icc s b) := ((action_cont sb cΓ).const_add 1).const_mul C
  have lower (t) (ht : t ∈ Icc s b) := (cap t ht).1.trans (cap t ht).2
  apply intervalIntegral.integral_mono_on sb (g.integrable sb cΓ cf lower)
    (g.integrable sb cΓ cz fun t ht => (cap t ht).1)
  intro t ht
  obtain ⟨lo, hi⟩ := cap t ht
  exact div_le_div_of_nonneg_left (sq_nonneg _) (g.pos _ lo) (g.mono lo (lower t ht) hi)

/-- A single bound for the undiscounted action, uniform over all
intervals and both input functions once C, D and the budget K are fixed. -/
theorem Gauge.bounded (g : Gauge D) (hC : 1 ≤ C)
    (diverges : ∀ M : ℝ, ∃ R ≥ 1, M < primitive D R) (K : ℝ) :
    ∃ R ≥ 1, ∀ {s b : ℝ} {Γ z : ℝ → ℝ}, s ≤ b →
      ContinuousOn Γ (Icc s b) → ContinuousOn z (Icc s b) →
      (∀ t ∈ Icc s b, 1 ≤ z t ∧ z t ≤ C * (1 + action Γ s t)) →
      discounted D Γ z s b ≤ K → action Γ s b < R := by
  obtain ⟨R, hR, big⟩ := diverges (primitive D C + C * K)
  refine ⟨R, hR, ?_⟩
  intro s b Γ z sb cΓ cz cap paid
  by_contra! large
  have hi : R ≤ C * (1 + action Γ s b) := by
    have pos := zero_le_one.trans (hR.trans large)
    exact (large.trans (le_add_of_nonneg_left zero_le_one)).trans
      (le_mul_of_one_le_left (add_nonneg zero_le_one pos) hC)
  apply big.not_ge
  exact (g.primitive_mono hR (hR.trans hi) hi).trans ((g.estimate hC sb cΓ cz cap).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left paid (zero_le_one.trans hC))))

/-- The retained contribution r may come from a changing selection.
Only the discounted cost of r and the upper bound q on the discounted
squared loss need to be integrable. -/
theorem Gauge.after_removal (g : Gauge D) (sb : s ≤ b)
    (cΓ : ContinuousOn Γ (Icc s b)) (cz : ContinuousOn z (Icc s b))
    (lo : ∀ t ∈ Icc s b, 1 ≤ z t) {r loss q : ℝ → ℝ}
    (paid : IntervalIntegrable (fun t => r t ^ 2 / D (z t)) volume s b)
    (iq : IntervalIntegrable q volume s b)
    (cover : ∀ t ∈ Icc s b, 0 ≤ Γ t ∧ Γ t ≤ r t + loss t)
    (cost : ∀ t ∈ Icc s b, loss t ^ 2 ≤ D (z t) * q t) :
    discounted D Γ z s b ≤ 2 * (discounted D r z s b + ∫ t in s..b, q t) := by
  unfold discounted
  rw [← intervalIntegral.integral_add paid iq, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on sb (g.integrable sb cΓ cz lo)
    ((paid.add iq).const_mul 2)
  intro t ht
  obtain ⟨nn, le⟩ := cover t ht
  have sq := pow_le_pow_left₀ nn le 2
  have pos := g.pos _ (lo t ht)
  apply (div_le_div_of_nonneg_right
    (show Γ t ^ 2 ≤ 2 * (r t ^ 2 + D (z t) * q t) by
      linarith only [sq, sq_nonneg (r t - loss t), cost t ht]) pos.le).trans
  rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ pos.ne']

end
end APulso.OutputGauge
