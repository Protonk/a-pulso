import APulso.RelayActual
import APulso.RelayPositive
import APulso.RelayOpen

/-! The passage from a large integral in (50) to a finite set in (57).
The critical excess here is evaluated on the actual capped rows. Only
the existence of a sufficiently large prefix integral is an input. -/

namespace APulso.RelaySurplus
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

open RelayRoots RelayMarks RelayLate RelayMotion

variable {s b t H θ η M D γ β : ℝ} {d : ℕ} {a : State} {u v g : ℝ → State}

def rows (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (t : ℝ) : Set Lattice :=
  {k | k ∈ marked u s θ η M d t ∧
    Passing u η M (marked u s θ η M d) (fun _ => ∅) k t t}

def production (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (t : ℝ) :=
  ∑' k, (rows u s θ η M d t).indicator (SupplyRoots.production (u t)) k

/-- The integrand of (50), with the adjustable fraction of §1.33.8. -/
def critical (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (β t : ℝ) :=
  max (production u s θ η M d t - β * Z (u t)) 0 / (1 + X (u t))

def Surplus (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (γ D t : ℝ) : Prop :=
  ∃ R : Finset Lattice, (∀ k ∈ R, k ∈ rows u s θ η M d t) ∧
    γ * Z (u t) + loss D (u t) < ∑ k ∈ R, SupplyRoots.production (u t) k

theorem of_strict (hd : 0 ≤ D)
    (big : γ * Z (u t) + loss D (u t) < production u s θ η M d t) :
    Surplus u s θ η M d γ D t := by
  have nz (k : Lattice) (h : k ∈ rows u s θ η M d t) : k ≠ 0 := by
    have pos := occupied h.1
    rintro rfl
    simp [(u t).property.1.1] at pos
  obtain ⟨R,hR,hit,_⟩ := witness (u t) hd _ nz big
  exact ⟨R,hR,hit⟩

theorem if_missing (hd : 0 ≤ D) (gap : γ < β)
    (no : ¬Surplus u s θ η M d γ D t) :
    critical u s θ η M d β t ≤ D / (β-γ) * rate u (fun _ => 1) t := by
  have low := le_of_not_gt (fun h => no (of_strict hd h))
  have h := excess_div (production u s θ η M d t) gap hd (X_nn (u t)) (Z_nn (u t))
    (energy_nn (u t)) (show 0 ≤ Brocot.slopeSize (u t) from sq_nonneg _)
  have le : production u s θ η M d t - γ * Z (u t) -
      threshold D (X (u t)) (Z (u t)) (energy (u t)) (Brocot.slopeSize (u t)) ≤ 0 := by
    unfold loss at low
    linarith only [low]
  rw [max_eq_right le, zero_div, zero_add] at h
  exact h.trans_eq (by unfold rate; ring)

/-- The witness is strictly interior. The endpoints of the receipt
integral can neither supply it nor spoil it. -/
theorem date (sb : s ≤ b) (hd : 0 ≤ D) (gap : γ < β)
    (ia : IntervalIntegrable (rate u (fun _ => 1)) volume s b)
    (big : D / (β-γ) * bill u (fun _ => 1) s b <
      ∫ t in s..b, critical u s θ η M d β t) :
    ∃ t ∈ Ioo s b, Surplus u s θ η M d γ D t := by
  have pos := sub_pos.mpr gap
  have ic : IntervalIntegrable (critical u s θ η M d β) volume s b := by
    by_contra no
    rw [intervalIntegral.integral_undef no] at big
    exact (mul_nonneg (div_nonneg hd pos.le) (bill_nn u sb (fun _ _ => zero_le_one))).not_gt big
  by_contra! none
  have h := intervalIntegral.integral_mono_on_of_le_Ioo sb ic (ia.const_mul (D/(β-γ)))
    fun t ht => if_missing hd gap (none t ht)
  rw [intervalIntegral.integral_const_mul] at h
  exact big.not_ge h

/-- The unbounded integral in §1.33.8, after starting at s. Every
witness extends the same initial data and the same prescribed force. -/
def Unbounded (a : State) (g : ℝ → State) (b H s θ η M : ℝ) (d : ℕ) (β : ℝ) : Prop :=
  ∀ B : ℝ, ∃ t u, Prefix a g b H t u ∧ s ≤ t ∧ B < ∫ r in s..t, critical u s θ η M d β r

/-- (57) on the actual motion from the adjustable form of (50). -/
theorem Unbounded.obtain_date (h : Unbounded a g b H s θ η M d β) (bs : b ≤ s)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc b H))
    (hd : 0 ≤ D) (gap : γ < β) :
    ∃ e u, Prefix a g b H e u ∧ ∃ t ∈ Ioo s e, Surplus u s θ η M d γ D t := by
  have B := RelayLate.constant a cg zero_le_one
  obtain ⟨C,cap⟩ := B.bounded
  obtain ⟨e,u,p,se,big⟩ := h (D / (β-γ) * C)
  have small : bill u (fun _ => 1) s e ≤ C := by
    refine le_trans ?_ (cap _ _ p)
    exact intervalIntegral.integral_mono_interval bs se le_rfl
      (Eventually.of_forall fun _ => rate_nn u zero_le_one) (B.integrable _ _ p)
  exact ⟨e,u,p,date se hd gap (B.tail_integrable p bs se)
    ((mul_le_mul_of_nonneg_left small (div_nonneg hd (sub_pos.mpr gap).le)).trans_lt big)⟩

/-- Compare (57) with the actual production bound in §1.33.15. -/
theorem ratio (h : Surplus u s θ η M d γ D t) (hg : 0 ≤ γ) (hd : 0 < D) :
    energy (u t) * Brocot.slopeSize (u t) / Z (u t) < 78 / D := by
  obtain ⟨R,_,big⟩ := h
  have prod := RelayInputs.production_sq (u t) R
  have hx := X_nn (u t)
  have hz := Z_nn (u t)
  have he := energy_nn (u t)
  have hy : 0 ≤ Brocot.slopeSize (u t) := sq_nonneg _
  have cut := (le_add_of_nonneg_left (mul_nonneg hg hz)).trans_lt big
  unfold loss threshold at cut
  have gap := (pow_lt_pow_left₀ cut (by positivity) (by decide : (2 : ℕ) ≠ 0)).trans_le prod
  rw [mul_pow, Real.sq_sqrt (by positivity)] at gap
  have pos := (by positivity : 0 ≤ 2 ^ 2 * (Z (u t) * energy (u t) * Brocot.slopeSize (u t) *
    D * (1+X (u t)))).trans_lt gap
  have z : 0 < Z (u t) := by
    by_contra! bad
    rw [le_antisymm bad hz, mul_zero, zero_mul] at pos
    exact lt_irrefl _ pos
  have y : 0 < Brocot.slopeSize (u t) := by
    by_contra! bad
    simp [le_antisymm bad hy] at pos
  by_cases low : energy (u t) = 0
  · rw [low, zero_mul, zero_div]
    positivity
  exact RelayReuse.ratio (X := X (u t)) (he.lt_of_ne (Ne.symm low)) y z hd (by
    have ys := (Brocot.squares (u t) 1 (by decide)).pow 2
    have xs := (X_sum (u t)).mul_const (Z (u t))
    refine le_of_tendsto_of_tendsto ys xs (Eventually.of_forall fun S => ?_)
    simpa only [profile, pow_one] using RelayInputs.interpolate (u t) S)
    (by norm_num at gap; exact gap)

/-- Absolute contribution from the selected orders, over all outputs. -/
def selected (x : State) (S : Lattice → Set Lattice) (k : Lattice) :=
  length k * ‖x.val k‖ * RelaySource.d x S k

theorem selected_bound (x : State) {S : Lattice → Set Lattice} {U : ℝ}
    (hu : 0 ≤ U) (sel : RelaySource.Admissible S U) :
    Summable (selected x S) ∧
    (∑' k, selected x S k) ^ 2 ≤ Z x * (36 * U * energy x * Brocot.slopeSize x) := by
  have nn : 0 ≤ selected x S :=
    fun _ => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (RelaySource.d_nonneg _ _ _)
  have bound (R : Finset Lattice) :
      (∑ k ∈ R, selected x S k)^2 ≤ Z x * (36 * U * energy x * Brocot.slopeSize x) := by
    have z := ((Z_sum x).summable.sum_le_tsum R
      (fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _))).trans_eq
      (Z_sum x).tsum_eq
    refine le_trans ?_ (mul_le_mul z (RelaySource.source_cost x S hu sel R)
      (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _)) (Z_nn _))
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
    · exact fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _)
    · intro k _
      unfold selected
      by_cases h : length k = 0
      · simp [h]
      exact le_of_eq (by field_simp; unfold length; ring)
  have hs := summable_of_sum_le nn (fun R => Real.le_sqrt_of_sq_le (bound R))
  exact ⟨hs,le_of_tendsto (hs.hasSum.pow 2) (Eventually.of_forall bound)⟩

theorem Z_pos (h : Surplus u s θ η M d γ D t) : 0 < Z (u t) := by
  obtain ⟨R,_,big⟩ := h
  by_contra! low
  have z := le_antisymm low (Z_nn _)
  have h' := RelayInputs.production_sq (u t) R
  simp only [loss, threshold, z, zero_mul, mul_zero, Real.sqrt_zero, add_zero] at big
  rw [z, mul_zero, zero_mul] at h'
  exact (sq_pos_of_pos big).not_ge h'

/-- The smallness test covers all selections at once, including
selections outside the chosen finite set of outputs. -/
theorem sparse {x : State} {U ε : ℝ} (hu : 0 ≤ U) (he : 0 < ε)
    (gap : 36 * U * energy x * Brocot.slopeSize x < ε^2 * Z x)
    {S : Lattice → Set Lattice} (sel : RelaySource.Admissible S U) :
    (∑' k, selected x S k) < ε * Z x := by
  have nn : 0 ≤ Brocot.slopeSize x := sq_nonneg _
  have h := energy_nn x
  have z := pos_of_mul_pos_right ((by positivity : 0 ≤ 36 * U * energy x *
    Brocot.slopeSize x).trans_lt gap) (sq_nonneg _)
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos he z).le
  exact (selected_bound x hu sel).2.trans_lt
    ((mul_lt_mul_of_pos_left gap z).trans_eq (by ring))

theorem small_at_date (h : Surplus u s θ η M d γ D t) (hg : 0 ≤ γ)
    (hd : 0 < D) {U ε : ℝ} (hu : 0 ≤ U) (size : 36 * U * (78/D) < ε^2) :
    36 * U * energy (u t) * Brocot.slopeSize (u t) < ε^2 * Z (u t) := by
  have z := Z_pos h
  have h1 := (mul_le_mul_of_nonneg_left (ratio h hg hd).le
    (show 0 ≤ 36 * U by positivity)).trans_lt size
  rw [← mul_div_assoc, div_lt_iff₀ z] at h1
  exact (mul_assoc _ _ _).trans_lt h1

end
end APulso.RelaySurplus
