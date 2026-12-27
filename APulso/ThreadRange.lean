import APulso.ThreadTurns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! How to place one marker given a bound on the earlier displacement.
The estimates compare pairs of actual replays with exact speed data. -/

namespace APulso.Thread
open Nine Toromi.SuccessorProcedure Real Set
noncomputable section

/-- Shorter arc between two vertical positions at the same label and clock. -/
def circularGap (b c : ℝ → ℝ) (v w : ℝ → State) (q τ : ℝ) : ℝ :=
  |(wrapped b v q τ - wrapped c w q τ).toReal|

private theorem short_arc {x : ℝ} (hx : |x| ≤ π) : |(x : Angle).toReal| = |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact Angle.abs_toReal_coe_eq_self_iff.mpr ⟨h,hx⟩
  rw [abs_of_nonpos h] at hx ⊢
  simpa using (Angle.abs_toReal_coe_eq_self_iff.mpr ⟨neg_nonneg.mpr h,hx⟩)

/-- The smallest possible uniform factor for range [-M,M], with M positive. -/
def gain (M : ℝ) := max 1 (2*M/π)

/-- Put the whole possible displacement interval inside a semicircle. -/
def marker (M : ℝ) := arccos (1 / gain M)

theorem marker_spec (M : ℝ) :
    marker M ∈ Icc (-π/2) (3*π/2) ∧ cos (marker M) = 1 / gain M := by
  have one : 1 ≤ gain M := le_max_left _ _
  have pos : 0 < gain M := lt_of_lt_of_le zero_lt_one one
  refine ⟨⟨?_,?_⟩,cos_arccos ?_ ?_⟩
  · exact le_trans (by linarith [pi_pos]) (arccos_nonneg _)
  · exact le_trans (arccos_le_pi _) (by linarith [pi_pos])
  · exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity)
  · exact (div_le_iff₀ pos).mpr (by simpa using one)

variable {b c b' g k : ℝ → ℝ} {v w : ℝ → State} {T M τ : ℝ} {S : Set ℝ}

/-- Remove the known rise on the circle, take the principal angle, then
restore the scale. No second movie is needed for this reconstruction. -/
theorem recover_displacement (b : ℝ → ℝ) (v : ℝ → State)
    (hb : |Erase.displacement b (1/2)| ≤ M) (τ : ℝ) :
    gain M * (wrapped b v (marker M) τ -
      ((∫ u in (1/2:ℝ)..τ, rise v (marker M) u : ℝ) : Angle)).toReal =
      Erase.displacement b (1/2) := by
  have pos : 0 < gain M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have span : 2*M ≤ π * gain M := (div_le_iff₀' pi_pos).mp (le_max_right _ _)
  have half : |Erase.displacement b (1/2) / gain M| ≤ π/2 := by
    rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
    linarith
  rw [wrapped,← Angle.coe_sub,movie_height,add_sub_cancel_right,(marker_spec M).2,
    ← div_eq_mul_one_div,Angle.toReal_coe_eq_self_iff.mpr, mul_div_cancel₀ _ pos.ne']
  obtain ⟨lo,hi⟩ := abs_le.mp half
  constructor <;> linarith [pi_pos]

/-- At this label the distance of the readings gives the exact absolute
coefficient of the ambiguity, at any clock of the replay. -/
theorem Covers.calibrated (cover : Covers S)
    (hv : Transverse b g (1/2) T 4 v) (hw : Transverse c k (1/2) T 4 w)
    (seen : SameSpeeds S T v w)
    (hb : |Erase.displacement b (1/2)| ≤ M) (hc : |Erase.displacement c (1/2)| ≤ M)
    (hτ : τ ∈ Icc (1/2:ℝ) T) :
    |Erase.displacement b (1/2) - Erase.displacement c (1/2)| =
      gain M * circularGap b c v w (marker M) τ := by
  obtain ⟨hq,cosq⟩ := marker_spec M
  have pos : 0 < gain M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have span : 2*M ≤ π * gain M := (div_le_iff₀' pi_pos).mp (le_max_right _ _)
  rw [circularGap,wrapped,wrapped,← Angle.coe_sub,cover.height_gap hv hw seen hq hτ,
    cosq,← div_eq_mul_one_div,short_arc,abs_div,abs_of_pos pos,mul_div_cancel₀ _ pos.ne']
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
  exact (abs_sub _ _).trans ((add_le_add hb hc).trans (by linarith))

/-- Every frame attains the sharp bound at label zero. -/
theorem Covers.calibrated_max (cover : Covers S)
    (hv : Transverse b g (1/2) T 4 v) (hw : Transverse c k (1/2) T 4 w)
    (seen : SameSpeeds S T v w)
    (hb : |Erase.displacement b (1/2)| ≤ M) (hc : |Erase.displacement c (1/2)| ≤ M)
    (hτ : τ ∈ Icc (1/2:ℝ) T) {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) T) :
    IsGreatest ((fun r => |movie b v r t 2 - movie c w r t 2|) '' Icc (-π/2) (3*π/2))
      (gain M * circularGap b c v w (marker M) τ) := by
  have hz : (0:ℝ) ∈ Icc (-π/2) (3*π/2) := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  rw [← cover.calibrated hv hw seen hb hc hτ]
  constructor
  · exact ⟨0,hz,by simp only [cover.height_gap hv hw seen hz ht, cos_zero, mul_one]⟩
  rintro _ ⟨r,hr,rfl⟩
  simp only [cover.height_gap hv hw seen hr ht,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one r)

private theorem extremes {K : ℝ} (q : ℝ) (hM : 0 < M) (hK : 0 ≤ K)
    (h : 2*M ≤ K * |((2*M*cos q : ℝ) : Angle).toReal|) : gain M ≤ K := by
  have hd := Angle.abs_toReal_le_pi ((2*M*cos q : ℝ) : Angle)
  have hm : 0 < 2*M := by positivity
  have small : |((2*M*cos q : ℝ) : Angle).toReal| ≤ 2*M := by
    rcases le_total π (2*M) with bound | bound
    · exact hd.trans bound
    have le : |2*M*cos q| ≤ 2*M := by
      rw [abs_mul, abs_of_pos hm]
      exact mul_le_of_le_one_right hm.le (abs_cos_le_one _)
    rw [short_arc (le.trans bound)]
    exact le
  apply max_le
  · apply le_of_mul_le_mul_right _ hm
    rw [one_mul]
    exact h.trans (mul_le_mul_of_nonneg_left small hK)
  exact (div_le_iff₀ pi_pos).mpr (h.trans (mul_le_mul_of_nonneg_left hd hK))

/-- Two permitted prefixes, at opposite ends of the range, force the
lower bound simultaneously for every choice of label and clock. -/
theorem sharp_marker (db : ∀ t, HasDerivAt b (b' t) t) (cb : Continuous b')
    (hv : Transverse b (b'+b) (1/2) T 4 v) (hM : 0 < M) :
    ∃ a a' c c' : ℝ → ℝ,
      (∀ t, HasDerivAt a (a' t) t) ∧ Continuous a' ∧
      (∀ t, HasDerivAt c (c' t) t) ∧ Continuous c' ∧
      a 0 = c 0 ∧ (∀ t, 1/2 ≤ t → (a'+a) t = (c'+c) t) ∧
      Transverse a (a'+a) (1/2) T 4 v ∧ Transverse c (c'+c) (1/2) T 4 v ∧
      Erase.displacement a (1/2) = M ∧ Erase.displacement c (1/2) = -M ∧
      ∀ q τ, τ ∈ Icc (1/2:ℝ) T → ∀ K, 0 ≤ K →
        |movie a v 0 τ 2 - movie c v 0 τ 2| ≤ K * circularGap a c v v q τ →
        gain M ≤ K := by
  obtain ⟨a,a',da,ca,ia,_,fa,ma,va⟩ := shift_prefix db cb hv (M - Erase.displacement b (1/2))
  obtain ⟨c,c',dc,cc,ic,_,fc,mc,vc⟩ := shift_prefix db cb hv (-M - Erase.displacement b (1/2))
  have ha : Erase.displacement a (1/2) = M := ma.trans (add_sub_cancel _ _)
  have hc : Erase.displacement c (1/2) = -M := mc.trans (add_sub_cancel _ _)
  refine ⟨a,a',c,c',da,ca,dc,cc,ia.trans ic.symm,
    fun t ht => (fa t ht).2.2.trans (fc t ht).2.2.symm,va,vc,ha,hc,?_⟩
  have gap (r t : ℝ) : movie a v r t 2 - movie c v r t 2 = 2*M*cos r := by
    rw [movie_height,movie_height,ha,hc]
    ring
  intro q τ _ K hK h
  rw [gap,cos_zero,mul_one,abs_of_pos (by positivity : 0 < 2*M),
    circularGap,wrapped,wrapped,← Angle.coe_sub,gap] at h
  exact extremes q hM hK h

end
end APulso.Thread
