import APulso.NineRecord
import APulso.ReturnProfile
import APulso.RowLinearity

/-! All signed combinations of the two profiles keep a quiet prefix,
a vanishing total impulse on the replay interval, and a zero direct
response at the horizon. Small coefficients satisfy a common budget. -/

namespace APulso.Nine
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set MeasureTheory DrivenRows
noncomputable section

def mixedPulse (p q : ℝ) := mix p q (returnPulse 1) (returnPulse' 1)
def mixedPulse' (p q : ℝ) := mix p q (returnPulse' 1) (returnPulse'' 1)

theorem mixedPulse_deriv (p q t : ℝ) : HasDerivAt (mixedPulse p q) (mixedPulse' p q t) t :=
  ((returnPulse_deriv 1 t).const_mul p).add ((returnPulse'_deriv 1 t).const_mul q)

theorem mixedPulse_cont (p q : ℝ) : Continuous (mixedPulse' p q) :=
  ((returnPulse_cont 1).const_mul p).add ((returnPulse'_cont 1).const_mul q)

private theorem pulse_continuous : Continuous (returnPulse 1) :=
  continuous_iff_continuousAt.mpr fun t => (returnPulse_deriv 1 t).continuousAt

theorem mixedPulse_force (p q t : ℝ) : (mixedPulse' p q + mixedPulse p q) t =
    p * (returnPulse' 1 + returnPulse 1) t + q * (returnPulse'' 1 + returnPulse' 1) t := by
  simp only [mixedPulse, mixedPulse', mix, Pi.add_apply]
  ring

theorem mixedPulse_prefix (p q : ℝ) {t : ℝ} (ht : t ≤ 1/2) :
    mixedPulse p q t = 0 ∧ (mixedPulse' p q + mixedPulse p q) t = 0 := by
  rw [mixedPulse_force, (returnPulse_prefix 1 ht).2, (returnPulse'_prefix 1 ht).2]
  simp [mixedPulse, mix, (returnPulse_prefix 1 ht).1, (returnPulse'_prefix 1 ht).1]

theorem mixedPulse_end (p q : ℝ) :
    mixedPulse p q 1 = 0 ∧ (mixedPulse' p q + mixedPulse p q) 1 = 0 := by
  rw [mixedPulse_force, (returnPulse_end 1).2, (returnPulse'_end 1).2]
  simp [mixedPulse, mix, (returnPulse_end 1).1, (returnPulse'_end 1).1]

theorem mixedPulse_impulse (p q : ℝ) : (∫ t in (1/2:ℝ)..1, (mixedPulse' p q + mixedPulse p q) t) = 0 := by
  have f := (returnPulse_cont 1).add pulse_continuous
  have g := (returnPulse'_cont 1).add (returnPulse_cont 1)
  simp only [mixedPulse_force]
  rw [intervalIntegral.integral_add ((f.const_mul p).intervalIntegrable _ _)
      ((g.const_mul q).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, returnPulse_impulse, returnPulse'_impulse]
  ring

theorem response_mix {a b : ℝ → ℝ} (ca : Continuous a) (cb : Continuous b)
    (p q s t : ℝ) :
    response 2 s t (input (mix p q a b) s) =
      p * response 2 s t (input a s) + q * response 2 s t (input b s) := by
  have c (k : ℝ) {d : ℝ → ℝ} (h : Continuous d) :
      Continuous (fun x => k * (Real.exp (2*(x-t)) * input d s x)) := by
    unfold input
    fun_prop
  rw [response, response, response, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((c p ca).intervalIntegrable _ _) ((c q cb).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp [input, mix]
  ring

theorem mixedPulse_cancel (p q : ℝ) :
    response 2 (1/2) 1 (input (mixedPulse p q) (1/2)) = 0 := by
  rw [mixedPulse, response_mix pulse_continuous (returnPulse_cont 1), returnPulse_cancel,
    returnPulse'_cancel, mul_zero, mul_zero, add_zero]

/-- The direct signal of a nontrivial combination does occur before
its terminal cancellation. -/
theorem mixedPulse_present {p q : ℝ} (live : p ≠ 0 ∨ q ≠ 0) :
    ∃ t ∈ Ioo (1/2:ℝ) 1, response 2 (1/2) t (input (mixedPulse p q) (1/2)) ≠ 0 := by
  by_cases hq : q = 0
  · have hp := live.resolve_right (not_not.mpr hq)
    by_contra! h
    have vanish : (∫ t in (1/2:ℝ)..1, response 2 (1/2) t
        (input (returnPulse 1) (1/2))) = 0 := by
      apply Eq.trans (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) _)
      · simp
      rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
      intro t ht
      rcases ht.1.eq_or_lt with rfl|hs
      · simp [response]
      rcases ht.2.eq_or_lt with rfl|ht
      · exact returnPulse_cancel 1
      have e := h t ⟨hs,ht⟩
      rw [mixedPulse, response_mix pulse_continuous (returnPulse_cont 1), hq, zero_mul, add_zero] at e
      exact (mul_eq_zero.mp e).resolve_left hp
    exact (returnPulse_pos zero_lt_one).ne' vanish
  · refine ⟨3/4,by norm_num,?_⟩
    rw [mixedPulse, response_mix pulse_continuous (returnPulse_cont 1), returnPulse_mid, mul_zero,
      zero_add]
    exact mul_ne_zero hq (returnPulse'_mid zero_lt_one).ne

/-- The signed impulse vanishes in every Fourier row. -/
theorem mixedPulse_rows (m : Wave.Mode) (p q : ℝ) (k : Lattice) :
    (∫ t in (1/2:ℝ)..1, (Wave.cosine m ((mixedPulse' p q + mixedPulse p q) t)).val k) = 0 := by
  simp only [Wave.cosine_scaled m ((mixedPulse' p q + mixedPulse p q) _), Pi.smul_apply]
  rw [intervalIntegral.integral_smul_const, mixedPulse_impulse, zero_smul]

theorem mixedPulse_record (p q : ℝ) :
    record (ux (mixedPulse p q)) (ux (mixedPulse' p q + mixedPulse p q)) =
      record (uy (mixedPulse p q)) (uy (mixedPulse' p q + mixedPulse p q)) := by
  have equal_zero {a : ℝ → ℝ} {t : ℝ} (h : a t = 0) : ux a t = uy a t :=
    Subtype.ext ((rest h).1.trans (rest h).2.symm)
  unfold record
  congr 1
  · funext t
    have h := mixedPulse_prefix p q t.property.2
    exact Prod.ext (equal_zero h.1) (equal_zero h.2)
  · exact Prod.ext (equal_zero (mixedPulse_end p q).1) (equal_zero (mixedPulse_end p q).2)
  · funext k
    exact (mixedPulse_rows xMode p q k).trans (mixedPulse_rows yMode p q k).symm
  · funext t
    simp only [ux, uy, Wave.cosine_size, xLength, yLength, xNorm, yNorm]
  · funext t
    exact same_action _ 0 t
  · funext t
    exact same_G _ _

/-- Small mixtures of two fixed continuous forces and a small kick
from rest fit under one strict budget. -/
theorem mix_budget {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q ε : ℝ, |p| ≤ δ → |q| ≤ δ → |ε| ≤ δ →
      3 * ((∫ t in (0:ℝ)..1, |mix p q f g t|) + |ε|) < 1 := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    (cf.abs.add cg.abs).continuousOn
  let δ := 1/(4*(|M|+1))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro p q ε hp hq he
  have cfq : Continuous (mix p q f g) := (cf.const_mul p).add (cg.const_mul q)
  have cap : (∫ t in (0:ℝ)..1, |mix p q f g t|) ≤ δ * |M| := by
    calc
      _ ≤ ∫ _ in (0:ℝ)..1, δ * |M| := by
        apply intervalIntegral.integral_mono_on zero_le_one (cfq.abs.intervalIntegrable _ _)
          intervalIntegrable_const
        intro t ht
        have b : |f t| + |g t| ≤ M := hM (mem_image_of_mem _ ht)
        apply (abs_add_le (p * f t) (q * g t)).trans
        rw [abs_mul, abs_mul]
        apply (add_le_add (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hq (abs_nonneg _))).trans
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (b.trans (le_abs_self _)) hd.le
      _ = _ := by simp
  have eq : δ * |M| + δ = 1/4 := by
    unfold δ
    field_simp
  linarith only [cap, he, eq]

theorem mixedPulse_budget :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q ε : ℝ, |p| ≤ δ → |q| ≤ δ → |ε| ≤ δ →
      3 * ((∫ t in (0:ℝ)..1, |(mixedPulse' p q + mixedPulse p q) t|) + |ε|) < 1 := by
  have f := (returnPulse_cont 1).add pulse_continuous
  have g := (returnPulse'_cont 1).add (returnPulse_cont 1)
  simpa only [mixedPulse_force, mix] using mix_budget f g

end
end APulso.Nine
