import Water.Wall

/-!
# Detecting the present part of a discharge

S is the sealed elevation above the crest, J the drop already due
to the past and a q the present drop. The wall sees S − J − a q.
Taking a = 1/c gives the characteristic law. Taking a = 0 tests a
response made entirely of past contributions. All limits are from
the right at the first opening.
-/

namespace Water.WallOpening
open Real Filter Topology
noncomputable section

def coefficient (g : ℝ) := 2/3 * √(2*g/3)

theorem coefficient_pos {g : ℝ} (hg : 0 < g) : 0 < coefficient g := by
  unfold coefficient
  positivity

/-- The real square root vanishes on nonpositive input. -/
def release (K x : ℝ) := K * (√x)^3

theorem law_eq {g : ℝ} (hg : 0 < g) (h η : ℝ) :
    Wall.law g h η = release (coefficient g) (η-h) := by
  rcases le_total η h with dry | wet
  · rw [Wall.law_dry g dry, release, sqrt_eq_zero_of_nonpos (sub_nonpos.mpr dry)]
    ring
  rw [Wall.law, Wall.outfall, max_eq_left (sub_nonneg.mpr wet),
    show 2*g*(η-h)/3 = 2*g/3 * (η-h) by ring, sqrt_mul (by positivity),
    release, coefficient, pow_succ, sq_sqrt (sub_nonneg.mpr wet)]
  ring

variable {K a S J q t : ℝ}

/-- Here S is the sealed excess, so h+S is the sealed elevation. -/
theorem wall_iff {g c : ℝ} (hg : 0 < g) (hc : 0 < c) (h S J q : ℝ) :
    q = Wall.law g h (Wall.level c (c*(h+S-J)) q) ↔
    q = release (coefficient g) (S-J-(1/c)*q) := by
  rw [law_eq hg, Wall.level, sub_div, mul_div_cancel_left₀ _ hc.ne']
  rw [show h+S-J-q/c-h = S-J-(1/c)*q by ring]

theorem recover (hK : 0 < K) {x : ℝ} (hx : 0 < x) :
    (release K x / K) ^ (2/3 : ℝ) = x := by
  rw [release, mul_div_cancel_left₀ _ hK.ne',
    ← rpow_natCast_mul (sqrt_nonneg _), show ((3:ℕ) : ℝ) * (2/3) = ↑(2:ℕ) by norm_num,
    rpow_natCast, sq_sqrt hx.le]

/-- The measured quotient on the wet branch. Tracking the drop as a
sum avoids subtracting two nearly equal elevations at small times. -/
theorem diagnostic (hK : 0 < K) (wet : 0 < S-J-a*q) (sol : q = release K (S-J-a*q)) :
    (S - (q/K)^(2/3 : ℝ)) / q = a + J/q := by
  have pos : 0 < q := sol.symm ▸ (by unfold release; positivity : 0 < release K (S-J-a*q))
  have eq := recover hK wet
  rw [← sol] at eq
  rw [eq]
  field_simp
  ring

private theorem normalize (K : ℝ) (ht : 0 < t) (x : ℝ) :
    release K x / (t * √t) = release K (x/t) := by
  rcases le_total x 0 with hx | hx
  · rw [release, release, sqrt_eq_zero_of_nonpos hx,
      sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx ht.le)]
    simp
  rw [release, release, sqrt_div hx, div_pow, show (√t)^3 = t * √t by
    rw [pow_succ, sq_sqrt ht.le], mul_div_assoc]

/-- Divided difference of the cube in the two square roots. -/
def secant (x y : ℝ) := (x^2 + x*y + y^2)/(x+y)

private theorem factor {x y : ℝ} (h : 0 < x+y) :
    x^3-y^3 = secant x y * (x^2-y^2) := by
  unfold secant
  field_simp
  ring

/-- An exact way to evaluate the discharge difference divided by t².
The right side uses the two normalized levels and the recorded drop. -/
theorem contrast (ht : 0 < t) (hS : 0 < S) (wet : 0 < S-J-a*q)
    (sol : q = release K (S-J-a*q)) :
    (release K S - q) / t^2 =
      K * secant (√(S/t)) (√((S-J-a*q)/t)) *
        (J/(t * √t) + a * (q/(t * √t))) := by
  have hq : q / (t * √t) = release K ((S-J-a*q)/t) :=
    (congrArg (fun z => z / (t * √t)) sol).trans (normalize K ht _)
  calc
    _ = (release K S / (t * √t) - q / (t * √t)) / √t := by
      rw [← sub_div, div_div, mul_assoc, ← sq, sq_sqrt ht.le, sq]
    _ = _ := by
      conv_lhs => rw [hq]
      rw [normalize K ht, release, release, ← mul_sub,
        factor (by positivity), sq_sqrt (by positivity), sq_sqrt (by positivity)]
      ring

section Limits

/-- No differentiability on an interval is needed. J can be signed.
Only an asymptotic bound relative to the leading discharge is used. -/
structure Launch (K a α : ℝ) (S J q : ℝ → ℝ) : Prop where
  coefficient : 0 < K
  direct : 0 ≤ a
  rising : 0 < α
  sealed : Tendsto (fun t => S t / t) (𝓝[>] 0) (𝓝 α)
  negligible : Tendsto (fun t => J t / (t * √t)) (𝓝[>] 0) (𝓝 0)
  solution : ∀ᶠ t in 𝓝[>] (0:ℝ), q t = release K (S t - J t - a*q t)

variable {α : ℝ} {S J q : ℝ → ℝ}

private theorem root_zero : Tendsto (fun t => √t) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [id_eq, sqrt_zero] using ht.sqrt

private theorem positive_time : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := eventually_mem_nhdsWithin

private theorem unscale (f : ℝ → ℝ) {L : ℝ}
    (h : Tendsto (fun t => f t / (t * √t)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 0) := by
  have lim := h.mul root_zero
  rw [mul_zero] at lim
  apply lim.congr'
  filter_upwards [positive_time] with t ht
  field_simp

private theorem scaled {f : ℝ → ℝ} (K : ℝ)
    (h : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 α)) :
    Tendsto (fun t => release K (f t) / (t * √t)) (𝓝[>] 0) (𝓝 (release K α)) :=
  ((h.sqrt.pow 3).const_mul K).congr' (positive_time.mono fun _ ht => (normalize K ht _).symm)

/-- The corrected level still has the same initial slope. -/
theorem Launch.level (L : Launch K a α S J q) :
    Tendsto (fun t => (S t - J t - a*q t) / t) (𝓝[>] 0) (𝓝 α) := by
  have head : Tendsto (fun t => (S t - J t) / t) (𝓝[>] 0) (𝓝 α) := by
    simpa only [sub_zero, ← sub_div] using L.sealed.sub (unscale J L.negligible)
  have cap := unscale _ (scaled K head)
  have small : Tendsto (fun t => q t / t) (𝓝[>] 0) (𝓝 0) := by
    have Kpos := L.coefficient
    have apos := L.direct
    have bound : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ q t ∧ q t ≤ release K (S t - J t) := by
      filter_upwards [L.solution] with t ht
      have hq : 0 ≤ q t := by rw [ht, release]; positivity
      exact ⟨hq, ht.le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt
          (sub_le_self _ (mul_nonneg apos hq))) _) Kpos.le)⟩
    exact tendsto_const_nhds.squeeze' cap
      ((positive_time.and bound).mono fun _ h => div_nonneg h.2.1 h.1.le)
      ((positive_time.and bound).mono fun _ h => div_le_div_of_nonneg_right h.2.2 h.1.le)
  simpa only [mul_zero, sub_zero, ← mul_div_assoc, ← sub_div] using head.sub (small.const_mul a)

theorem Launch.wet (L : Launch K a α S J q) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < S t ∧ 0 < S t - J t - a*q t := by
  filter_upwards [positive_time, L.sealed.eventually (eventually_gt_nhds L.rising),
    L.level.eventually (eventually_gt_nhds L.rising)] with t ht hS hw
  exact ⟨(div_pos_iff_of_pos_right ht).mp hS, (div_pos_iff_of_pos_right ht).mp hw⟩

theorem Launch.leading (L : Launch K a α S J q) :
    Tendsto (fun t => q t / (t * √t)) (𝓝[>] 0) (𝓝 (release K α)) := by
  apply (scaled K (f := fun t => S t - J t - a*q t) L.level).congr'
  exact L.solution.mono fun _ h => congrArg (fun w => w / _) h.symm

/-- The diagnostic recovers a as the crest is crossed, including a=0
for a history-only rule. No quotient is taken at the opening itself. -/
theorem Launch.diagnostic_limit (L : Launch K a α S J q) :
    Tendsto (fun t => (S t - (q t / K) ^ (2/3 : ℝ)) / q t) (𝓝[>] 0) (𝓝 a) := by
  have hK := L.coefficient
  have hα := L.rising
  have pos : 0 < release K α := by unfold release; positivity
  have lim := (L.negligible.div L.leading pos.ne').const_add a
  rw [zero_div, add_zero] at lim
  apply lim.congr'
  filter_upwards [positive_time, L.wet, L.solution] with t ht hw hs
  rw [diagnostic hK hw.2 hs, Pi.div_apply, div_div_div_cancel_right₀ (by positivity)]

private theorem constant (K a x : ℝ) (hx : 0 < x) :
    K * secant x x * (0 + a * (K*x^3)) = 3*a*K^2*(x^2)^2/2 := by
  unfold secant
  field_simp
  ring

private theorem Launch.quotient (L : Launch K a α S J q) :
    Tendsto (fun t => secant (√(S t / t)) (√((S t - J t - a*q t)/t)))
      (𝓝[>] 0) (𝓝 (secant (√α) (√α))) := by
  have x := L.sealed.sqrt
  have y := L.level.sqrt
  have pos : 0 < √α := sqrt_pos.mpr L.rising
  exact (((x.pow 2).add (x.mul y)).add (y.pow 2)).div
    (x.add y) (add_pos pos pos).ne'

/-- Compare at the actual sealed head. Only its first-order behavior
enters this limit. -/
theorem Launch.contrast_limit (L : Launch K a α S J q) :
    Tendsto (fun t => (release K (S t) - q t) / t^2) (𝓝[>] 0) (𝓝 (3*a*K^2*α^2/2)) := by
  have pos : 0 < √α := sqrt_pos.mpr L.rising
  have lim := (L.quotient.const_mul K).mul (L.negligible.add (L.leading.const_mul a))
  have value := constant K a _ pos
  rw [sq_sqrt L.rising.le] at value
  rw [← value]
  apply lim.congr'
  filter_upwards [positive_time, L.wet, L.solution] with t ht hw hs
  exact (contrast ht hw.1 hw.2 hs).symm

/-- Comparing with the tangent instead requires the deviation of S
from αt to be negligible at scale t√t. -/
theorem Launch.quadratic (L : Launch K a α S J q)
    (order : Tendsto (fun t => (S t - α*t) / (t * √t)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => (release K (α*t) - q t) / t^2) (𝓝[>] 0) (𝓝 (3*a*K^2*α^2/2)) := by
  have shifted : Launch K a α (fun t => α*t) (fun t => J t - (S t - α*t)) q := by
    refine ⟨L.coefficient, L.direct, L.rising, ?_, ?_, ?_⟩
    · exact tendsto_const_nhds.congr' (positive_time.mono fun _ ht =>
        (mul_div_cancel_right₀ _ ht.ne').symm)
    · simpa only [sub_zero, ← sub_div] using L.negligible.sub order
    · filter_upwards [L.solution] with t hs
      rw [show α*t - (J t - (S t - α*t)) = S t - J t by ring]
      exact hs
  exact shifted.contrast_limit

/-- If the leading coefficient of the past drop is supplied, the
diagnostic also reads it at the next order. The factor 2/5 corresponds
to averaging a t√t launch against a density initially equal to p. -/
theorem Launch.diagnostic_rate (L : Launch K a α S J q) {p : ℝ}
    (past : Tendsto (fun t => J t / t / (t * √t)) (𝓝[>] 0) (𝓝 (2/5*p*release K α))) :
    Tendsto (fun t => ((S t - (q t / K) ^ (2/3 : ℝ)) / q t - a) / t)
      (𝓝[>] 0) (𝓝 (2/5*p)) := by
  have hK := L.coefficient
  have hα := L.rising
  have pos : 0 < release K α := by unfold release; positivity
  have lim := past.div L.leading pos.ne'
  rw [mul_div_cancel_right₀ _ pos.ne'] at lim
  apply lim.congr'
  filter_upwards [positive_time, L.wet, L.solution] with t ht hw hs
  rw [diagnostic hK hw.2 hs, add_sub_cancel_left, Pi.div_apply,
    div_div_div_cancel_right₀ (by positivity), div_right_comm]

/-- With only past drop, the discharge change is cubic under the
same hypothesis on its first coefficient. -/
theorem Launch.cubic (L : Launch K 0 α S J q) {p : ℝ}
    (past : Tendsto (fun t => J t / t / (t * √t)) (𝓝[>] 0) (𝓝 (2/5*p*release K α))) :
    Tendsto (fun t => (release K (S t) - q t) / t^3) (𝓝[>] 0) (𝓝 (3/5*p*K^2*α^2)) := by
  have value := constant K (2/5*p) _ (sqrt_pos.mpr L.rising)
  rw [sq_sqrt L.rising.le, zero_add] at value
  have lim := (L.quotient.const_mul K).mul past
  rw [show 3/5*p*K^2*α^2 = 3*(2/5*p)*K^2*α^2/2 by ring, ← value]
  apply lim.congr'
  filter_upwards [positive_time, L.wet, L.solution] with t ht hw hs
  rw [show t^3 = t^2*t by ring, ← div_div _ (t^2) t, contrast ht hw.1 hw.2 hs]
  ring

end Limits
end
end Water.WallOpening
