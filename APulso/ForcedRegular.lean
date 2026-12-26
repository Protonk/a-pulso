import Toromi.H5Translation

/-! Persistence on the H³ Picard interval for a mild equation with an
arbitrary uniformly H⁵ bounded free term. We use the spatial translations
and the recovery theorem from Toromi.H5Translation. -/

namespace APulso.Forced
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.MildState
open Toromi.TimeDuhamel Toromi.MildRestart Toromi.H5Translation
noncomputable section

variable {T B M : ℝ}

private def delta (j : Fin 3) (h : ℝ) (v : Path State T) := path j h v - v

private theorem delta_add (j : Fin 3) (h : ℝ) (v w : Path State T) :
    delta j h (v+w) = delta j h v + delta j h w := by
  have shift : path j h (v+w) = path j h v + path j h w :=
    ContinuousMap.ext fun t => (translate j h).map_add (v t) (w t)
  rw [delta, shift, add_sub_add_comm]
  rfl

private theorem delta_shift (j : Fin 3) (h : ℝ) (v : Path State T) :
    delta j h (path j h v) = path j h (delta j h v) :=
  ContinuousMap.ext fun t => ((translate j h).map_sub (translate j h (v t)) (v t)).symm

private theorem kernel_sub (s : ℝ) (a b c d : State) :
    kernel.eval s a b - kernel.eval s c d =
      kernel.eval s (a-c) b + kernel.eval s c (b-d) := by
  apply Subtype.ext
  change LocalH3.gainMap s (product a b).val - LocalH3.gainMap s (product c d).val =
    LocalH3.gainMap s (product (a-c) b).val + LocalH3.gainMap s (product c (b-d)).val
  rw [← map_sub, ← map_add, bounded_product.map_sub_left, bounded_product.map_sub_right]
  exact congrArg (LocalH3.gainMap s) (sub_add_sub_cancel _ _ _).symm

/-- An ordered product has one translated input in the first term
and one untranslated input in the second. -/
private theorem delta_product (hT : 0 ≤ T) (j : Fin 3) (h : ℝ) (v w : Path State T) :
    delta j h (integrate hT kernel v w) =
      integrate hT kernel (delta j h v) (path j h w) + integrate hT kernel v (delta j h w) := by
  rw [delta, path_product]
  apply ContinuousMap.ext
  intro t
  change (∫ z in (0:ℝ)..1, integrand hT kernel (path j h v) (path j h w) t z) -
    (∫ z in (0:ℝ)..1, integrand hT kernel v w t z) =
    (∫ z in (0:ℝ)..1, integrand hT kernel (delta j h v) (path j h w) t z) +
    (∫ z in (0:ℝ)..1, integrand hT kernel v (delta j h w) t z)
  rw [← intervalIntegral.integral_sub (integrable ..) (integrable ..),
    ← intervalIntegral.integral_add (integrable ..) (integrable ..)]
  apply intervalIntegral.integral_congr
  intro z _
  simp only [integrand, delta, ContinuousMap.sub_apply, ← smul_sub, ← smul_add, kernel_sub]

/-- The H⁵ bound pays for any multiplier bounded by C times |k|²
on the weighted H³ coefficients. -/
private theorem multiplier_bound (a b : State) (ha : regular 5 (raw a))
    {C : ℝ} (hc : 0 ≤ C)
    (modes : ∀ k, ‖(b : Hilbert) k‖ ≤ C * length k ^ 2 * ‖(a : Hilbert) k‖) :
    ‖b‖ ≤ C * sizeAt 5 (raw a) := by
  let A := pack 5 (raw a) ha
  have size : ‖A‖ = sizeAt 5 (raw a) := weighted_norm _ (fun _ => rfl)
  have rhs : ‖C • A‖ = C * sizeAt 5 (raw a) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, size]
  rw [← rhs]
  change ‖(b : Hilbert)‖ ≤ _
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro k
  apply (modes k).trans_eq
  change _ = ‖C • weighted 5 (raw a) k‖
  rw [← raw_modes a k, norm_weighted, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
    norm_weighted, profile, profile]
  ring

private theorem delta_bounds (v : Path State T) (hm : 0 ≤ M)
    (reg : ∀ t, regular 5 (raw (v t)) ∧ sizeAt 5 (raw (v t)) ≤ M) (j : Fin 3) (h : ℝ) :
    ‖delta j h v‖ ≤ |h| * M ∧ ‖delta j h (delta j h v)‖ ≤ h^2 * M := by
  constructor
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖difference j h (v t)‖ ≤ _
    apply le_trans _ (mul_le_mul_of_nonneg_left (reg t).2 (abs_nonneg h))
    apply multiplier_bound _ _ (reg t).1 (abs_nonneg h)
    intro k
    rw [difference_mode, norm_smul]
    have len : length k ≤ length k ^ 2 := by
      by_cases hk : k = 0
      · simp [hk, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      exact le_self_pow₀ (frequency_gap hk) (by decide)
    exact mul_le_mul_of_nonneg_right ((character_difference j h k).trans
      (mul_le_mul_of_nonneg_left len (abs_nonneg _))) (norm_nonneg _)
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖difference j h (difference j h (v t))‖ ≤ _
    apply le_trans _ (mul_le_mul_of_nonneg_left (reg t).2 (sq_nonneg h))
    apply multiplier_bound _ _ (reg t).1 (sq_nonneg h)
    intro k
    rw [difference_sq_mode, norm_smul, norm_pow]
    have sq := pow_le_pow_left₀ (norm_nonneg _) (character_difference j h k) 2
    rw [mul_pow, sq_abs] at sq
    exact mul_le_mul_of_nonneg_right sq (norm_nonneg _)

/-- The two terms linear in z have combined norm at most ‖z‖/2
on the same Picard interval used for the original mild equation. -/
private theorem absorb (hB : 0 ≤ B) {u v z f : Path State (LocalH3.time B)}
    (hu : ‖u‖ ≤ 2*(1+B)) (hv : ‖v‖ ≤ 2*(1+B))
    (eq : z = f + (integrate (LocalH3.time_pos hB).le kernel z v +
      integrate (LocalH3.time_pos hB).le kernel u z)) :
    ‖z‖ ≤ 2 * ‖f‖ := by
  let c := 64 * Real.sqrt (LocalH3.time B)
  have hc : 0 ≤ c := by unfold c; positivity
  let Q := integrate (LocalH3.time_pos hB).le kernel
  have lin : ‖Q z v + Q u z‖ ≤ 1/2 * ‖z‖ := by
    calc
      _ ≤ ‖Q z v‖ + ‖Q u z‖ := norm_add_le _ _
      _ ≤ c * ‖z‖ * ‖v‖ + c * ‖u‖ * ‖z‖ :=
        add_le_add (integrate_estimate ..) (integrate_estimate ..)
      _ ≤ c * ‖z‖ * (2*(1+B)) + c * (2*(1+B)) * ‖z‖ := by gcongr
      _ = c * (2*(1+B) + 2*(1+B)) * ‖z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (LocalH3.picard_budget hB).2 (norm_nonneg _)
  have est := (congrArg norm eq).le.trans (norm_add_le ..)
  linarith only [est, lin]

private theorem solution_delta (hB : 0 ≤ B) {v : Path State (LocalH3.time B)}
    (hm : 0 ≤ M) (reg : ∀ t, regular 5 (raw (v t)) ∧ sizeAt 5 (raw (v t)) ≤ M)
    {u : Path State (LocalH3.time B)} (hu : ‖u‖ ≤ 2*(1+B))
    (mild : u = v + integrate (LocalH3.time_pos hB).le kernel u u) (j : Fin 3) (h : ℝ) :
    ‖delta j h (delta j h u)‖ ≤
      h^2 * (2*M + 4 * (64 * Real.sqrt (LocalH3.time B)) * (2*M)^2) := by
  let c := 64 * Real.sqrt (LocalH3.time B)
  let Q := integrate (LocalH3.time_pos hB).le kernel
  let w := delta j h u
  let z := delta j h w
  let cross := Q w (path j h w)
  have first := congrArg (delta j h) mild
  rw [delta_add, delta_product] at first
  obtain ⟨base, second⟩ := delta_bounds v hm reg j h
  have small : ‖w‖ ≤ |h| * (2*M) := by
    have e := absorb hB hu ((path_bound ..).trans hu) first
    unfold w
    linarith only [e, base]
  have cross_bound : ‖cross‖ ≤ h^2 * (c * (2*M)^2) := by
    have hc : 0 ≤ c := by unfold c; positivity
    calc
      _ ≤ c * ‖w‖ * ‖path j h w‖ := integrate_estimate ..
      _ ≤ c * (|h| * (2*M)) * (|h| * (2*M)) := by
        gcongr
        exact (path_bound ..).trans small
      _ = _ := by rw [← sq_abs h]; ring
  have twice : z = (delta j h (delta j h v) + (cross + cross)) +
      (Q z (path j h (path j h u)) + Q u z) := by
    have e := congrArg (delta j h) first
    rw [delta_add, delta_add, delta_product, delta_product, delta_shift] at e
    apply e.trans
    unfold cross z w Q
    abel
  have bound := absorb hB hu ((path_bound ..).trans ((path_bound ..).trans hu)) twice
  have size := norm_add_le (delta j h (delta j h v)) (cross+cross)
  change ‖z‖ ≤ h^2 * (2*M + 4 * c * (2*M)^2)
  linarith only [bound, size, norm_add_le cross cross, cross_bound, second]

/-- The size of the free term enters the H⁵ estimate. The duration
of the interval depends only on the H³ Picard budget. -/
theorem persistence_bound (hB : 0 ≤ B) {v : Path State (LocalH3.time B)}
    (reg : ∀ t, regular 5 (raw (v t)) ∧ sizeAt 5 (raw (v t)) ≤ M)
    {u : Path State (LocalH3.time B)} (hu : ‖u‖ ≤ 2*(1+B))
    (mild : u = v + integrate (LocalH3.time_pos hB).le kernel u u) :
    ∀ t, regular 5 (raw (u t)) ∧ sizeAt 5 (raw (u t)) ≤
      3 * (2*M + 4 * (64 * Real.sqrt (LocalH3.time B)) * (2*M)^2) := by
  intro t
  have hm : 0 ≤ M := (Real.sqrt_nonneg _).trans (reg t).2
  apply recover (by positivity)
  intro j h
  exact ((delta j h (delta j h u)).norm_coe_le_norm t).trans
    (solution_delta hB hm reg hu mild j h)

/-- A uniformly H⁵ bounded free path propagates H⁵ regularity for
the entire mild solution on the H³ interval. -/
theorem persistence {B : ℝ} (hB : 0 ≤ B) {v : Path State (LocalH3.time B)} {M : ℝ}
    (reg : ∀ t, regular 5 (raw (v t)) ∧ sizeAt 5 (raw (v t)) ≤ M)
    {u : Path State (LocalH3.time B)} (hu : ‖u‖ ≤ 2*(1+B))
    (mild : u = v + integrate (LocalH3.time_pos hB).le kernel u u) :
    ∀ t, regular 5 (raw (u t)) :=
  fun t => (persistence_bound hB reg hu mild t).1

end
end APulso.Forced
