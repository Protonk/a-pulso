import APulso.EraseReturn
import APulso.DampedStep
import APulso.ForcedValue

/-! Move a smooth pulse earlier. In the unit-frequency vertical shear of
§1.9, compare two particles released from the origin at time zero.
`compare` gives a bound at every common date. Once both pulses are over,
`lead_after` gives the exact difference of heights on the cover. -/

namespace APulso.Workshop
open Toromi Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.Lifetime
open Set Real DrivenRows Filter
open Nine (ux x_arc xLength xNorm)
open scoped ContDiff Topology
noncomputable section

structure Pulse where
  b : ℝ → ℝ
  smooth : ContDiff ℝ ∞ b
  bounds : ∀ s, b s ∈ Icc (0:ℝ) 1
  off : ∀ s, s ∉ Ioo (0:ℝ) 1 → b s = 0

namespace Pulse
variable (p : Pulse) {d t : ℝ}

/-- A smooth pulse that reaches full strength for half of the interval. -/
def plateau : Pulse where
  b s := smoothTransition (4*s) * smoothTransition (4*(1-s))
  smooth := (smoothTransition.contDiff.comp (f := fun s : ℝ => 4*s) (by fun_prop)).mul
    (smoothTransition.contDiff.comp (f := fun s : ℝ => 4*(1-s)) (by fun_prop))
  bounds s := ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩
  off s hs := by
    rcases le_or_gt s 0 with h|h
    · rw [smoothTransition.zero_of_nonpos (show 4*s ≤ 0 by linarith),zero_mul]
    have h' : 1 ≤ s := le_of_not_gt fun h' => hs ⟨h,h'⟩
    rw [smoothTransition.zero_of_nonpos (show 4*(1-s) ≤ 0 by linarith),mul_zero]

theorem plateau_full (h : t ∈ Icc (1/4:ℝ) (3/4)) : plateau.b t = 1 := by
  change smoothTransition (4*t) * smoothTransition (4*(1-t)) = 1
  rw [smoothTransition.one_of_one_le (show 1 ≤ 4*t by linarith [h.1]),
    smoothTransition.one_of_one_le (show 1 ≤ 4*(1-t) by linarith [h.2]), one_mul]

/-- The response to the earlier pulse satisfies a′ + a = b. -/
def a (t : ℝ) := response 1 0 t p.b
def Z (t : ℝ) := Erase.displacement p.a t

/-- The vertical force at x has amplitude b(t − d) cos x. -/
def force (d : ℝ) := ux (fun s => p.b (s-d))
def motion (d : ℝ) := ux (fun s => p.a (s-d))
def particle (d t : ℝ) : Point := Erase.diagonal p.a 0 (t-d)

theorem released (ht : 1+d ≤ t) : (p.force d t).val = 0 :=
  (Nine.rest (a := fun s => p.b (s-d)) (t := t)
    (p.off (t-d) (fun h => h.2.not_ge (by linarith)))).1

theorem continuous_a : Continuous p.a := response_continuous 1 0 p.smooth.continuous

theorem before (ht : t ≤ 0) : p.a t = 0 := by
  unfold a response
  calc
    _ = ∫ _ in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_ge ht]
      intro x hx
      dsimp only
      rw [p.off x (fun h => h.1.not_ge hx.2), mul_zero]
    _ = 0 := by simp

theorem speed_bound (s : ℝ) : p.a s ∈ Icc (0:ℝ) 1 := by
  rcases le_total s 0 with h|h
  · rw [p.before h]
    exact ⟨le_rfl,zero_le_one⟩
  have cap := response_gain p.smooth.continuous (continuous_const (y := (0:ℝ)))
    (d := 1) zero_le_one (K := 1) zero_le_one (show s ∈ Icc (0:ℝ) s from ⟨h,le_rfl⟩)
    (by
      intro x _
      simpa only [sub_zero, abs_of_nonneg (p.bounds x).1, one_mul] using (p.bounds x).2)
  have z : response 1 0 s (fun _ => 0) = 0 := by simp [response]
  rw [z,sub_zero,mul_one] at cap
  exact ⟨intervalIntegral.integral_nonneg h
    (fun u _ => mul_nonneg (exp_pos _).le (p.bounds u).1),
    (le_abs_self _).trans (cap.trans (sub_le_self _ (exp_pos _).le))⟩

/-- The lead is the distance the earlier particle covers in the last d units of time.
Before time zero extend its position by rest. -/
theorem gap (hd : 0 ≤ d) (t : ℝ) :
    p.Z t - p.Z (t-d) ∈ Icc (0:ℝ) d := by
  unfold Z Erase.displacement
  rw [intervalIntegral.integral_interval_sub_left (p.continuous_a.intervalIntegrable _ _)
    (p.continuous_a.intervalIntegrable _ _)]
  have h := sub_le_self t hd
  refine ⟨intervalIntegral.integral_nonneg h (fun x _ => (p.speed_bound x).1), ?_⟩
  calc
    _ ≤ ∫ _ in (t-d)..t, (1:ℝ) :=
      intervalIntegral.integral_mono_on h (p.continuous_a.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun x _ => (p.speed_bound x).2)
    _ = d := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- A comparison at equal ages gives identical positions. -/
theorem equal_age (d t : ℝ) : p.particle 0 t = p.particle d (t+d) := by
  simp [particle]

theorem path (d t : ℝ) : Thread.Follows (p.motion d) (p.particle d) t := by
  intro j
  have h := (Erase.unedited p.continuous_a 0 (t-d)).1 j
  have der := h.comp t ((hasDerivAt_id' t).sub_const d)
  rw [mul_one] at der
  exact der

theorem start (hd : 0 ≤ d) :
    (p.motion d 0).val = 0 ∧ p.particle d 0 = ![0,0,0] := by
  have h : 0-d ≤ 0 := sub_le_self 0 hd
  have z : p.Z (0-d) = 0 := by
    unfold Z Erase.displacement
    calc
      _ = ∫ _ in (0:ℝ)..(0-d), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_ge h]
        intro x hx
        exact p.before hx.2
      _ = 0 := by simp
  refine ⟨(Nine.rest (a := fun s => p.a (s-d)) (t := 0) (p.before h)).1, ?_⟩
  simp only [Z,zero_sub] at z
  simp [particle, Erase.diagonal, z]

/-- The change of clock translates the prescribed force as well as the response. -/
theorem run (d t : ℝ) :
    Arc (p.motion d) (fun s => (p.force d s).val) 0 t := by
  let a₁ (s : ℝ) := p.a (s-d)
  let b₁ (s : ℝ) := p.b (s-d)
  have der (s : ℝ) : HasDerivAt a₁ ((b₁-a₁) s) s := by
    have h := (response_deriv 1 0 p.smooth.continuous (s-d)).comp s
      ((hasDerivAt_id' s).sub_const d)
    apply h.congr_deriv
    simp [b₁,a₁,a,sub_eq_add_neg,add_comm]
  have h := x_arc a₁ (b₁-a₁) der 0 t
  rw [sub_add_cancel] at h
  exact h

theorem arrival (hd : 0 ≤ d) (ht : 0 ≤ t) :
    forcedEndpoint (p.force d) 0 t (p.motion 0 0) =
      some (arcWeight (p.motion d) 0 t, p.motion d t) := by
  apply (p.run d t).endpoint ht
  exact Subtype.ext ((p.start hd).1.trans (p.start le_rfl).1.symm)

theorem fresh (d t : ℝ) : 0 < observable (p.motion d t) := by
  rw [motion, ux, Wave.cosine_unit_reading _ xLength xNorm]
  exact exp_pos _

/-- At a common clock, check each arrival and each fresh reading separately. -/
theorem compare (hd : 0 ≤ d) (ht : 0 ≤ t) :
    (p.motion 0 0).val = 0 ∧ p.motion d 0 = p.motion 0 0 ∧
    p.particle 0 0 = ![0,0,0] ∧ p.particle d 0 = ![0,0,0] ∧
    (∀ s, Thread.Follows (p.motion 0) (p.particle 0) s ∧
      Thread.Follows (p.motion d) (p.particle d) s) ∧
    (∀ r ∈ ({0,d} : Set ℝ), forcedEndpoint (p.force r) 0 t (p.motion 0 0) =
      some (arcWeight (p.motion r) 0 t, p.motion r t) ∧ 0 < observable (p.motion r t)) ∧
    p.particle 0 t 2 - p.particle d t 2 ∈ Icc (0:ℝ) d := by
  have h := p.start (le_refl (0:ℝ))
  refine ⟨h.1, Subtype.ext ((p.start hd).1.trans h.1.symm), h.2, (p.start hd).2,
    fun s => ⟨p.path 0 s,p.path d s⟩, ?_, ?_⟩
  · intro r hr
    have hr' : 0 ≤ r := by
      rcases hr with h|h
      · exact le_of_eq h.symm
      · exact hd.trans (le_of_eq (mem_singleton_iff.mp h).symm)
    exact ⟨p.arrival hr' ht,p.fresh r t⟩
  · simpa [particle,Erase.diagonal,Z] using p.gap hd t

/-- Once the force has stopped, height plus speed stays constant. -/
theorem coasting (ht : 1 ≤ t) :
    p.Z t + p.a t = ∫ x in (0:ℝ)..1, p.b x := by
  have law (x : ℝ) : HasDerivAt (fun y => p.Z y + p.a y) (p.b x) x := by
    have h := (Erase.displacement_der p.continuous_a x).add (response_deriv 1 0 p.smooth.continuous x)
    apply h.congr_deriv
    unfold a
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x _ => law x) (p.smooth.continuous.intervalIntegrable _ _)
  have total := Erase.pulse_integral (le_refl (0:ℝ)) (by simpa using ht : 0+1 ≤ t)
    p.smooth.continuous (fun {x} hx => p.off x (by simpa using hx))
  have z : p.Z 0 = 0 := by simp [Z,Erase.displacement]
  rw [total,zero_add,z,p.before le_rfl,zero_add,sub_zero] at h
  exact h.symm

theorem speed_after (ht : 1 ≤ t) : p.a t = exp (1-t) * p.a 1 := by
  have cb := p.smooth.continuous
  have total := Erase.pulse_integral (le_refl (0:ℝ)) (by simpa using ht : 0+1 ≤ t)
    (w := fun x => exp (1*(x-t)) * p.b x) (by fun_prop)
    (fun {x} hx => by rw [p.off x (by simpa using hx),mul_zero])
  unfold a response
  rw [total,zero_add,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← mul_assoc,← exp_add]
  ring_nf

/-- Compare the lifted heights at a common date after the second pulse. -/
theorem lead_after (hd : 0 ≤ d) (ht : 1+d ≤ t) :
    p.particle 0 t 2 - p.particle d t 2 = exp (1+d-t) * (1-exp (-d)) * p.a 1 := by
  have h₁ : 1 ≤ t := by linarith
  have h₂ : 1 ≤ t-d := by linarith
  have h := (p.coasting h₁).trans (p.coasting h₂).symm
  rw [p.speed_after h₁, p.speed_after h₂] at h
  have e : exp (1-t) = exp (1+d-t) * exp (-d) := by
    rw [← exp_add]
    ring_nf
  rw [e, show 1-(t-d) = 1+d-t by ring] at h
  simp [particle,Erase.diagonal]
  change p.Z t - p.Z (t-d) = _
  linarith only [h]

/-- With this pulse, every positive advance gives a strict lead from release on. -/
theorem plateau_lead (hd : 0 < d) (ht : 1+d ≤ t) :
    0 < plateau.particle 0 t 2 - plateau.particle d t 2 := by
  have pos : 0 < plateau.a 1 := by
    have c := plateau.smooth.continuous
    unfold a response
    apply intervalIntegral.integral_pos zero_lt_one (Continuous.continuousOn (by fun_prop))
    · exact fun x _ => mul_nonneg (exp_pos _).le (plateau.bounds x).1
    refine ⟨1/2,by norm_num,mul_pos (exp_pos _) ?_⟩
    rw [plateau_full (by norm_num)]
    exact zero_lt_one
  rw [plateau.lead_after hd.le ht]
  exact mul_pos (mul_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)))) pos

theorem lead_limit (hd : 0 ≤ d) :
    Tendsto (fun t => p.particle 0 t 2 - p.particle d t 2) atTop (𝓝 0) := by
  have h : Tendsto (fun t => exp (1+d-t) * (1-exp (-d)) * p.a 1) atTop (𝓝 0) := by
    simpa only [sub_eq_add_neg,exp_add, mul_zero, zero_mul] using
      ((tendsto_exp_neg_atTop_nhds_zero.const_mul (exp (1+d))).mul_const
        (1-exp (-d))).mul_const (p.a 1)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1+d)] with t ht using (p.lead_after hd ht).symm

end Pulse
end
end APulso.Workshop
