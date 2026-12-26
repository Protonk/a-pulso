import APulso.Payoff
import Toromi.LifetimeCertificateCut

/-! Identify an exact coast by testing its endpoint with cancellation
kicks. This uses the stability of a common suffix, even at horizons
whose attainment is initially unknown. Apply it to heat eigenmodes. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.Lifetime Toromi.PeriodicStability
open Toromi.SuccessorProcedure Set Real Filter
open scoped Topology
noncomputable section

/-- An exact regular reference determines the true velocity and action
at the terminal clock. Only one-kick suffixes are needed. -/
theorem ForcedOn.identify {v : ℝ → State} {T : ℝ}
    (hv : ForcedOn v (fun _ _ => 0) (fun _ => 0) T) (ht : 0 ≤ T) :
    T ∈ (flowPrefix (v 0)).attained ∧
    PeriodicIVP.flow.value (v 0) T = v T ∧
    flowAction (v 0) T = ∫ s in 0..T, wiener (v s).val ^ 2 := by
  let p := pathWeight (fun s => wiener (v s).val) T
  let b := PeriodicIVP.flow.value (v 0) T
  let q := exp (-flowAction (v 0) T)
  have probe (d : State) :
      payoff [.coast T, .kick d] (v 0) = p * observable (addKick (v T) d) := by
    have r := payoff_residual [.kick d] (v 0) v _ _ ht hv.regular hv.continuous_price
      hv.nonneg hv.equation hv.price
    simpa only [p, sub_self, minusOne, negativeRow, Pi.zero_apply, norm_zero,
      mul_zero, tsum_zero, intervalIntegral.integral_zero, zero_add, abs_nonpos_iff,
      sub_eq_zero, payoff_kick, show ∀ a, payoff [] a = observable a from fun a => by rw [payoff]]
      using r
  have cancelG (a : State) : observable (addKick a (cancel a)) = 1 := by
    apply (observable_eq_one_iff _).mpr
    change a.val + (cancel a).val = 0
    rw [cancel_val, add_neg_cancel]
  have live : T ∈ (flowPrefix (v 0)).attained := by
    by_contra dead
    have zero := probe (cancel (v T))
    rw [payoff_coast_of_dead _ _ dead, cancelG, mul_one] at zero
    exact (pathWeight_pos _ _).ne zero
  have reply (d : State) : q * observable (addKick b d) = p * observable (addKick (v T) d) := by
    have h := probe d
    rw [payoff_coast_of_live _ _ live, payoff_kick, payoff] at h
    exact h
  have same : q = p := by
    apply le_antisymm
    · have h := reply (cancel b)
      rw [cancelG, mul_one] at h
      exact h.trans_le (mul_le_of_le_one_right (pathWeight_pos _ _).le (G_le_one _))
    · have h := reply (cancel (v T))
      rw [cancelG, mul_one] at h
      exact h.symm.trans_le (mul_le_of_le_one_right (exp_pos _).le (G_le_one _))
  have h := reply (cancel (v T))
  rw [same, cancelG, mul_one, mul_eq_left₀ (pathWeight_pos _ _).ne', observable_eq_one_iff] at h
  change b.val + (cancel (v T)).val = 0 at h
  rw [cancel_val, ← sub_eq_add_neg, sub_eq_zero] at h
  exact ⟨live, Subtype.ext h, neg_injective (exp_injective same)⟩

/-- Along this line the nonlinear equation agrees with heat decay. -/
structure HeatLine (N : ℝ) (u : State) (v : ℝ → State) (B : ℝ) : Prop where
  pos : 0 < N
  scaled : ∀ c : ℝ, (v c).val = c • u.val
  eigen : ∀ c, vectorField 1 (v c).val = (-N^2) • (v c).val
  mass : wiener u.val = N * B

namespace HeatLine
variable {N : ℝ} {u : State} {v : ℝ → State} {B : ℝ}
variable (h : HeatLine N u v B)

def decay (N : ℝ) (t : ℝ) : ℝ := exp (-N^2*t)

include h in
theorem forced {T : ℝ} :
    ForcedOn (fun t => v (decay N t)) (fun _ _ => 0) (fun _ => 0) T := by
  constructor
  · have eq : (fun t => hilbert3 (v (decay N t))) =
        fun t => decay N t • hilbert3 u := by
      funext t
      apply lp.ext
      funext k
      change length k ^ 3 • (v (decay N t)).val k = decay N t • length k ^ 3 • u.val k
      rw [h.scaled, Pi.smul_apply, smul_comm]
    rw [eq]
    unfold decay
    fun_prop
  · exact continuousOn_const
  · exact fun _ _ => le_rfl
  · intro t _ k
    have d : HasDerivAt (decay N) (-N^2 * decay N t) t := by
      unfold decay; simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-N^2)).exp
    rw [h.eigen]; simp only [h.scaled, Pi.smul_apply, add_zero, ← mul_smul]
    exact (d.smul_const (u.val k)).hasDerivWithinAt
  · intro t _ S
    simp [negativeRow]

include h in
theorem integral (T : ℝ) :
    (∫ s in 0..T, wiener (v (decay N s)).val ^ 2) = B^2*(1 - decay N T ^ 2)/2 := by
  have hn := h.pos
  have c : -2*N^2 ≠ 0 := by positivity
  have row (s : ℝ) : wiener (v (decay N s)).val ^ 2 =
      (N*B)^2 * exp ((-2*N^2)*s) := by
    have wm : wiener (v (decay N s)).val = decay N s * wiener u.val := by
      unfold wiener
      rw [h.scaled, ← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, decay, abs_of_pos (exp_pos _)]
    rw [wm, h.mass, mul_pow, decay, ← exp_nat_mul]
    push_cast
    rw [mul_comm, show (2:ℝ) * (-N^2*s) = -2 * N^2 * s by ring]
  simp_rw [row]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left exp c,
    integral_exp, mul_zero, exp_zero, smul_eq_mul, decay, ← exp_nat_mul]
  push_cast
  rw [show (2:ℝ) * (-N^2*T) = -2 * N^2 * T by ring]
  field_simp
  ring

include h in
theorem coast {T : ℝ} (ht : 0 ≤ T) :
    T ∈ (flowPrefix u).attained ∧ PeriodicIVP.flow.value u T = v (decay N T) ∧
      flowAction u T = B^2*(1 - decay N T ^ 2)/2 := by
  have h0 : v (decay N 0) = u := by
    apply Subtype.ext
    rw [h.scaled, decay, mul_zero, exp_zero, one_smul]
  have e := h.forced.identify ht
  rw [h0, h.integral] at e
  exact e

include h in
theorem reading : observable u = exp (-(B^2)/2) := by
  have hn := h.pos
  have dz : Tendsto (decay N) atTop (𝓝 0) := by
    unfold decay
    simp only [neg_mul]
    exact tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sq_pos_of_pos hn))
  have zero : (v 0).val = 0 := by rw [h.scaled, zero_smul]
  have dg : Tendsto (fun t => observable (v (decay N t))) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (g := fun t => 3 * (decay N t * minusOne u.val)) (fun _ => dist_nonneg)
    · intro t
      have le := observable_lipschitz (v (decay N t)) (v 0)
      rw [observable_at_zero _ zero, zero, sub_zero, h.scaled] at le
      have e : minusOne (decay N t • u.val) = decay N t * minusOne u.val := by
        unfold minusOne
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        rw [negativeRow, negativeRow, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
          decay, abs_of_pos (exp_pos _), mul_left_comm]
      rw [Real.dist_eq]
      exact le.trans_eq (congrArg (fun x : ℝ => 3*x) e)
    · simpa only [zero_mul, mul_zero] using (dz.mul_const (minusOne u.val)).const_mul 3
  have da := ((((tendsto_const_nhds (x := (1:ℝ))).sub (dz.pow 2)).const_mul (B^2)).div_const 2).neg.rexp
  have lim := da.mul dg
  norm_num [neg_div] at lim
  rw [neg_div]
  refine tendsto_nhds_unique tendsto_const_nhds (lim.congr' ?_)
  refine eventually_atTop.2 ⟨0,fun t ht => ?_⟩
  obtain ⟨live,flow,act⟩ := h.coast ht
  have eq := (observable_restart u live).symm
  rw [flow,act] at eq
  exact eq

end HeatLine

/-- Natural frequencies keep the integer positivity hypothesis used for
lattice shells. The heat argument itself only needs a positive real radius. -/
structure HeatRay (N : ℕ) (u : State) (v : ℝ → State) (B : ℝ) : Prop where
  pos : 0 < N
  scaled : ∀ c : ℝ, (v c).val = c • u.val
  eigen : ∀ c, vectorField 1 (v c).val = (-(N:ℝ)^2) • (v c).val
  mass : wiener u.val = (N:ℝ) * B

namespace HeatRay
variable {N : ℕ} {u : State} {v : ℝ → State} {B : ℝ}
variable (h : HeatRay N u v B)

def decay (N : ℕ) (t : ℝ) : ℝ := exp (-(N:ℝ)^2*t)

theorem line (r : HeatRay N u v B) : HeatLine N u v B :=
  ⟨Nat.cast_pos.mpr r.pos, r.scaled, r.eigen, r.mass⟩

include h in
theorem forced {T : ℝ} :
    ForcedOn (fun t => v (decay N t)) (fun _ _ => 0) (fun _ => 0) T :=
  h.line.forced

include h in
theorem integral (T : ℝ) :
    (∫ s in 0..T, wiener (v (decay N s)).val ^ 2) = B^2*(1 - decay N T ^ 2)/2 :=
  h.line.integral T

include h in
theorem coast {T : ℝ} (ht : 0 ≤ T) :
    T ∈ (flowPrefix u).attained ∧ PeriodicIVP.flow.value u T = v (decay N T) ∧
      flowAction u T = B^2*(1 - decay N T ^ 2)/2 :=
  h.line.coast ht

include h in
theorem reading : observable u = exp (-(B^2)/2) :=
  h.line.reading

end HeatRay
end
end APulso
