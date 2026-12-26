import APulso
import Toromi.LifetimeScalingFlow
import Toromi.LifetimeCertificateCut

/-! A family of short histories with exact return to rest and fixed action.
The full field matters at a join, so we first identify each scaled heat
shear with Toromi's maximal unforced flow by strong uniqueness. -/

namespace APulso.Example
open Toromi Toromi.Lifetime Toromi.Lifetime.Certificate Toromi.GlobalControl
open Toromi.PeriodicStability Toromi.SuccessorProcedure Toromi.Sobolev Real Set Filter
open scoped Topology
noncomputable section

variable {N : ℕ} (h : 0 < N)

/-- The shear (0,N a cos(Nx),0), whose inverse-frequency mass is |a|. -/
def wave (a : ℝ) := Scaling.state h (shearState a)

theorem wave_observable (a : ℝ) : observable (wave h a) = exp (-a^2 / 2) := by
  rw [wave, Scaling.observable_state, shear_observable]

theorem wave_size (a : ℝ) : minusOne (wave h a).val = |a| :=
  (Scaling.minusOne_rows h _).trans (shear_distance a)

private theorem scaled (a b : ℝ) : (wave h (b*a)).val = b • (wave h a).val := by
  change Scaling.rows N ((b*a) • EndpointConversion.coefficients shearTable) =
    b • Scaling.rows N (a • EndpointConversion.coefficients shearTable)
  funext k
  by_cases hk : k ∈ range (Scaling.key N)
  · obtain ⟨k,rfl⟩ := hk
    simp only [Scaling.rows_key h, Pi.smul_apply, mul_smul]
    exact smul_comm _ _ _
  · simp [Scaling.rows_outside _ hk]

private theorem eigen (a : ℝ) :
    vectorField 1 (wave h a).val = (-(N:ℝ)^2) • (wave h a).val := by
  change vectorField 1 (Scaling.rows N (shearState a).val) =
    (-(N:ℝ)^2) • Scaling.rows N (shearState a).val
  funext k
  by_cases hk : k ∈ range (Scaling.key N)
  · obtain ⟨k,rfl⟩ := hk
    rw [Scaling.vectorField_key h, shear_vector, Pi.smul_apply, Scaling.rows_key h]
    simp only [shearState, Pi.smul_apply, smul_smul]
    ring_nf
  · simp [Scaling.vectorField_outside _ hk, Scaling.rows_outside _ hk]

theorem wave_live (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : t ∈ (flowPrefix (wave h a)).attained := by
  have life := global_of_pos (wave h a) (by rw [wave_observable]; exact exp_pos _)
  exact ⟨ht, by simp [before, life]⟩

/-- Identify the actual unforced coast, including its full endpoint field. -/
theorem wave_flow (a : ℝ) {T : ℝ} (ht : 0 ≤ T) :
    PeriodicIVP.flow.value (wave h a) T = wave h (exp (-(N:ℝ)^2 * T) * a) := by
  let u := wave h a
  let U t := hilbert3 (PeriodicIVP.flow.value u t)
  let c := -(N:ℝ)^2
  let d (t : ℝ) := exp (c*t)
  let v t := wave h (d t * a)
  let V (t : ℝ) := d t • hilbert3 u
  have modes (t : ℝ) (k : Lattice) : V t k = weighted 3 (v t).val k := by
    change d t • (length k ^ 3 • u.val k) = _
    rw [show (v t).val = d t • u.val from scaled h _ _, weighted, Pi.smul_apply, smul_comm]
  have cont : Continuous V := by unfold V d; fun_prop
  have live := (wave_live h a ht).2
  have diff := ((PeriodicIVP.flow.continuous3 u T ht live).sub cont.continuousOn).norm
  obtain ⟨M,hm⟩ := isCompact_Icc.bddAbove_image diff
  have start : U 0 = V 0 := by simp [U, V, d, PeriodicIVP.flow.initial]
  -- Compare the native solution U with the proposed exponential path V.
  let pair (t : ℝ) (ht' : t ∈ Ico 0 T) : StrongPairAt U V t 1 := by
    let s := PeriodicIVP.flow.equation u t ht'.1 (fun m e => ht'.2.trans (live m e))
    have der : HasDerivAt d (c * d t) t := by
      simpa [d, mul_comm] using ((hasDerivAt_id' t).const_mul c).exp
    exact {
      ref := (v t).val
      err := (PeriodicIVP.flow.value u t).val - (v t).val
      ref_admissible := (v t).property.1
      err_admissible := SuccessorStrong.admissible_sub s.legal (v t).property.1
      ref5 := (v t).property.2
      err5 := SuccessorStrong.regular_sub s.spatial (v t).property.2
      exact_mode := fun k => by rw [add_sub_cancel]; exact s.mode k
      reference_mode := modes t
      du := s.du
      dv := c • V t
      residual := 0
      du_right := s.right
      dv_right := by
        change HasDerivWithinAt _ (c • d t • hilbert3 u) _ _
        rw [← mul_smul]
        exact (der.smul_const _).hasDerivWithinAt
      exact_equation := fun k => by rw [add_sub_cancel]; exact s.equation k
      reference_equation := fun k => by
        change c • V t k = weighted 3 (vectorField 1 (v t).val) k + 0
        rw [modes, add_zero, show vectorField 1 (v t).val = c • (v t).val from eigen h _,
          weighted, weighted, Pi.smul_apply, smul_comm] }
  -- The initial H³ and H⁴ norms bound the reference because its factor d decays.
  have agree := strong_restart_unique diff start
    (fun r hr => hm (mem_image_of_mem _ ⟨hr.1,hr.2.le⟩)) pair
    (D3 := sizeAt 3 u.val) (D4 := sizeAt 4 u.val) (by
      intro t ht'
      have bound (j : ℕ) (hj : j ≤ 5) : sizeAt j (v t).val ≤ sizeAt j u.val := by
        let X := pack j u.val (lower_order u.property.1.1 hj u.property.2)
        have rows (k : Lattice) : (d t • X : Hilbert) k = weighted j (v t).val k := by
          change d t • (length k ^ j • u.val k) = _
          rw [show (v t).val = d t • u.val from scaled h _ _, weighted, Pi.smul_apply, smul_comm]
        rw [← weighted_norm _ rows, ← weighted_norm (s := j) (a := u.val) X (fun _ => rfl),
          norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht'.1))
      exact ⟨bound 3 (by decide), bound 4 (by decide), rfl⟩) T ⟨ht, le_rfl⟩
  change U T = V T at agree
  apply Subtype.ext
  funext k
  change (PeriodicIVP.flow.value u T).val k = (v T).val k
  rw [← PeriodicL2.unweight_modes (PeriodicIVP.flow.value u T).property.1.1
    (E := U T) (fun _ => rfl) k, agree]
  exact PeriodicL2.unweight_modes (v T).property.1.1 (modes T) k

private theorem linear (x : ℝ) : (wave h x).val = x • (wave h 1).val := by
  simpa only [mul_one] using scaled h 1 x

private theorem add_wave (x y : ℝ) : addKick (wave h x) (wave h y) = wave h (x + y) := by
  apply Subtype.ext
  change (wave h x).val + (wave h y).val = _
  rw [linear h x, linear h y, linear h (x + y), add_smul]

/-- One attained coast followed by a prescribed kick. Read the coast action
from restart at the two known amplitudes. -/
private theorem leg {a : State} {x y d t : ℝ} (w : History a (wave h x))
    (ht : 0 ≤ t) (hy : exp (-(N:ℝ)^2 * t) * x + d = y) :
    ∃ z : History a (wave h y),
      z.elapsed = w.elapsed + t ∧ z.impulse = w.impulse + (wave h d).val ∧
      z.kickMass = w.kickMass + |d| ∧ z.action = w.action + (x^2 - (y-d)^2) / 2 := by
  have live := wave_live h x ht
  have endpt : addKick (PeriodicIVP.flow.value (wave h x) t) (wave h d) = wave h y := by
    rw [wave_flow h x ht, add_wave, hy]
  have act : flowAction (wave h x) t = (x^2 - (y-d)^2) / 2 := by
    have restart := observable_restart (wave h x) live
    rw [wave_flow h x ht, show exp (-(N:ℝ)^2 * t) * x = y-d by linarith only [hy],
        wave_observable, wave_observable, ← exp_add] at restart
    linarith only [exp_injective restart]
  rw [← endpt]
  refine ⟨(w.coast t live).kick (wave h d), rfl, rfl, ?_, ?_⟩
  · simp only [History.kickMass, wave_size]
  · simp only [History.action, act]

include h in
/-- Three kicks with zero net impulse and zero final velocity in a vanishing
time interval. Their action and total kick mass are independent of N. -/
theorem loop :
    ∃ w : History (shearState 0) (shearState 0),
      w.elapsed = 2 * (log 2 / (N:ℝ)^2) ∧ w.impulse = 0 ∧
      3 * w.kickMass = 3 / 4 ∧ w.action = 1 / 192 := by
  have zero : wave h 0 = shearState 0 := by
    apply Subtype.ext
    rw [linear h 0, zero_smul]
    exact (zero_smul ℝ _).symm
  let t := log 2 / (N:ℝ)^2
  have ht : 0 ≤ t := div_nonneg (log_nonneg (by norm_num)) (sq_nonneg _)
  have half : exp (-(N:ℝ)^2 * t) = 1 / 2 := by
    have nz : (N:ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [show -(N:ℝ)^2 * t = -log 2 by unfold t; field_simp, exp_neg, exp_log (by norm_num)]
    ring
  rw [← zero]
  obtain ⟨w₁,e₁,i₁,k₁,a₁⟩ := leg h (a := wave h 0) (x := 0) (y := 1/12) (d := 1/12)
    History.start (t := 0) le_rfl (by ring)
  obtain ⟨w₂,e₂,i₂,k₂,a₂⟩ := leg h (y := -(1/12)) (d := -(1/8)) w₁ ht (by rw [half]; norm_num)
  obtain ⟨w₃,e₃,i₃,k₃,a₃⟩ := leg h (y := 0) (d := 1/24) w₂ ht (by rw [half]; norm_num)
  refine ⟨w₃, ?_, ?_, ?_, ?_⟩
  · rw [e₃, e₂, e₁, History.elapsed]
    unfold t
    ring
  · rw [i₃, i₂, i₁, History.impulse, zero_add, linear h (1/12), linear h (-(1/8)),
        linear h (1/24), ← add_smul, ← add_smul]
    norm_num
  · norm_num [k₃, k₂, k₁, History.kickMass]
  · norm_num [a₃, a₂, a₁, History.action]

/-- Small elapsed time, zero net impulse and exact return to rest do not
force the discounted observable to approach one, even with a strict margin. -/
theorem short_loop {ε : ℝ} (he : 0 < ε) :
    ∃ w : History (shearState 0) (shearState 0),
      0 < w.elapsed ∧ w.elapsed < ε ∧ w.impulse = 0 ∧ w.cost ≤ 3 / 4 ∧
      w.weight * observable (shearState 0) = exp (-(1:ℝ) / 192) := by
  have ht : Tendsto (fun n : ℕ => 2 * (log 2 / (n:ℝ)^2)) atTop (𝓝 0) := by
    have grow := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_const_nhds (x := log 2)).div_atTop grow).const_mul 2
  obtain ⟨n,hn,small⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (gt_mem_nhds he))).exists
  obtain ⟨w,time,net,mass,act⟩ := loop hn
  refine ⟨w, ?_, time.trans_lt small, net, w.cost_le_kickMass.trans_eq mass, ?_⟩
  · rw [time]
    have : 0 < log 2 := log_pos (by norm_num)
    positivity
  · rw [History.weight, act, shear_zero, mul_one, neg_div]

end
end APulso.Example
