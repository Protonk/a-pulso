import APulso.TripComparison
import APulso.TripError

/-! For weak shear the live wave beats playback at every positive
time while remaining strictly below its starting amplitude. -/

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Toromi.PeriodicL2 Set Real
noncomputable section

variable {A ε t : ℝ}

/-- Squared distance between the live and unedited coasts. -/
def disturbance (A ε t : ℝ) :=
  energy (stateDifference (live A ε t) (PeriodicIVP.flow.value (Wave.cosine shear A) t))

private theorem distance_eq (A ε t : ℝ) :
    disturbance A ε t = ‖unweight (hilbert3 (live A ε t) -
      hilbert3 (PeriodicIVP.flow.value (Wave.cosine shear A) t))‖ ^ 2 := by
  symm
  apply congrArg (· ^ 2)
  apply unweight_norm (stateDifference (live A ε t)
    (PeriodicIVP.flow.value (Wave.cosine shear A) t)).property.1.1
  intro k
  exact (smul_sub (length k ^ 3) _ _).symm

theorem disturbance_rate (A ε : ℝ) (ht : 0 ≤ t) :
    ∃ d, HasDerivWithinAt (disturbance A ε) d (Ici t) t ∧
      d ≤ (-2 + 2 * |A| * exp (-4*t)) * disturbance A ε t := by
  obtain ⟨d,der,le⟩ := damped_work_rate _ _ ht (attained (initial_planar A ε) ht).2
    (shear_coast A ht).1.2 (shear_coast A ht).2
  rw [abs_mul, abs_of_pos (exp_pos _), ← mul_assoc] at le
  rw [funext (distance_eq A ε)]
  exact ⟨d,der,le⟩

/-- Integrate the bound for arbitrary shear, including both signs. -/
theorem disturbance_bound (A ε : ℝ) (ht : 0 ≤ t) :
    disturbance A ε t ≤ exp (-2*t + |A|/2 * (1 - exp (-4*t))) * (ε^2/2) := by
  have cont : ContinuousOn (disturbance A ε) (Icc 0 t) := by
    rw [funext (distance_eq A ε)]
    exact (unweight.continuous.comp_continuousOn
      ((Arc.of_coast (attained (initial_planar A ε) ht)).regular.sub
        (Arc.of_coast (shear_coast A ht).1).regular)).norm.pow 2
  have init : disturbance A ε 0 = ε^2/2 := by
    rw [disturbance,live,PeriodicIVP.flow.initial,PeriodicIVP.flow.initial,initial_disturbance]
  let L := fun r : ℝ => -2*r + |A|/2 * (1 - exp (-4*r))
  let l := fun r : ℝ => -2 + 2 * |A| * exp (-4*r)
  have weight (r : ℝ) : HasDerivAt (fun s => exp (-L s)) (exp (-L r) * -l r) r := by
    have step := (((hasDerivAt_id' r).const_mul (-4)).exp.const_sub 1).const_mul (|A|/2)
    convert! ((((hasDerivAt_id' r).const_mul (-2)).add step).neg.exp) using 1
    simp [L,l]
    ring
  choose! d der bound using fun r (hr : r ∈ Ico 0 t) => disturbance_rate A ε hr.1
  have est := SlowMode.decrease ht (f := fun r => exp (-L r) * disturbance A ε r)
    (d := fun r => exp (-L r) * (d r - l r * disturbance A ε r))
    ((by unfold L; fun_prop : Continuous (fun r : ℝ => exp (-L r))).continuousOn.mul cont)
    (fun r hr => by
      convert! ((weight r).hasDerivWithinAt.mul (der r hr)) using 1
      ring)
    (fun r hr => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (bound r hr)))
  rw [init, show L 0 = 0 by simp [L], neg_zero, exp_zero, one_mul, exp_neg,
    inv_mul_le_iff₀ (exp_pos _)] at est
  exact est

/-- Both signs of the kick contribute to the difference energy. -/
theorem kick_disturbance (A ε : ℝ) (ht : 0 ≤ t) :
    (a (live A ε t).val)^2 ≤ 2 * disturbance A ε t := by
  let w := stateDifference (live A ε t) (PeriodicIVP.flow.value (Wave.cosine shear A) t)
  have same : w.val kick.k = (live A ε t).val kick.k := by
    change (live A ε t).val kick.k - (PeriodicIVP.flow.value _ t).val kick.k = _
    rw [(shear_coast A ht).2]
    simp only [Wave.cosine,Wave.harmonic,Wave.rows_off shear _ (k := kick.k) (by decide),sub_zero]
  have sum : Summable (fun k => ‖w.val k‖ ^ 2) := by
    simpa [regular,profile] using lower_order w.property.1.1 (by decide : 0 ≤ 5) w.property.2
  have pair := sum.sum_le_tsum {kick.k,-kick.k} (fun _ _ => sq_nonneg _)
  have opp : ‖w.val (-kick.k)‖ = ‖w.val kick.k‖ := by
    rw [w.property.1.2.1]
    simp [conjVec, EuclideanSpace.norm_eq]
  rw [Finset.sum_pair kick.ne_neg, opp, ← SlowMode.l2] at pair
  have read := (Complex.abs_re_le_norm (w.val kick.k 1)).trans (PiLp.norm_apply_le _ 1)
  rw [a, ← same]
  change _ ≤ 2 * energy w
  have sq := pow_le_pow_left₀ (abs_nonneg _) read 2
  rw [sq_abs] at sq
  linarith only [sq,pair]

/-- Even at unit initial shear, the integrated rate is strictly negative
over every interval starting at zero with positive duration. -/
theorem weak_shear (hA : A ≠ 0) (small : |A| ≤ 1) (he : ε ≠ 0) (ht : 0 < t) :
    |ε| * exp (-t) < |a (live A ε t).val| ∧ |a (live A ε t).val| < |ε| := by
  have lo := (outlasts hA he ht).2
  rw [(playback A ε ht.le).2.2,abs_mul,abs_of_pos (exp_pos _)] at lo
  refine ⟨lo,?_⟩
  have decay : 0 < 1 - exp (-4*t) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have drop : -2*t + |A|/2 * (1 - exp (-4*t)) < 0 := by
    linarith only [mul_le_mul_of_nonneg_right small decay.le,
      add_one_lt_exp (show -4*t ≠ 0 by linarith)]
  have less := (disturbance_bound A ε ht.le).trans_lt
    (mul_lt_of_lt_one_left (by positivity) (exp_lt_one_iff.mpr drop))
  rw [← sq_lt_sq]
  linarith only [kick_disturbance A ε ht.le,less]

end
end APulso.Trip
