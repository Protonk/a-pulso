import APulso.TripWork
import Mathlib.Analysis.Complex.ExponentialBounds

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Toromi.PeriodicL2 Set Real
noncomputable section

theorem initial_disturbance (A ε : ℝ) :
    energy (stateDifference (initial A ε) (Wave.cosine shear A)) = ε^2/2 := by
  rw [show stateDifference (initial A ε) (Wave.cosine shear A) = Wave.cosine kick ε from
    Subtype.ext (add_sub_cancel_left _ _), SlowMode.l2]
  change (∑' p, ‖Wave.rows kick ((ε:ℂ)/2) p‖^2) = _
  rw [tsum_eq_sum (s := {kick.k,-kick.k})
    (fun p hp => by rw [Wave.rows_off kick _ hp]; simp),
    Finset.sum_pair kick.ne_neg, Wave.rows_pos, Wave.rows_neg, norm_smul, norm_smul, norm_star,
    kick_norm]
  norm_num [div_pow, sq_abs]
  ring

theorem control {ε t : ℝ} (ht : 0 ≤ t) (hT : t ≤ 1/8)
    (live : before (PeriodicIVP.flow.limit (initial 20 ε)) t) :
    energy (stateDifference (PeriodicIVP.flow.value (initial 20 ε) t)
      (Wave.cosine shear (20 * exp (-4*t)))) ≤ 28 * ε^2 := by
  let x := initial 20 ε
  let y := Wave.cosine shear 20
  let U := fun r => hilbert3 (PeriodicIVP.flow.value x r)
  let V := fun r => hilbert3 (PeriodicIVP.flow.value y r)
  let E := fun r => ‖unweight (U r - V r)‖^2
  have same (r : ℝ) : E r = energy (stateDifference (PeriodicIVP.flow.value x r)
      (PeriodicIVP.flow.value y r)) := by
    apply congrArg (· ^ 2)
    apply unweight_norm (stateDifference (PeriodicIVP.flow.value x r)
      (PeriodicIVP.flow.value y r)).property.1.1
    intro k
    change weighted 3 _ k - weighted 3 _ k = weighted 3 (_ - _) k
    simp [weighted,smul_sub]
  have ly := (shear_coast 20 ht).1.2
  have ec : ContinuousOn E (Icc 0 t) :=
    (unweight.continuous.comp_continuousOn ((PeriodicIVP.flow.continuous3 x t ht live).sub
      (PeriodicIVP.flow.continuous3 y t ht ly))).norm.pow 2
  have rate (r : ℝ) (hr : r ∈ Ico 0 t) :
      ∃ D, HasDerivWithinAt E D (Ici r) r ∧ D ≤ 40 * exp (-4*r) * E r := by
    obtain ⟨d,hd,hb⟩ := work_rate x y hr.1 (fun _ h => hr.2.trans (live _ h))
      (fun _ h => hr.2.trans (ly _ h)) (shear_coast 20 hr.1).2
    rw [abs_of_pos (by positivity), ← mul_assoc, show (2:ℝ)*20 = 40 by norm_num] at hb
    exact ⟨d,hd,hb⟩
  choose! d hd bound using rate
  have e0 : E 0 = ε^2/2 := by
    rw [same,PeriodicIVP.flow.initial,PeriodicIVP.flow.initial]
    exact initial_disturbance 20 ε
  let L := fun r : ℝ => 10 * (1 - exp (-4*r))
  have deriv (r : ℝ) : HasDerivAt (fun s => exp (-L s))
      (exp (-L r) * (-(40 * exp (-4*r)))) r := by
    convert! (((((hasDerivAt_id' r).const_mul (-4)).exp.const_sub 1).const_mul 10).neg.exp) using 1
    simp [L]
    ring
  have est := SlowMode.decrease ht (f := fun r => exp (-L r) * E r)
    (d := fun r => exp (-L r) * (d r - 40 * exp (-4*r) * E r))
    ((by unfold L; fun_prop : Continuous (fun r : ℝ => exp (-L r))).continuousOn.mul ec)
    (fun r hr => by
      convert! ((deriv r).hasDerivWithinAt.mul (hd r hr)) using 1
      ring)
    (fun r hr => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (bound r hr)))
  rw [e0,show L 0 = 0 by simp [L],neg_zero,exp_zero,one_mul,exp_neg,
    inv_mul_le_iff₀ (exp_pos _),same,
    show PeriodicIVP.flow.value y t = _ from (shear_coast 20 ht).2] at est
  apply est.trans
  have decay : 3/5 ≤ exp (-4*t) := by
    rw [neg_mul,exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
    apply (sq_le_sq₀ (exp_pos _).le (by norm_num)).mp
    rw [sq,← exp_add]
    exact (exp_le_exp.mpr (by linarith : 4*t + 4*t ≤ 1)).trans
      (exp_one_lt_d9.le.trans (by norm_num))
  have small : exp (L t) ≤ 56 := by
    calc
      _ ≤ exp (4 * 1) := exp_le_exp.mpr (by unfold L; linarith)
      _ = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (2.72:ℝ)^4 := pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le.trans (by norm_num)) _
      _ ≤ _ := by norm_num
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg ε)]

theorem nonlinear (v : State) (k : Lattice) :
    ‖bilinear v.val v.val k‖ ≤ length k * energy v := by
  have h := lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
  have a : Summable (fun p => ‖v.val p‖^2) := by simpa [regular,profile] using h
  have b : Summable (fun p => ‖v.val (k-p)‖^2) := (Equiv.subLeft k).summable_iff.mpr a
  have c (p : Lattice) : ‖v.val p‖ * ‖v.val (k-p)‖ ≤
      (‖v.val p‖^2 + ‖v.val (k-p)‖^2) * (1/2) := by
    nlinarith [sq_nonneg (‖v.val p‖ - ‖v.val (k-p)‖)]
  have d := (a.add b).mul_right (1/2)
  have sum := Summable.of_nonneg_of_le (fun _ => by positivity) c d
  apply (LocalH3.pointwise h h v.property.1.2.2 k).trans
  apply mul_le_mul_of_nonneg_left _ (by unfold length; positivity)
  rw [SlowMode.l2]
  apply (sum.tsum_le_tsum c d).trans_eq
  have e : (∑' p, ‖v.val (k - p)‖^2) = ∑' p, ‖v.val p‖^2 :=
    (Equiv.subLeft k).tsum_eq (fun p => ‖v.val p‖^2)
  rw [tsum_mul_right,a.tsum_add b,e]
  ring

theorem errors {ε t : ℝ} (ht : 0 ≤ t) (hT : t ≤ 1/8)
    (live : before (PeriodicIVP.flow.limit (initial 20 ε)) t) :
    let v := PeriodicIVP.flow.value (initial 20 ε) t
    let w := stateDifference v (Wave.cosine shear (20 * exp (-4*t)))
    |a (bilinear w.val w.val)| ≤ 56 * ε^2 ∧ |b (bilinear w.val w.val)| ≤ 700 * ε^2 := by
  intro v w
  have budget : energy w ≤ 28 * ε^2 := control ht hT live
  have side (k : Lattice) (hk : length k ≤ 5/2) :
      |(bilinear w.val w.val k 1).im| ≤ 70 * ε^2 := by
    apply ((Complex.abs_im_le_norm _).trans ((PiLp.norm_apply_le _ _).trans (nonlinear w k))).trans
    exact (mul_le_mul hk budget (energy_nn w) (by norm_num)).trans_eq (by ring)
  have up := side (1,2,0) (by
    rw [← sq_le_sq₀ (by unfold length; positivity) (by norm_num)]
    norm_num [length, vector, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,Matrix.cons_val_two])
  have lo := side (1,-2,0) (by
    rw [← sq_le_sq₀ (by unfold length; positivity) (by norm_num)]
    norm_num [length, vector, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,Matrix.cons_val_two])
  constructor
  · have h := (Complex.abs_re_le_norm _).trans ((PiLp.norm_apply_le _ 1).trans (nonlinear w kick.k))
    rw [kick_length,one_mul] at h
    rw [a,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [sq_nonneg ε]
  · rw [b,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 5)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add up lo))
      (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring)

end
end APulso.Trip
