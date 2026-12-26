import APulso.Intrinsic

/-! An action modulus shared by all original arcs with a fixed initial
H³ bound, force bound, horizon and positive terminal discount floor. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure Set
noncomputable section

/-- Toromi's capped Fourier estimate at cap one. -/
theorem wiener_le_hilbert3 (a : State) : wiener a.val ≤ 8 * ‖hilbert3 a‖ := by
  have read : (fun k => PeriodicL2.unweight (hilbert3 a) k) = a.val :=
    funext (PeriodicL2.unweight_modes a.property.1.1 (fun _ => rfl))
  have h := OpeningWeight.cap_size 0 (hilbert3 a)
  rw [read] at h
  simpa only [OpeningWeight.amount, OpeningWeight.weightedRow, OpeningWeight.cap,
    Nat.min_zero, pow_zero, one_mul, wiener] using h

def actionRate (A K H m : ℝ) : ℝ := (8 * ((A + K*H) / m^32))^2

theorem actionRate_nonneg (A K H m : ℝ) : 0 ≤ actionRate A K H m := sq_nonneg _

namespace Arc
variable {v g : ℝ → State} {A K H m s t : ℝ}

/-- The final weight is a lower bound for every prefix weight, so the
same H³ ceiling applies at all earlier times. -/
theorem h3_bound (hv : Arc v (fun x => (g x).val) 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (bound : ∀ x ∈ Icc 0 H, ‖hilbert3 (g x)‖ ≤ K) (hK : 0 ≤ K)
    (start : ‖hilbert3 (v 0)‖ ≤ A) (hm : 0 < m) (floor : m ≤ arcWeight v 0 H)
    {x : ℝ} (hx : x ∈ Icc 0 H) :
    ‖hilbert3 (v x)‖ ≤ (A + K*H) / m^32 := by
  have lower := floor.trans (hv.weight_prefix hx)
  have sub : Icc 0 x ⊆ Icc 0 H := Icc_subset_Icc_right hx.2
  have paid := (hv.restrict le_rfl hx.2).h3_paid hx.1 (cg.mono sub) (fun y hy => bound y (sub hy))
  rw [sub_zero] at paid
  rw [le_div_iff₀ (pow_pos hm _), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le lower 32) (norm_nonneg _)).trans
    (paid.trans (add_le_add start (mul_le_mul_of_nonneg_left hx.2 hK)))

/-- A linear modulus for the original action, independent of the
particular background and of any future choice of intervention. -/
theorem action_modulus (hv : Arc v (fun x => (g x).val) 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (bound : ∀ x ∈ Icc 0 H, ‖hilbert3 (g x)‖ ≤ K) (hK : 0 ≤ K)
    (start : ‖hilbert3 (v 0)‖ ≤ A) (hm : 0 < m) (floor : m ≤ arcWeight v 0 H)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ H) :
    arcAction v t - arcAction v s ≤ actionRate A K H m * (t-s) := by
  have cont : ContinuousOn (fun x => wiener (v x).val ^ 2) (Icc 0 H) :=
    (path_masses hv.regular (fun x _ => (v x).property.1.1) (fun _ _ _ => rfl)).2.1.pow 2
  have sub := Icc_subset_Icc hs ht
  unfold arcAction
  rw [intervalIntegral.integral_interval_sub_left
    ((cont.mono (Icc_subset_Icc_right ht)).intervalIntegrable_of_Icc (hs.trans st))
    ((cont.mono (Icc_subset_Icc_right (st.trans ht))).intervalIntegrable_of_Icc hs)]
  calc
    _ ≤ ∫ _ in s..t, actionRate A K H m := by
      apply intervalIntegral.integral_mono_on st
        ((cont.mono sub).intervalIntegrable_of_Icc st) intervalIntegrable_const
      intro x hx
      have size := hv.h3_bound cg bound hK start hm floor (sub hx)
      exact pow_le_pow_left₀ (tsum_nonneg (fun _ => norm_nonneg _))
        ((wiener_le_hilbert3 _).trans (mul_le_mul_of_nonneg_left size (by norm_num))) 2
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

end Arc
end
end APulso
