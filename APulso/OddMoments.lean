import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Identifying a continuous source from ordinary moments in a change of clock.
Only odd decay rates will be available from the coast experiment. -/

namespace APulso.Nine
open Set MeasureTheory
noncomputable section

variable {s H : ℝ} {f q : ℝ → ℝ}

private theorem polynomial_zero (cf : Continuous f) (cq : Continuous q)
    (mom : ∀ n : ℕ, (∫ t in s..H, q t ^ n * f t) = 0) (p : Polynomial ℝ) :
    (∫ t in s..H, p.eval (q t) * f t) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add, add_mul]
    have c (a : Polynomial ℝ) : Continuous (fun x => a.eval (q x) * f x) :=
      (a.continuous.comp cq).mul cf
    rw [intervalIntegral.integral_add ((c p).intervalIntegrable s H)
      ((c r).intervalIntegrable s H)]
    exact (congrArg₂ (· + ·) hp hr).trans (zero_add _)
  | monomial n a =>
    simp only [Polynomial.eval_monomial, mul_assoc, intervalIntegral.integral_const_mul,
      mom, mul_zero]

/-- A continuous inverse on the range of the clock lets polynomial tests
approximate the source itself. -/
theorem zero_of_clock_moments (st : s < H) (cf : Continuous f) (cq : Continuous q)
    {a b : ℝ} {g : ℝ → ℝ} (cg : ContinuousOn g (Icc a b))
    (range : MapsTo q (Icc s H) (Icc a b)) (inv : LeftInvOn g q (Icc s H))
    (mom : ∀ n : ℕ, (∫ t in s..H, q t ^ n * f t) = 0) : EqOn f 0 (Icc s H) := by
  intro t ht
  change f t = 0
  by_contra ne
  let E := ∫ x in s..H, f x * f x
  let B := ∫ x in s..H, |f x|
  have pe : 0 < E := intervalIntegral.integral_pos st (cf.mul cf).continuousOn
    (fun x _ => mul_self_nonneg _) ⟨t,ht,mul_self_pos.mpr ne⟩
  have pb : 0 < B := intervalIntegral.integral_pos st cf.abs.continuousOn
    (fun x _ => abs_nonneg _) ⟨t,ht,abs_pos.mpr ne⟩
  let δ := E / B / 2
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn a b (fun y => f (g y))
    (cf.comp_continuousOn cg) δ (by unfold δ; positivity)
  have cc : Continuous (fun x => p.eval (q x) * f x) := (p.continuous.comp cq).mul cf
  have c₂ : Continuous (fun x => f x * f x) := cf.mul cf
  have bd : E ≤ δ * B := by
    unfold E B
    rw [← sub_zero (∫ x in s..H, f x * f x), ← polynomial_zero cf cq mom p,
      ← intervalIntegral.integral_sub (c₂.intervalIntegrable s H)
        (cc.intervalIntegrable s H), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on st.le ((c₂.sub cc).intervalIntegrable _ _)
      ((cf.abs.const_mul _).intervalIntegrable _ _)
    intro x hx
    have err := hp (q x) (range hx)
    rw [inv hx, abs_sub_comm] at err
    rw [Pi.sub_apply, ← sub_mul]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right err.le (abs_nonneg _)
  have eq : δ * B = E/2 := by unfold δ; field_simp
  exact (not_lt.mpr bd) (eq.trans_lt (half_lt_self pe))

/-- The odd exponential moments already separate all continuous profiles,
including differences with arbitrarily frequent sign changes. -/
theorem zero_of_odd_moments (st : s < H) (cf : Continuous f)
    (mom : ∀ n : ℕ, (∫ t in s..H,
      Real.exp (-(2*(n:ℝ)+1)*(t-s)) * f t) = 0) : EqOn f 0 (Icc s H) := by
  let w t := Real.exp (-(t-s)) * f t
  let u t := Real.exp (-2*(t-s))
  let g x := s - Real.log x / 2
  have rng : MapsTo u (Icc s H) (Icc (u H) (u s)) := by
    intro x hx
    simp only [u, mem_Icc, Real.exp_le_exp]
    constructor <;> linarith [hx.1,hx.2]
  have c : ContinuousOn g (Icc (u H) (u s)) := by
    exact continuousOn_const.sub ((continuousOn_id.log
      (fun _ hx => ((Real.exp_pos _).trans_le hx.1).ne')).div_const _)
  have inverse : LeftInvOn g u (Icc s H) := by
    intro x _
    simp only [g,u,Real.log_exp]
    ring
  have h (n : ℕ) : (∫ t in s..H, u t ^ n * w t) = 0 := by
    rw [← mom n]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [u,w]
    rw [← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    ring_nf
  have eq := zero_of_clock_moments st (show Continuous w by unfold w; fun_prop)
    (show Continuous u by unfold u; fun_prop) c rng inverse h
  intro x hx
  exact (mul_eq_zero.mp (show Real.exp (-(x-s)) * f x = 0 from eq hx)).resolve_left
    (Real.exp_pos _).ne'

end
end APulso.Nine
