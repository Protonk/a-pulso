import APulso.KickOrders

/-! Differentiating the input to a decaying wind. Each transport introduces
one more exponential, so at order n the shifted derivative is D + n + 1. -/

namespace APulso.Nine
open DrivenRows Real
noncomputable section

variable {a b : ℝ → ℝ} {s : ℝ}

/-- Move a shifted derivative through a heat response with zero initial input. -/
theorem response_shift {c : ℝ} (ha : Continuous a) (hb : Continuous b)
    (d : ∀ t, HasDerivAt a (b t - c * a t) t) (h : a s = 0) (r t : ℝ) :
    response r s t b = a t + (c - r) * response r s t a := by
  let F x := exp (r*(x-t)) * a x
  have D (x : ℝ) : HasDerivAt F
      (exp (r*(x-t)) * b x - (c-r) * (exp (r*(x-t)) * a x)) x := by
    apply ((((hasDerivAt_id' x).sub_const t).const_mul r).exp.mul (d x)).congr_deriv
    ring
  have cf : Continuous (fun x => exp (r*(x-t)) * b x) := by fun_prop
  have cg : Continuous (fun x => (c-r) * (exp (r*(x-t)) * a x)) := by fun_prop
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => D x) ((cf.intervalIntegrable s t).sub (cg.intervalIntegrable s t))
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at eq
  apply sub_eq_iff_eq_add.mp
  simpa only [F, h, mul_zero, sub_self, exp_zero, one_mul, sub_zero, response] using eq

private theorem shifted {c : ℝ} (ha : Continuous a) (hb : Continuous b)
    (d : ∀ t, HasDerivAt a (b t - c * a t) t) (h : a s = 0) (r t : ℝ) :
    HasDerivAt (fun x => response r s x a)
      (response r s t b - c * response r s t a) t := by
  apply (response_deriv r s ha t).congr_deriv
  rw [response_shift ha hb d h]
  ring

/-- The response to the differentiated profile at every order and every row.
The input vanishes at the kick, removing the lower boundary term. -/
theorem order_deriv (d : ∀ t, HasDerivAt a (b t) t) (cb : Continuous b)
    (h : a s = 0) (n : ℕ) (m : ℤ) (t : ℝ) :
    HasDerivAt (order a s n m)
      (order b s n m t - (n+1:ℝ) * order a s n m t) t := by
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have dp (x : ℝ) := (((hasDerivAt_id' x).sub_const s).neg).exp
  induction n generalizing m t with
  | zero =>
    by_cases drive : m = 1 ∨ m = -1
    · have id (u : ℝ → ℝ) : order u s 0 m =
          fun x => response (1+(m:ℝ)^2) s x (input u s) := by
        funext x; rw [order,if_pos drive]
      rw [id,id]
      apply shifted (by unfold input; fun_prop) (by unfold input; fun_prop) _ (by simp [input,h])
      intro x
      apply (((dp x).mul (d x)).div_const 4).congr_deriv
      simp only [input, Nat.cast_zero, Pi.neg_apply]
      ring
    · have id (u : ℝ → ℝ) : order u s 0 m = fun _ => 0 := by
        funext x; rw [order,if_neg drive]
      simp only [id,mul_zero,sub_zero]
      exact hasDerivAt_const _ _
  | succ n ih =>
    have id (u : ℝ → ℝ) : order u s (n+1) m =
        fun x => response (1+(m:ℝ)^2) s x (transfer s (order u s n) m) := by
      funext x; rw [order]
    rw [id,id]
    apply shifted (transfer_cont (order_cont ca s n) m) (transfer_cont (order_cont cb s n) m)
      _ (by simp [transfer,order_init])
    intro x
    apply ((dp x).mul (((ih (m-1) x).add (ih (m+1) x)).div_const 2)).congr_deriv
    simp only [transfer,Nat.cast_succ, Pi.neg_apply, Pi.add_apply]
    ring

/-- The terminal update needs only the row and its two neighbors at the
preceding order. No time quadrature or estimate of the tail is needed. -/
theorem order_deriv_step (d : ∀ t, HasDerivAt a (b t) t) (cb : Continuous b)
    (h : a s = 0) (n : ℕ) (m : ℤ) (t : ℝ) :
    order b s (n+1) m t =
      ((n:ℝ)+1-(m:ℝ)^2) * order a s (n+1) m t + transfer s (order a s n) m t := by
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have E := (order_deriv d cb h (n+1) m t).unique
    (response_deriv (1+(m:ℝ)^2) s (transfer_cont (order_cont ca s n) m) t)
  simp only [order,Nat.cast_succ] at E ⊢
  linarith only [E]

end
end APulso.Nine
