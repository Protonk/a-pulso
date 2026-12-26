import APulso.ThreadPolynomial
import APulso.RowBalance
import Toromi.GlobalControlTime

/-! A pair of backward weights pays for transport between all the
Fourier rows. The accumulated amount sent by each row is shared equally
between its two neighbors. Boundedness suffices to sum the transfers. -/

namespace APulso.Thread
open Toromi Toromi.GlobalControl Nine Real Set
noncomputable section

private def W (m : ℤ) (x : ℝ) := if m % 2 = 0 then v x else u x
private def dW (m : ℤ) (x : ℝ) := if m % 2 = 0 then dv x else du x

private def C (m : ℤ) (x : ℝ) := q x * W (m+1) x

private theorem W_cont (m : ℤ) : Continuous (W m) := by
  unfold W
  split_ifs <;> simp only [u,v] <;> fun_prop

private theorem C_cont (m : ℤ) : Continuous (C m) := by
  exact Continuous.mul (by unfold q; fun_prop) (W_cont _)

private theorem clock {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) : 1-t ∈ Icc 0 (1/2:ℝ) :=
  ⟨by linarith [ht.2],by linarith [ht.1]⟩

private theorem W_deriv (m : ℤ) (t : ℝ) :
    HasDerivAt (fun y => W m (1-y)) (-dW m (1-t)) t := by
  have d := (hasDerivAt_id' t).const_sub 1
  by_cases h : m % 2 = 0
  · simpa [W,dW,h,Function.comp_def] using (v_deriv (1-t)).comp t d
  simpa [W,dW,h,Function.comp_def] using (u_deriv (1-t)).comp t d

private theorem W_nn (m : ℤ) {x : ℝ} (hx : x ∈ Icc 0 (1/2:ℝ)) : 0 ≤ W m x := by
  unfold W
  split
  · exact v_nn _ hx
  exact u_nn _ hx

private theorem W_bound (m : ℤ) {x : ℝ} (hx : x ∈ Icc 0 (1/2:ℝ)) :
    C m x ≤ dW m x + (m:ℝ)^2 * W m x := by
  by_cases h : m % 2 = 0
  · simp only [C,dW,W,if_pos h,if_neg (show (m+1)%2 ≠ 0 by omega)]
    exact (v_bound x hx).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (v_nn _ hx)))
  simp only [C,dW,W,if_neg h,if_pos (show (m+1)%2 = 0 by omega)]
  have one : 1 ≤ (m:ℝ)^2 := by
    rcases show m ≤ -1 ∨ 1 ≤ m by omega with l|r
    · nlinarith only [show (m:ℝ) ≤ -1 by exact_mod_cast l]
    · nlinarith only [show 1 ≤ (m:ℝ) by exact_mod_cast r]
  exact (u_bound x hx).trans (add_le_add le_rfl (le_mul_of_one_le_left (u_nn _ hx) one))

private theorem W_source (m : ℤ) (x : ℝ) :
    W m x * ‖direction m‖ = u x * ‖direction m‖ := by
  by_cases h : m = 1 ∨ m = -1
  · rcases h with rfl | rfl <;> norm_num [W]
  simp [direction,h]

private theorem weight_zero (m : ℤ) : W m 0 = weight m := by
  simp [W,weight,u,v]

private theorem W_transport (m : ℤ) {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1)
    {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    W m (1-t) * (2 * exp (-(t-1/2)) * (l+r)) ≤
      (C (m-1) (1-t)*l + C (m+1) (1-t)*r)/2 := by
  have b := q_bound _ (clock ht)
  rw [show 1-t-1/2 = -(t-1/2) by ring] at b
  have c : W (m+1+1) (1-t) = W m (1-t) := by
    simp [W,show (m+1+1)%2 = m%2 by omega]
  rw [C,C,sub_add_cancel,c]
  linarith only [mul_le_mul_of_nonneg_left b (mul_nonneg (W_nn m (clock ht)) (add_nonneg hl hr))]

variable {b : ℝ → ℝ} {X : ℤ → ℝ → ℝ}

private def flux (X : ℤ → ℝ → ℝ) (m : ℤ) (t : ℝ) := C m (1-t) * X m t

private def sent (X : ℤ → ℝ → ℝ) (m : ℤ) := ∫ t in (1/2:ℝ)..1, flux X m t

private def cost (b : ℝ → ℝ) := ∫ t in (1/2:ℝ)..1, u (1-t) * b t

private theorem flux_cont (cx : ∀ m, ContinuousOn (X m) (Icc (1/2:ℝ) 1)) (m : ℤ) :
    ContinuousOn (flux X m) (Icc (1/2:ℝ) 1) :=
  ((C_cont m).comp_continuousOn (show ContinuousOn (fun t : ℝ => 1-t) _ by fun_prop)).mul (cx m)

private theorem sent_bound (cx : ∀ m, ContinuousOn (X m) (Icc (1/2:ℝ) 1))
    (bounded : ∃ M : ℝ, ∀ m, ∀ t ∈ Icc (1/2:ℝ) 1, X m t ≤ M) :
    BddAbove (Set.range (sent X)) := by
  obtain ⟨M,bnd⟩ := bounded
  let g (t : ℝ) := q (1-t) * (u (1-t)+v (1-t)) * |M|
  have cg : Continuous g := by unfold g q u v; fun_prop
  refine ⟨∫ t in (1/2:ℝ)..1, g t, ?_⟩
  rintro _ ⟨m,rfl⟩
  have ord : (1/2:ℝ) ≤ 1 := by norm_num
  apply intervalIntegral.integral_mono_on ord ((flux_cont cx m).intervalIntegrable_of_Icc ord)
    (cg.intervalIntegrable _ _)
  intro t ht
  change C m (1-t)*X m t ≤ q (1-t) * (u (1-t) + v (1-t))*|M|
  have left : W (m+1) (1-t) ≤ u (1-t)+v (1-t) := by
    unfold W
    split
    · exact le_add_of_nonneg_left (u_nn _ (clock ht))
    exact le_add_of_nonneg_right (v_nn _ (clock ht))
  have qpos := q_nn _ (clock ht)
  apply (mul_le_mul_of_nonneg_left ((bnd m t ht).trans (le_abs_self M))
    (mul_nonneg qpos (W_nn (m+1) (clock ht)))).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left left qpos) (abs_nonneg _)

private theorem row_cost (cb : Continuous b)
    (cx : ∀ m, ContinuousOn (X m) (Icc (1/2:ℝ) 1))
    (nn : ∀ m, ∀ t ∈ Icc (1/2:ℝ) 1, 0 ≤ X m t)
    (init : ∀ m, X m (1/2) = 0)
    (law : ∀ m, ∀ t ∈ Ico (1/2:ℝ) 1, ∃ d : ℝ,
      HasDerivWithinAt (X m) d (Ici t) t ∧
      d ≤ -(m:ℝ)^2 * X m t + 2*exp (-(t-1/2))*(X (m-1) t + X (m+1) t) +
        b t * ‖direction m‖)
    (m : ℤ) :
    weight m * X m 1 ≤ (sent X (m-1) + sent X (m+1))/2 - sent X m +
      cost b * ‖direction m‖ := by
  have ord : (1/2:ℝ) ≤ 1 := by norm_num
  have wu : Continuous (fun t : ℝ => u (1-t) * b t) :=
    Continuous.mul (by unfold u; fun_prop) cb
  have co := flux_cont cx
  have cs : ContinuousOn (fun t => (flux X (m-1) t + flux X (m+1) t)/2 -
      flux X m t + u (1-t) * b t * ‖direction m‖) (Icc (1/2:ℝ) 1) :=
    ((((co _).add (co _)).div_const 2).sub (co _)).add (wu.continuousOn.mul_const _)
  have cw : ContinuousOn (fun t => W m (1-t)*X m t) (Icc (1/2:ℝ) 1) :=
    ((W_cont m).comp_continuousOn (by fun_prop)).mul (cx m)
  have res := integrate_upper ord cw cs (by
    intro t ht
    obtain ⟨d,hd,bound⟩ := law m t ht
    refine ⟨_,(W_deriv m t).hasDerivWithinAt.mul hd,?_⟩
    have hit : t ∈ Icc (1/2:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    unfold flux
    linarith only [mul_le_mul_of_nonneg_left bound (W_nn m (clock hit)),
      W_transport m hit (nn (m-1) t hit) (nn (m+1) t hit),
      mul_le_mul_of_nonneg_right (W_bound m (clock hit)) (nn m t hit),
      congrArg (fun c => c * b t) (W_source m (1-t))])
  have fi (i : ℤ) : IntervalIntegrable (flux X i) MeasureTheory.volume (1/2) 1 :=
    (co i).intervalIntegrable_of_Icc ord
  rw [sub_self,weight_zero,init,mul_zero,zero_add,
    intervalIntegral.integral_add
      ((((fi (m-1)).add (fi (m+1))).div_const 2).sub (fi m))
      ((wu.intervalIntegrable _ _).mul_const ‖direction m‖),
    intervalIntegral.integral_sub (((fi (m-1)).add (fi (m+1))).div_const 2) (fi m),
    intervalIntegral.integral_div,intervalIntegral.integral_add (fi (m-1)) (fi (m+1)),
    intervalIntegral.integral_mul_const] at res
  exact res

/-- Weighted terminal error for the full chain after subtracting the
direct contribution D from the two driven rows. -/
theorem transfer_budget {R : ℤ → ℝ} {D : ℝ} (cb : Continuous b)
    (cx : ∀ m, ContinuousOn (X m) (Icc (1/2:ℝ) 1))
    (nn : ∀ m, ∀ t ∈ Icc (1/2:ℝ) 1, 0 ≤ X m t)
    (bounded : ∃ M : ℝ, ∀ m, ∀ t ∈ Icc (1/2:ℝ) 1, X m t ≤ M)
    (init : ∀ m, X m (1/2) = 0)
    (law : ∀ m, ∀ t ∈ Ico (1/2:ℝ) 1, ∃ d : ℝ,
      HasDerivWithinAt (X m) d (Ici t) t ∧
      d ≤ -(m:ℝ)^2 * X m t + 2*exp (-(t-1/2))*(X (m-1) t + X (m+1) t) +
        b t * ‖direction m‖)
    (final : ∀ m, X m 1 = R m + D * ‖direction m‖)
    (rn : ∀ m, 0 ≤ R m) :
    ∑' m, weight m * R m ≤ 2*((∫ t in (1/2:ℝ)..1, u (1-t) * b t)-D) := by
  apply row_balance (C := cost b - D)
    (fun i => mul_nonneg (by unfold weight; split <;> norm_num) (rn i)) (sent_bound cx bounded)
  intro i
  have r := row_cost cb cx nn init law i
  rw [final] at r
  by_cases h : i = 1 ∨ i = -1
  · rcases h with rfl | rfl <;> norm_num [direction,weight] at r ⊢ <;> linarith
  simpa [direction,h,(not_or.mp h).1,(not_or.mp h).2] using r

end
end APulso.Thread
