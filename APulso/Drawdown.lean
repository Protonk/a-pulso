import APulso.DrawdownInput
import APulso.DrawdownLattice

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Filter Topology
open scoped InnerProductSpace
noncomputable section

/-- Total nonlinear supply from the rows doing negative work. -/
def drawdown (u : State) : ℝ := ∑' k, max (-rowWork u k) 0

theorem drawdown_nn (u : State) : 0 ≤ drawdown u :=
  tsum_nonneg (fun _ => le_max_right ..)

theorem drawdown_sum (u : State) :
    HasSum (fun k => max (-rowWork u k) 0) (drawdown u) := by
  exact (Summable.of_nonneg_of_le (fun _ => le_max_right ..) (fun k =>
    max_le (neg_le_abs _) (abs_nonneg _)) (rowWork_sum_zero u).1.abs).hasSum

theorem positive_work_sum (u : State) :
    HasSum (fun k => max (rowWork u k) 0) (drawdown u) := by
  have h := (drawdown_sum u).add ((rowWork_sum_zero u).1.hasSum)
  rw [(rowWork_sum_zero u).2,add_zero] at h
  exact h.congr_fun (fun k => by simp only [max_def]; split_ifs <;> linarith)

/-- Charge half the viscous loss first. On the rows where this fails,
the amplitude obeys r² x ≤ 2 y and the positive work can pay for
the remaining contribution together with the squared input. -/
private theorem row_cost {w x y r ε : ℝ} (h : w ≤ x*y)
    (hx : 0 ≤ x) (he : 0 < ε) :
    r^2*w ≤ r^2*r^2*x^2 / 2 + ε * max w 0 + (r*y)^2 / (2*ε) := by
  have charge := mul_nonneg he.le (le_max_right w 0)
  have rem : 0 ≤ (r*y)^2 / (2*ε) := by positivity
  by_cases small : w ≤ r^2*x^2/2
  · linarith [mul_le_mul_of_nonneg_left small (sq_nonneg r)]
  have xp : 0 < x := lt_of_le_of_ne hx (by intro e; rw [← e] at h small; simp at h small; linarith)
  have low : r^2*x ≤ 2*y := by
    apply le_of_mul_le_mul_right _ xp
    nlinarith only [h,small]
  have big : 0 < w := lt_of_le_of_lt (by positivity) (lt_of_not_ge small)
  have cap : r^2*w ≤ 2*y^2 := by
    have yp := pos_of_mul_pos_right (big.trans_le h) hx
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg r)).trans (by
      linarith only [mul_le_mul_of_nonneg_right low yp.le])
  have sq : 0 ≤ (r^2-2*ε)^2 * w := mul_nonneg (sq_nonneg _) big.le
  have aux : r^2*w ≤ ε * w + (r*y)^2 / (2*ε) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [sq,mul_le_mul_of_nonneg_left cap (sq_nonneg r)]
  rw [max_eq_left big.le]
  linarith only [aux,show 0 ≤ r^2*r^2*x^2 by positivity]


private theorem cost_sum (u : State) (ε : ℝ) (he : 0 < ε) :
    production u ≤ loss u / 2 + ε * drawdown u + 16 * loss u * wiener u.val ^ 2 / (2*ε) := by
  have hw : ∀ k : Lattice, 0 ≤ length k ^ 2 ∧ length k ^ 2 ≤ length k ^ 2 :=
    fun _ => ⟨sq_nonneg _,le_rfl⟩
  let B := bilinear u.val u.val
  have h : Summable (fun k => profile 1 B k ^ 2) :=
    lower_order (nonlinear_legal u).1 (by decide : 1 ≤ 3)
      (bilinear_regular u.property.1.1 u.property.1.1
        (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)
        (lower_order u.property.1.1 (by decide : 4 ≤ 5) u.property.2))
  apply le_trans _ (add_le_add_right
    (div_le_div_of_nonneg_right (nonlinear_slope u) (by positivity : 0 ≤ 2*ε))
    (loss u / 2 + ε * drawdown u))
  apply hasSum_le _ (transfer_summable hw u).hasSum
    ((((dissipation_summable hw u).hasSum.div_const 2).add
      ((positive_work_sum u).mul_left ε)).add (h.hasSum.div_const (2*ε)))
  intro k
  have hwk : rowWork u k ≤ ‖u.val k‖ * ‖B k‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm ..)
  simpa only [profile,pow_one,mul_assoc] using!
    row_cost hwk (norm_nonneg _) he (r := length k)

/-- Instantaneous slope growth requires nonlinear work supplied by
shrinking rows. The estimate uses the aggregate negative work, so
opposite signs at distinct keys do not cancel in this measurement. -/
theorem drawdown_bound (u : State) :
    production u - loss u ≤ 24920064 * slopeSize u * drawdown u ^ 2 := by
  have hd := drawdown_nn u
  have hl : 0 ≤ loss u := by rw [loss_eq]; positivity
  have hs : 0 ≤ slopeSize u := sq_nonneg _
  have aux (δ : ℝ) (hδ : 0 < δ) :
      production u ≤ loss u / 2 + (32 * wiener u.val ^ 2 + δ) * drawdown u + loss u / 4 := by
    apply (cost_sum u _ (by positivity : 0 < 32 * wiener u.val ^ 2 + δ)).trans
    apply add_le_add_right
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hl hδ.le]
  have cap : production u ≤ loss u / 2 + (32 * wiener u.val ^ 2 + 0) * drawdown u + loss u / 4 := by
    have lim : Tendsto (fun δ : ℝ => loss u / 2 + (32 * wiener u.val ^ 2 + δ) * drawdown u + loss u / 4)
        (𝓝[>] 0) (𝓝 (loss u / 2 + (32 * wiener u.val ^ 2 + 0) * drawdown u + loss u / 4)) :=
      (by fun_prop : Continuous (fun δ : ℝ => loss u / 2 + (32 * wiener u.val ^ 2 + δ) * drawdown u + loss u / 4)).continuousWithinAt
    exact ge_of_tendsto lim (mem_of_superset self_mem_nhdsWithin (fun δ hδ => aux δ hδ))
  rw [add_zero] at cap
  have x := mul_le_mul_of_nonneg_right (wiener_interpolation u) hd
  have y := sq_nonneg (Real.sqrt (loss u) / 2 - 4992 * Real.sqrt (slopeSize u) * drawdown u)
  rw [sub_sq,div_pow,mul_pow,mul_pow,Real.sq_sqrt hl,Real.sq_sqrt hs] at y
  linarith only [x,y,cap]

end
end APulso.Brocot
