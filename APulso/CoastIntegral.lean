import APulso.KickOrders

/-! A weighted integral of each transfer row. At odd order 2n+1, the
weight matches the heat rate at row zero. The integrated equation there
determines an odd exponential moment of the original profile. -/

namespace APulso.Nine.Coast
open Set MeasureTheory DrivenRows
noncomputable section

/-- Exponential weighting over the original replay interval. -/
def weighted (s H q : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in s..H, Real.exp (q*(t-s)) * f t

/-- Integration of a heat response against an exponential. The endpoint
term remains meaningful even at the matching rate q = r. -/
theorem weighted_response {f : ℝ → ℝ} (cf : Continuous f) (s H q r : ℝ) :
    Real.exp (q*(H-s)) * response r s H f +
      (r-q) * weighted s H q (fun t => response r s t f) = weighted s H q f := by
  let w t := Real.exp (q*(t-s))
  let y t := response r s t f
  have cw : Continuous w := by unfold w; fun_prop
  have cy : Continuous y := response_continuous _ _ cf
  have dw (t : ℝ) : HasDerivAt w (w t * q) t := by
    simpa [w] using (((hasDerivAt_id' t).sub_const s).const_mul q).exp
  have d (t : ℝ) : HasDerivAt (fun x => w x * y x)
      (w t * f t - (r-q) * (w t * y t)) t := by
    apply ((dw t).mul (response_deriv r s cf t)).congr_deriv
    unfold y
    ring
  have cf' : IntervalIntegrable (fun t => w t * f t) volume s H :=
    (cw.mul cf).intervalIntegrable s H
  have cy' : IntervalIntegrable (fun t => (r-q) * (w t * y t)) volume s H :=
    ((cw.mul cy).const_mul (r-q)).intervalIntegrable s H
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := s) (b := H) (fun x _ => d x) (cf'.sub cy')
  rw [intervalIntegral.integral_sub cf' cy', intervalIntegral.integral_const_mul,
    show y s = 0 by simp [y,response], mul_zero, sub_zero] at eq
  exact eq_sub_iff_add_eq.mp eq.symm

variable {h : ℝ → ℝ} {s H : ℝ}

/-- The weight at order k is shifted by k units to offset the
decaying horizontal shear in the transfer step. -/
def rowIntegral (h : ℝ → ℝ) (s H : ℝ) (n k : ℕ) (m : ℤ) : ℝ :=
  weighted s H ((k:ℝ) - 2*n) (order h s k m)

private theorem weighted_input (h : ℝ → ℝ) (s H : ℝ) (n : ℕ) :
    weighted s H ((0:ℝ)-2*n) (input h s) =
      weighted s H (-(2*(n:ℝ)+1)) h / 4 := by
  unfold weighted
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [input]
  rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add]
  ring_nf

private theorem weighted_transfer (ch : Continuous h) (s H : ℝ) (n k : ℕ) (m : ℤ) :
    weighted s H (((k+1:ℕ):ℝ)-2*n) (transfer s (order h s k) m) =
      (rowIntegral h s H n k (m-1) + rowIntegral h s H n k (m+1)) / 2 := by
  have c (i : ℤ) : Continuous (fun t => Real.exp (((k:ℝ)-2*n)*(t-s)) * order h s k i t) :=
    Continuous.mul (by fun_prop) (order_cont ch s k i)
  unfold rowIntegral weighted
  rw [← intervalIntegral.integral_add ((c _).intervalIntegrable s H)
    ((c _).intervalIntegrable s H), ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [transfer]
  rw [← mul_assoc, ← Real.exp_add]
  push_cast
  ring_nf

private theorem start (ch : Continuous h) (n : ℕ) (m : ℤ) (hm : m = 1 ∨ m = -1)
    (zero : order h s 0 m H = 0) :
    (1+(m:ℝ)^2 - ((0:ℝ) - 2*n)) * rowIntegral h s H n 0 m =
      weighted s H (-(2*(n:ℝ)+1)) h / 4 := by
  have eq : order h s 0 m = fun t => response (1+(m:ℝ)^2) s t (input h s) := by
    funext t
    rw [order,if_pos hm]
  have c : Continuous (input h s) := by unfold input; fun_prop
  have id := weighted_response c s H ((0:ℝ) - 2*n) (1+(m:ℝ)^2)
  rw [order,if_pos hm] at zero
  rw [zero,mul_zero,zero_add,weighted_input] at id
  rw [rowIntegral,eq,Nat.cast_zero]
  exact id

theorem step (ch : Continuous h) (n k : ℕ) (m : ℤ) (zero : order h s (k+1) m H = 0) :
    (1+(m:ℝ)^2 - (((k+1:ℕ):ℝ) - 2*n)) * rowIntegral h s H n (k+1) m =
      (rowIntegral h s H n k (m-1) + rowIntegral h s H n k (m+1)) / 2 := by
  have id := weighted_response (transfer_cont (s := s) (order_cont ch s k) m)
    s H (((k+1:ℕ):ℝ)-2*n) (1+(m:ℝ)^2)
  rw [order] at zero
  rw [zero,mul_zero,zero_add,weighted_transfer ch] at id
  exact id

private def near (k : ℕ) : ℤ := if k%2 = 0 then 1 else 0

/-- A nonzero odd moment sends a strictly signed contribution along
the alternating path through rows one and zero. The other paths
cannot oppose it since all divisors are positive through order 2n. -/
private theorem propagate (ch : Continuous h) (n : ℕ)
    (zero : ∀ (k : ℕ) (m : ℤ), k + m.natAbs ≤ 2*n+1 → order h s k m H = 0)
    {M : ℝ} (value : M = weighted s H (-(2*(n:ℝ)+1)) h / 4) (nz : M ≠ 0)
    (k : ℕ) (hk : k ≤ 2*n) (m : ℤ) (reach : k + m.natAbs ≤ 2*n+1) :
    0 ≤ M * rowIntegral h s H n k m ∧
      (m = near k → 0 < M * rowIntegral h s H n k m) := by
  induction k generalizing m with
  | zero =>
    by_cases hm : m = 1 ∨ m = -1
    · have pos : 0 < 1+(m:ℝ)^2 - ((0:ℝ) - 2*n) := by
        linarith [sq_nonneg (m:ℝ), Nat.cast_nonneg (α := ℝ) n]
      have sp : 0 < M * rowIntegral h s H n 0 m := by
        apply (mul_pos_iff_of_pos_left pos).mp
        rw [mul_left_comm, start ch n m hm (zero 0 m reach), ← value]
        exact mul_self_pos.mpr nz
      exact ⟨sp.le,fun _ => sp⟩
    have eq : order h s 0 m = fun _ => 0 := by funext t; rw [order,if_neg hm]
    have ne : m ≠ near 0 := fun e => hm (.inl e)
    simp [rowIntegral,eq,weighted,ne]
  | succ k ih =>
    have le : (((k+1:ℕ):ℝ)) ≤ 2*n := by exact_mod_cast hk
    have pos : 0 < 1+(m:ℝ)^2 - (((k+1:ℕ):ℝ) - 2*n) := by
      linarith [sq_nonneg (m:ℝ)]
    have left := ih (by omega) (m-1) (by omega)
    have right := ih (by omega) (m+1) (by omega)
    have eq := step ch n k m (zero _ m reach)
    constructor
    · apply (mul_nonneg_iff_of_pos_left pos).mp
      rw [mul_left_comm, eq, ← mul_div_assoc, mul_add]
      exact div_nonneg (add_nonneg left.1 right.1) (by norm_num)
    intro hm
    apply (mul_pos_iff_of_pos_left pos).mp
    rw [mul_left_comm, eq, ← mul_div_assoc, mul_add]
    apply div_pos _ (by norm_num)
    have one : m-1 = near k ∨ m+1 = near k := by
      unfold near at hm ⊢
      split_ifs at * <;> omega
    rcases one with h|h
    · exact add_pos_of_pos_of_nonneg (left.2 h) right.1
    exact add_pos_of_nonneg_of_pos left.1 (right.2 h)

end
end APulso.Nine.Coast

namespace APulso.Nine
open Coast MeasureTheory

/-- Only terminal rows that can reach row zero by order 2n+1 are
needed to determine the odd exponential moment of index n. -/
theorem odd_moment_of_near_orders {h : ℝ → ℝ} {s H : ℝ} (ch : Continuous h) (n : ℕ)
    (zero : ∀ (k : ℕ) (m : ℤ), k + m.natAbs ≤ 2*n+1 → order h s k m H = 0) :
    (∫ t in s..H, Real.exp (-(2*(n:ℝ)+1)*(t-s)) * h t) = 0 := by
  change weighted s H (-(2*(n:ℝ)+1)) h = 0
  by_contra bad
  have nz := div_ne_zero bad (by norm_num : (4:ℝ) ≠ 0)
  have sig := propagate ch n zero rfl nz (2*n) le_rfl
  have one := (sig 1 (by omega)).2 (by simp [near])
  have pos := add_pos_of_nonneg_of_pos (sig (-1) (by omega)).1 one
  have vanish := step ch n (2*n) 0 (zero _ 0 (by omega))
  norm_num at vanish
  apply pos.ne'
  rw [← mul_add]
  have z : rowIntegral h s H n (2*n) (-1) + rowIntegral h s H n (2*n) 1 = 0 := by
    linarith
  rw [z,mul_zero]

/-- All terminal rows through order 2n+1 determine the odd exponential
moment of index n. The vanishing form applies to profile differences. -/
theorem odd_moment_of_orders {h : ℝ → ℝ} {s H : ℝ} (ch : Continuous h) (n : ℕ)
    (zero : ∀ k ≤ 2*n+1, ∀ m, order h s k m H = 0) :
    (∫ t in s..H, Real.exp (-(2*(n:ℝ)+1)*(t-s)) * h t) = 0 :=
  odd_moment_of_near_orders ch n fun k m reach => zero k (by omega) m

end APulso.Nine
