import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A derivative budget for descent from infinity in the transverse rows.
Index m starts at zero and denotes row m+1. -/

namespace APulso.Erase
open Set Real Finset
noncomputable section

def scale : ℕ → ℝ
  | 0 => 1
  | n+1 => ((n:ℝ)+512)^2 / 256 * scale n

theorem scale_pos (n : ℕ) : 0 < scale n := by
  induction n with
  | zero => simp [scale]
  | succ n ih => rw [scale]; positivity

private def fac (m : ℕ) : ℝ := m.factorial

private theorem fp (m : ℕ) : 0 < fac m := by unfold fac; positivity
private theorem fs (m : ℕ) : fac (m+1) = (m+1:ℝ)*fac m := by simp [fac,Nat.factorial_succ]

private def ratio (m k : ℕ) := fac m * fac (m+2*k) / fac (m+k)^2

private theorem rp (m k : ℕ) : 0 < ratio m k :=
  div_pos (mul_pos (fp _) (fp _)) (pow_pos (fp _) _)

private theorem row_ratio (m k : ℕ) :
    ratio m k = ((m+k+1:ℝ)^2 / ((m+1)*(m+2*k+1))) * ratio (m+1) k := by
  unfold ratio
  rw [show m+1+2*k = m+2*k+1 by omega,show m+1+k = m+k+1 by omega,
    fs m,fs (m+2*k),fs (m+k)]
  push_cast
  have := fp (m+k)
  field_simp

private theorem order_ratio (m k : ℕ) :
    ratio m (k+1) = ((m+2*k+1:ℝ)*(m+2*k+2)/((m+k+1)^2)) * ratio m k := by
  unfold ratio
  rw [show m+2*(k+1) = m+2*k+1+1 by omega, show m+(k+1) = m+k+1 by omega,
    fs (m+2*k+1),fs (m+2*k),fs (m+k)]
  push_cast
  have := fp (m+k)
  field_simp
  ring

private theorem order_growth (m k : ℕ) :
    ratio m k ≤ ratio m (k+1) ∧ ratio m (k+1) ≤ 4 * ratio m k := by
  rw [order_ratio]
  have h : (0:ℝ) < ((m:ℝ)+k+1)^2 := by positivity
  constructor
  · apply le_mul_of_one_le_left (rp _ _).le
    rw [le_div_iff₀ h]
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) k)]
  · apply mul_le_mul_of_nonneg_right _ (rp _ _).le
    rw [div_le_iff₀ h]
    nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) k)]

def W (m n : ℕ) := scale n * ratio m (n+512)^2

theorem W_pos (m n : ℕ) : 0 < W m n :=
  mul_pos (scale_pos _) (pow_pos (rp _ _) _)

theorem scale_le (m n : ℕ) : scale n ≤ W m n := by
  have low (k) : 1 ≤ ratio m k := by
    induction k with
    | zero => simp [ratio, ← sq, (fp m).ne']
    | succ k ih => exact ih.trans (order_growth m k).1
  exact le_mul_of_one_le_right (scale_pos n).le (one_le_pow₀ (low _))

theorem W_next (m n : ℕ) :
    4*(n+1:ℝ)*W m n ≤ W m (n+1) ∧
    W m (n+1) ≤ ((n:ℝ)+512)^2/16 * W m n := by
  have h := order_growth m (n+512)
  unfold W
  rw [show n+1+512 = n+512+1 by omega, scale]
  constructor
  · rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) (scale_pos n).le)
      (pow_le_pow_left₀ (rp _ _).le h.1 _) (sq_nonneg _) (mul_nonneg (by positivity) (scale_pos n).le)
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rp _ _).le h.2 2)
      (mul_nonneg (by positivity) (scale_pos n).le)).trans
    exact le_of_eq (by ring)

private theorem factor {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    1 + y^2/(4*x^2) ≤ ((x+y)^2/(x*(x+2*y)))^2 := by
  field_simp
  nlinarith only [sq_nonneg (x*y),mul_nonneg hx.le (pow_nonneg hy 3)]

theorem W_drop (m n : ℕ) :
    ((n:ℝ)+512)^2/(4*(m+1:ℝ)^2) * W (m+1) n ≤ W m n - W (m+1) n := by
  rw [le_sub_iff_add_le, ← add_one_mul]
  unfold W
  rw [row_ratio m (n+512),mul_pow,← mul_assoc]
  have h := factor (x := (m+1:ℝ)) (y := (n+512:ℝ)) (by positivity) (by positivity)
  push_cast
  convert! mul_le_mul_of_nonneg_right h (W_pos (m+1) n).le using 1 <;>
    unfold W <;> ring_nf

theorem W_mono (m n : ℕ) : W (m+1) n ≤ W m n :=
  sub_nonneg.mp ((mul_nonneg (by positivity) (W_pos _ _).le).trans (W_drop m n))

end
end APulso.Erase
