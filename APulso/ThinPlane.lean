import Toromi.PeriodicStability

/-! Small transporting factors in one dyadic shell. A nonzero transverse
complex coefficient defines a narrow band. Any two lattice keys in the
band and the transporting key have integer determinant zero. -/

namespace APulso.ThinPlane
open Toromi Toromi.Sobolev Toromi.PeriodicStability
open scoped InnerProductSpace
noncomputable section

def cross (p q : Lattice) : Lattice :=
  (p.2.1*q.2.2 - p.2.2*q.2.1, p.2.2*q.1 - p.1*q.2.2, p.1*q.2.1 - p.2.1*q.1)

def det (p q r : Lattice) : ℤ :=
  p.1 * (cross q r).1 + p.2.1 * (cross q r).2.1 + p.2.2 * (cross q r).2.2

private theorem size (p : Lattice) : ‖freq p‖ = length p := by
  simp [length, EuclideanSpace.norm_eq, vector, freq, Fin.sum_univ_three, Complex.norm_intCast]

private theorem length_sq (q : Lattice) :
    length q ^ 2 = (q.1 : ℝ)^2 + (q.2.1 : ℝ)^2 + (q.2.2 : ℝ)^2 := by
  norm_num [length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three, Matrix.cons_val_two]

theorem cross_bound (p q : Lattice) : ‖freq (cross p q)‖ ≤ length p * length q := by
  rw [size]
  have nn : 0 ≤ length p * length q := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) nn
  rw [mul_pow, length_sq, length_sq, length_sq]
  simp only [cross]
  push_cast
  linarith only [sq_nonneg ((p.1 : ℝ)*q.1 + (p.2.1 : ℝ)*q.2.1 + (p.2.2 : ℝ)*q.2.2)]

/-- The real lattice keys occur in the first slot of the Hermitian
inner product. No choice of phase of v is needed. -/
theorem cofactor (p q r : Lattice) (v : CVec) :
    (det p q r : ℂ) • v =
      inner ℂ (freq p) v • freq (cross q r) +
      inner ℂ (freq q) v • freq (cross r p) +
      inner ℂ (freq r) v • freq (cross p q) := by
  ext i
  fin_cases i <;>
    simp [det, cross, freq, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_two] <;>
    ring

private theorem quarter {P Q R a b : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hr : R ≤ 2*Q) (ha : 0 ≤ a) (h : a ≤ b / (8*P*Q)) :
    a * (P*R) ≤ b / 4 := by
  have le := mul_le_mul_of_nonneg_left hr (mul_nonneg ha hp.le)
  have bound := (le_div_iff₀ (by positivity : 0 < 8*P*Q)).mp h
  linarith only [le,bound]

/-- The two partners can be anywhere in a common dyadic shell. The
two surviving cofactors together cost at most half the norm of v. -/
theorem det_zero {p q r : Lattice} {v : CVec}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hv : v ≠ 0) (transverse : inner ℂ (freq p) v = 0)
    (qr : length q ≤ 2 * length r) (rq : length r ≤ 2 * length q)
    (smallq : ‖inner ℂ (freq q) v‖ ≤ ‖v‖ / (8 * length p * length q))
    (smallr : ‖inner ℂ (freq r) v‖ ≤ ‖v‖ / (8 * length p * length r)) :
    det p q r = 0 := by
  have pp := zero_lt_one.trans_le (frequency_gap hp)
  have pq := zero_lt_one.trans_le (frequency_gap hq)
  have pr := zero_lt_one.trans_le (frequency_gap hr)
  have cap : ‖(det p q r : ℂ) • v‖ ≤ ‖v‖ / 4 + ‖v‖ / 4 := by
    rw [cofactor, transverse, zero_smul, zero_add]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      have cr := cross_bound r p
      rw [mul_comm] at cr
      exact (mul_le_mul_of_nonneg_left cr (norm_nonneg _)).trans
        (quarter pp pq rq (norm_nonneg _) smallq)
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (cross_bound p q) (norm_nonneg _)).trans
        (quarter pp pr qr (norm_nonneg _) smallr)
  by_contra ne
  have one : (1:ℝ) ≤ ‖(det p q r : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs ne
  rw [norm_smul] at cap
  linarith only [cap, norm_pos_iff.mpr hv,
    mul_le_mul_of_nonneg_right one (norm_nonneg v)]

end
end APulso.ThinPlane
