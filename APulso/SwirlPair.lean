import APulso.HeatMoments

/-! Two prescribed rows suffice to detect a nonzero heat response at
one fixed output. There is no restriction on the other rows. -/

namespace APulso.SwirlPair
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open FourierProducts Diameters
open scoped InnerProductSpace
noncomputable section

def p : Lattice := (1,0,0)
def q : Lattice := (1,1,0)

variable {u : State} {A D : ℂ}

private theorem coords (j : Lattice) :
    length j ^ 2 = (j.1 : ℝ)^2 + (j.2.1 : ℝ)^2 + (j.2.2 : ℝ)^2 := by
  norm_num [length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three,
    Matrix.cons_val_two]

theorem pair (hp : u.val p = (Complex.I*A) • freq (0,1,0))
    (hq : u.val q = (Complex.I*D) • freq (-1,1,0)) :
    combined u p q = (-Complex.I*A*D/5) • freq (1,-2,0) := by
  have hk : (length (p+q) : ℂ)^2 = 5 := by
    exact_mod_cast (show length (p+q) ^ 2 = 5 by norm_num [coords, p, q])
  have first : factor q (u.val p) = A := by
    rw [hp]
    norm_num [factor, freq, q, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_two,
      ← mul_assoc]
    rw [mul_right_comm, Complex.I_mul_I]
    ring
  have second : factor p (u.val q) = -D := by
    rw [hq]
    norm_num [factor, freq, p, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_two,
      ← mul_assoc]
    rw [mul_right_comm, Complex.I_mul_I]
    ring
  rw [combined_eq, projection, hk, both, first, second, hp, hq]
  ext i
  fin_cases i <;> norm_num [freq, p, q, PiLp.inner_apply, Fin.sum_univ_three,
    Matrix.cons_val_two, map_ofNat] <;> ring

theorem rate_three (hp : u.val p = (Complex.I*A) • freq (0,1,0))
    (hq : u.val q = (Complex.I*D) • freq (-1,1,0)) (ha : A ≠ 0) (hd : D ≠ 0) :
    grouped u (2,1,0) 3 = (-Complex.I*A*D/5) • freq (1,-2,0) ∧
    grouped u (2,1,0) 3 ≠ 0 := by
  have active : combined u p q ≠ 0 := by
    rw [pair hp hq]
    refine smul_ne_zero (by exact div_ne_zero (by simp [ha, hd]) (by norm_num)) ?_
    intro h
    have e := congrArg (fun x : CVec => x 0) h
    norm_num [freq] at e
  have same := exact_group active (by
    intro r s out rate pr ps _ _
    have h := (shorter out rate pr ps).1
    have one : gap p q = 1 := by decide
    have lower : 1 ≤ (gap p r : ℝ) := by
      rw [gap_eq]
      exact one_le_pow₀ (frequency_gap (sub_ne_zero.mpr pr))
    have : 1 ≤ gap p r := by exact_mod_cast lower
    omega)
  have three : length p ^ 2 + length q ^ 2 = 3 := by norm_num [coords, p, q]
  rw [three, show p+q = (2,1,0) by decide] at same
  rw [same]
  exact ⟨pair hp hq, active⟩

theorem responds (hp : u.val p = (Complex.I*A) • freq (0,1,0))
    (hq : u.val q = (Complex.I*D) • freq (-1,1,0)) (ha : A ≠ 0) (hd : D ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, (∑' n : ℕ, Real.exp (-(n : ℝ) * t) • grouped u (2,1,0) n) ≠ 0 :=
  HeatMoments.grouped_nonzero (rate_three hp hq ha hd).2 hδ

end
end APulso.SwirlPair
