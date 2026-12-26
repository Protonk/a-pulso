import APulso.Direction

/-! Real cosines with horizontal wavevectors and a common vertical velocity.
Every advecting velocity is orthogonal to every receiving wavevector in
the support. The pair therefore has a linear vector field even when both
amplitudes are nonzero. -/

namespace APulso.Modes
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev
open scoped InnerProductSpace
noncomputable section

variable {N : ℕ}

theorem Direction.ne_zero (p : Direction N) : p.k ≠ 0 := by
  intro h
  have e := p.length_eq
  rw [h] at e
  have : (0 : ℝ) < N := Nat.cast_pos.mpr p.pos
  simp [Sobolev.length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three] at e
  exact this.ne e

theorem Direction.ne_neg (p : Direction N) : p.k ≠ -p.k :=
  fun h => p.ne_zero (self_eq_neg.mp h)

private def vertical : CVec := WithLp.toLp 2 ![(0 : ℂ), 1, 0]

private theorem vertical_norm : ‖vertical‖ = 1 := by
  simp [vertical, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- Both signs of the Fourier row have the same real coefficient. -/
def rows (p : Direction N) (x : ℝ) (k : Lattice) : CVec :=
  if k = p.k ∨ k = -p.k then ((N : ℝ) * x / 2) • vertical else 0

private theorem off (p : Direction N) (x : ℝ) {k : Lattice}
    (hk : k ∉ ({p.k, -p.k} : Finset Lattice)) : rows p x k = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  exact if_neg hk

private theorem supported (p : Direction N) (x : ℝ) (k : Lattice)
    (h : rows p x k ≠ 0) : k.2.1 = 0 ∧ Sobolev.length k = N := by
  have e : k = p.k ∨ k = -p.k := by
    by_contra he
    exact h (if_neg he)
  rcases e with rfl | rfl
  · exact ⟨p.horizontal, p.length_eq⟩
  · exact ⟨by simp [p.horizontal], (MildState.length_neg _).trans p.length_eq⟩

private theorem transverse (p : Direction N) (x : ℝ) (k l : Lattice) (hl : l.2.1 = 0) :
    inner ℂ (freq l) (rows p x k) = 0 := by
  unfold rows
  split
  · simp [vertical, PiLp.inner_apply, Fin.sum_univ_three, freq, hl]
  · exact inner_zero_right _

private theorem legal (p : Direction N) (x : ℝ) : admissible (rows p x) := by
  refine ⟨?_, ?_, ?_⟩
  · apply off
    simp [p.ne_zero, Ne.symm p.ne_zero]
  · intro k
    have h : (-k = p.k ∨ -k = -p.k) ↔ k = p.k ∨ k = -p.k := by
      rw [neg_eq_iff_eq_neg, neg_inj, or_comm]
    unfold rows
    simp only [h]
    split <;> ext i <;> fin_cases i <;> simp [conjVec, vertical]
  · intro k
    by_cases hk : rows p x k = 0
    · rw [hk, inner_zero_right]
    exact transverse p x k k (supported p x k hk).1

/-- The velocity N x cos(p·ξ) in the second coordinate. -/
def single (p : Direction N) (x : ℝ) : State :=
  ⟨rows p x, legal p x, by
    apply summable_of_ne_finset_zero (s := {p.k, -p.k})
    intro k hk
    simp [profile, off p x hk]⟩

/-- A pair of modes. Equal directions are allowed, but the norm formulas
for distinct cosine supports require `Separate`. -/
def pair (p q : Direction N) (x y : ℝ) : State :=
  addKick (single p x) (single q y)

theorem single_zero (p : Direction N) : (single p 0).val = 0 := by
  funext k
  simp [single, rows]

theorem single_scaled (p : Direction N) (x c : ℝ) :
    (single p (c*x)).val = c • (single p x).val := by
  funext k
  simp only [single, rows, Pi.smul_apply]
  split
  · rw [smul_smul, show (N : ℝ) * (c * x) / 2 = c * (N * x / 2) by ring]
  · rw [smul_zero]

theorem pair_scaled (p q : Direction N) (x y c : ℝ) :
    (pair p q (c*x) (c*y)).val = c • (pair p q x y).val := by
  simp only [pair, addKick, single_scaled, smul_add]

theorem add_single (p : Direction N) (x y : ℝ) :
    addKick (single p x) (single p y) = single p (x + y) := by
  apply Subtype.ext
  funext k
  simp only [single, addKick, Pi.add_apply, rows]
  split
  · rw [← add_smul, show (N : ℝ) * x / 2 + N * y / 2 = N * (x + y) / 2 by ring]
  · exact add_zero _

theorem add_pair (p q : Direction N) (x y x' y' : ℝ) :
    addKick (pair p q x y) (pair p q x' y') = pair p q (x + x') (y + y') := by
  unfold pair
  rw [← add_single, ← add_single]
  exact Subtype.ext (add_add_add_comm _ _ _ _)

theorem pair_diag (p : Direction N) (x y : ℝ) : pair p p x y = single p (x + y) :=
  add_single p x y

theorem pair_zero_right (p q : Direction N) (x : ℝ) : pair p q x 0 = single p x := by
  apply Subtype.ext
  simp only [pair, addKick, single_zero, add_zero]

theorem pair_zero_left (p q : Direction N) (y : ℝ) : pair p q 0 y = single q y := by
  apply Subtype.ext
  simp only [pair, addKick, single_zero, zero_add]

private theorem pair_supported (p q : Direction N) (x y : ℝ) (k : Lattice)
    (hk : (pair p q x y).val k ≠ 0) : k.2.1 = 0 ∧ Sobolev.length k = N := by
  by_cases h : rows p x k = 0
  · apply supported q y k
    intro hh
    apply hk
    change rows p x k + rows q y k = 0
    rw [h, hh, add_zero]
  exact supported p x k h

/-- Every ordered advection term vanishes before pressure projection. -/
theorem pair_advection (p q : Direction N) (x y : ℝ) (k l : Lattice) :
    advectTerm (pair p q x y).val (pair p q x y).val k l = 0 := by
  unfold advectTerm
  by_cases h : (pair p q x y).val (k - l) = 0
  · rw [h, smul_zero]
  have hz := (pair_supported p q x y _ h).1
  have ortho : inner ℂ (freq (k - l)) ((pair p q x y).val l) = 0 := by
    change inner ℂ (freq (k - l)) (rows p x l + rows q y l) = 0
    rw [inner_add_right, transverse p x _ _ hz, transverse q y _ _ hz, add_zero]
  rw [ortho, mul_zero, zero_smul]

theorem pair_eigen (p q : Direction N) (x y : ℝ) :
    vectorField 1 (pair p q x y).val = (-(N:ℝ)^2) • (pair p q x y).val := by
  funext k
  have zero : bilinear (pair p q x y).val (pair p q x y).val k = 0 := by
    simp [bilinear, pair_advection, projection]
  rw [vectorField, zero, add_zero, one_smul, PeriodicStability.laplacian, Pi.smul_apply]
  by_cases h : (pair p q x y).val k = 0
  · rw [h, smul_zero, smul_zero]
  rw [(pair_supported p q x y k h).2]

theorem single_eigen (p : Direction N) (x : ℝ) :
    vectorField 1 (single p x).val = (-(N:ℝ)^2) • (single p x).val := by
  simpa only [pair_zero_right] using pair_eigen p p x 0

theorem single_mass (p : Direction N) (x : ℝ) : wiener (single p x).val = N * |x| := by
  change (∑' k, ‖rows p x k‖) = _
  rw [tsum_eq_sum (s := {p.k, -p.k}) (fun k hk => norm_eq_zero.mpr (off p x hk)),
    Finset.sum_pair p.ne_neg]
  simp [rows, norm_smul, vertical_norm]

private theorem norm_add (p q : Direction N) (h : Separate p q) (x y : ℝ) (k : Lattice) :
    ‖(pair p q x y).val k‖ = ‖(single p x).val k‖ + ‖(single q y).val k‖ := by
  change ‖rows p x k + rows q y k‖ = ‖rows p x k‖ + ‖rows q y k‖
  by_cases hk : k = p.k ∨ k = -p.k
  · have hq : rows q y k = 0 := by
      rcases hk with rfl | rfl
      · exact if_neg (not_or.mpr h)
      · apply off
        simp [neg_eq_iff_eq_neg, h.1, h.2]
    rw [hq, add_zero, norm_zero, add_zero]
  have hp : rows p x k = 0 := if_neg hk
  rw [hp, zero_add, norm_zero, zero_add]

theorem pair_mass {p q : Direction N} (h : Separate p q) (x y : ℝ) :
    wiener (pair p q x y).val = N * (|x| + |y|) := by
  have sum (u : State) : Summable (fun k => ‖u.val k‖) :=
    (summable_masses u.property.1.1
      (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)).2.1
  rw [mul_add, ← single_mass p x, ← single_mass q y]
  unfold wiener
  simp_rw [norm_add p q h]
  rw [(sum _).tsum_add (sum _)]

/-- On the common shell the two Fourier masses differ by the radius. -/
theorem pair_shell (p q : Direction N) (x y : ℝ) :
    minusOne (pair p q x y).val = (N : ℝ)⁻¹ * wiener (pair p q x y).val := by
  unfold minusOne wiener
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  by_cases h : (pair p q x y).val k = 0
  · simp [negativeRow, h]
  rw [negativeRow, (pair_supported p q x y k h).2]

theorem single_size (p : Direction N) (x : ℝ) : minusOne (single p x).val = |x| := by
  have h := pair_shell p p x 0
  rw [pair_zero_right, single_mass, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr p.pos.ne')] at h
  exact h

theorem pair_size {p q : Direction N} (h : Separate p q) (x y : ℝ) :
    minusOne (pair p q x y).val = |x| + |y| := by
  rw [pair_shell, pair_mass h, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr p.pos.ne')]

/-- Distinct directions at fixed amplitude remain separated as N grows. -/
theorem single_distance {p q : Direction N} (h : Separate p q) (x y : ℝ) :
    minusOne ((single p x).val - (single q y).val) = |x| + |y| := by
  have neg : (single q (-y)).val = -(single q y).val := by
    simpa only [neg_one_mul, neg_one_smul] using single_scaled q y (-1)
  simpa only [pair, addKick, neg, abs_neg, sub_eq_add_neg] using pair_size h x (-y)

end
end APulso.Modes
