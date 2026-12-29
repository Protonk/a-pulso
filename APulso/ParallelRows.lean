import APulso.CyclicSheets

/-! Velocities on a single frequency line cannot transport other rows
on that line. The direction need not be primitive. -/

namespace APulso.ParallelRows
open Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open ThinPlane CyclicSheets
open scoped InnerProductSpace

private theorem dot_pos {p : Lattice} (hp : p ≠ 0) : 0 < dot p p := by
  have nz : p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2 ≠ 0 := by
    by_contra! h
    exact hp (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  simp only [dot, ← sq]
  rcases nz with a | a | a <;>
    linarith only [sq_pos_of_ne_zero a, sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]

private theorem scale (n : ℤ) (p : Lattice) : freq (n • p) = (n : ℂ) • freq p := by
  ext i
  fin_cases i <;> simp [freq, zsmul_eq_mul]

/-- The vector triple product gives the proportionality without choosing
a nonzero coordinate of the direction. -/
theorem proportional {p q : Lattice} (hp : p ≠ 0) (h : cross p q = 0) :
    ∃ c : ℂ, freq q = c • freq p := by
  have triple : cross p (cross p q) = dot p q • p - dot p p • q := by
    ext <;> simp [cross, dot, zsmul_eq_mul] <;> ring
  rw [h, show cross p 0 = 0 by simp [cross], eq_comm, sub_eq_zero] at triple
  have same := congrArg freq triple.symm
  rw [scale, scale] at same
  have nz : (dot p p : ℂ) ≠ 0 := by exact_mod_cast (dot_pos hp).ne'
  exact ⟨(dot p p : ℂ)⁻¹ * (dot p q : ℂ), by rw [mul_smul, ← same, inv_smul_smul₀ nz]⟩

theorem transverse {j p q : Lattice} (hj : j ≠ 0) (u : State)
    (hp : p ∈ parallel j) (hq : q ∈ parallel j) :
    inner ℂ (freq q) (u.val p) = 0 := by
  by_cases h : p = 0
  · simp [h, u.property.1.1]
  have swap : cross p j = -cross j p := by ext <;> simp [cross] <;> ring
  rw [(mem_parallel j p).mp hp, neg_zero] at swap
  obtain ⟨a,ha⟩ := proportional h swap
  obtain ⟨b,hb⟩ := proportional hj ((mem_parallel j q).mp hq)
  rw [hb, ha, inner_smul_left, inner_smul_left, u.property.1.2.2, mul_zero, mul_zero]

/-- Each ordered term already vanishes before projection. -/
theorem mixed {j : Lattice} (hj : j ≠ 0) (u v : State)
    (hu : ∀ p, p ∉ parallel j → u.val p = 0) (hv : ∀ p, p ∉ parallel j → v.val p = 0)
    (k : Lattice) : bilinear u.val v.val k = 0 := by
  have off (p : Lattice) : advectTerm u.val v.val k p = 0 := by
    by_cases hp : p ∈ parallel j
    · by_cases hq : k-p ∈ parallel j
      · simp [advectTerm, transverse hj u hp hq]
      · simp [advectTerm, hv _ hq]
    · simp [advectTerm, hu _ hp]
  simp [bilinear, off, projection]

theorem silent {j : Lattice} (hj : j ≠ 0) (u : State)
    (support : ∀ p, p ∉ CyclicSheets.parallel j → u.val p = 0) (k : Lattice) :
    bilinear u.val u.val k = 0 :=
  mixed hj u u support support k

end APulso.ParallelRows
