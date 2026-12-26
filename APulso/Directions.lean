import APulso.Direction

/-! Arbitrarily many real cosine directions on one horizontal lattice
circle. Clear the denominators of finitely many rational unit vectors,
then enlarge the common radius to meet any prescribed lower bound. -/

namespace APulso.Modes
open Toromi.Sobolev

private def point (t a : ℕ) : Lattice :=
  (2 * (t : ℤ) * a, 0, ((t : ℤ)^2 - 1) * a)

private theorem point_length (t a : ℕ) :
    length (point t a) = (((1 + t^2) * a : ℕ) : ℝ) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
  simp [point, vector, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

/-- The parameter can be recovered from the point and the common radius. -/
private theorem point_param {t a N : ℕ} (h : N = (1 + t^2) * a) :
    (t : ℤ) * (point t a).1 = N + (point t a).2.2 := by
  rw [h]
  simp [point]
  ring

/-- Choose representatives with positive first coordinate. -/
theorem exists_positive_directions (n L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ ∃ p : Fin n → Direction N, (∀ i, 0 < (p i).k.1) ∧
      ∀ i j, i ≠ j → Separate (p i) (p j) := by
  let t (i : Fin n) := i.val + 1
  let den (i : Fin n) := 1 + t i ^ 2
  let N := (L + 1) * ∏ i, den i
  have large : L + 1 ≤ N :=
    Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => by unfold den; positivity)
  have pos : 0 < N := (Nat.succ_pos L).trans_le large
  have factor (i : Fin n) : den i ∣ N :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem den (Finset.mem_univ i)) _
  choose a ha using factor
  let k (i : Fin n) := point (t i) (a i)
  have x (i : Fin n) : 0 < (k i).1 := by
    have hp : 0 < a i := Nat.pos_of_mul_pos_left ((ha i) ▸ pos : 0 < den i * a i)
    unfold k point t
    positivity
  have size (i : Fin n) : length (k i) = (N : ℝ) := by
    rw [ha i]
    exact point_length _ _
  refine ⟨N, (Nat.le_succ L).trans large, fun i => ⟨k i, rfl, size i, pos⟩, x, ?_⟩
  intro i j hij
  change k i ≠ k j ∧ k i ≠ -k j
  constructor
  · intro eq
    have param (r : Fin n) : (t r : ℤ) * (k r).1 = N + (k r).2.2 :=
      point_param (ha r)
    have hi := param i
    rw [eq, ← param j] at hi
    have same := Int.natCast_inj.mp (mul_right_cancel₀ (x j).ne' hi)
    exact hij (Fin.ext (Nat.succ.inj same))
  · intro eq
    have hi := x i
    rw [eq] at hi
    exact (neg_nonpos.mpr (x j).le).not_gt hi

/-- For any family size and lower bound on frequency there is a single
shell supporting the whole family, with disjoint pairs of opposite rows. -/
theorem exists_directions (n L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ ∃ p : Fin n → Direction N, ∀ i j, i ≠ j → Separate (p i) (p j) := by
  obtain ⟨N, hN, p, _, sep⟩ := exists_positive_directions n L
  exact ⟨N, hN, p, sep⟩

end APulso.Modes
