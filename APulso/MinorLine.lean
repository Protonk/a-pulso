import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! One minor that survives somewhere on a line bounds the number of
points on that line where all minors of its order vanish. -/

namespace APulso.Incidence

open Polynomial

theorem minor_line_bound {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (survives : ∃ t : K, (A + t • B).det ≠ 0)
    (s : Finset K) (vanishes : ∀ x ∈ s, (A + x • B).det = 0) : s.card ≤ n := by
  let p := ((X : K[X]) • B.map C + A.map C).det
  have evaluate (x : K) : p.eval x = (A + x • B).det := by
    change evalRingHom x _ = _
    rw [RingHom.map_det, add_comm A]
    congr 1
    ext i j
    simp
    exact mul_comm _ _
  have degree : p.natDegree ≤ n := by simpa using natDegree_det_X_add_C_le B A
  by_contra! large
  have zero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s
    (fun x hx => (evaluate x).trans (vanishes x hx)) (degree.trans_lt large)
  obtain ⟨t, ht⟩ := survives
  exact ht (by rw [← evaluate, zero, eval_zero])

theorem common_minor_line_bound {K ι : Type*} [CommRing K] [IsDomain K] [Infinite K]
    {n : ℕ} (A B : ι → Matrix (Fin n) (Fin n) K) (s : Finset K)
    (complete : ∀ x : K, x ∈ s ↔ ∀ i, (A i + x • B i).det = 0) : s.card ≤ n := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset s
  obtain ⟨i, hi⟩ := not_forall.mp (mt (complete t).mpr ht)
  exact minor_line_bound (A i) (B i) ⟨t, hi⟩ s (fun x hx => (complete x).mp hx i)

end APulso.Incidence
