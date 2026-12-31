import Toromi.PeriodicStability
import Toromi.LifetimeLatticeBound
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Each time derivative carries its own family of uniform spatial bounds.
Derivatives within the closed interval test the top endpoint as well. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Set Filter
open scoped Topology
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Rapid (I : Set ℝ) (u : ℝ → Lattice → E) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ t ∈ I, ∀ k, length k ^ n * ‖u t k‖ ≤ C

/-- All spatial orders through time order n, including order zero. -/
def Rows (I : Set ℝ) : ℕ → (ℝ → Lattice → E) → Prop
  | 0, u => Rapid I u ∧ ∀ k, ContinuousOn (fun t => u t k) I
  | n+1, u => Rapid I u ∧ ∃ v : ℝ → Lattice → E,
      Rows I n v ∧ ∀ t ∈ I, ∀ k, HasDerivWithinAt (fun r => u r k) (v t k) I t

variable {I : Set ℝ} {u v : ℝ → Lattice → E} {n : ℕ}

omit [NormedSpace ℝ E] in
theorem Rapid.majorant (h : Rapid I u) (n : ℕ) :
    ∃ b : Lattice → ℝ, Summable b ∧
      ∀ t ∈ I, ∀ k, length k ^ n * ‖u t k‖ ≤ b k := by
  obtain ⟨C,hC⟩ := h n
  obtain ⟨D,hD⟩ := h (4+n)
  refine ⟨_, (hasSum_ite_eq (0 : Lattice) C).summable.add
    (Lifetime.LatticeBound.summable_inverse_fourth.mul_left D), ?_⟩
  intro t ht k
  by_cases hk : k = 0
  · subst k
    have z : length 0 = 0 := by simp [length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simpa [z] using hC t ht 0
  have pos : 0 < length k := lt_of_lt_of_le zero_lt_one (frequency_gap hk)
  have le := hD t ht k
  rw [pow_add, mul_assoc] at le
  simpa [hk, Ne.symm hk, div_eq_mul_inv] using (le_div_iff₀ (pow_pos pos 4)).mpr
    (by rw [mul_comm]; exact le : length k ^ n * ‖u t k‖ * length k ^ 4 ≤ D)

omit [NormedSpace ℝ E] in
theorem Rapid.add (h : Rapid I u) (g : Rapid I v) : Rapid I (fun t => u t + v t) := by
  intro j
  obtain ⟨C,c⟩ := h j
  obtain ⟨D,d⟩ := g j
  refine ⟨C+D, fun t ht k => ?_⟩
  apply (mul_le_mul_of_nonneg_left (norm_add_le (u t k) (v t k))
    (pow_nonneg (show 0 ≤ length k from norm_nonneg _) j)).trans
  rw [mul_add]
  exact add_le_add (c t ht k) (d t ht k)

theorem Rows.rapid (h : Rows I n u) : Rapid I u := by
  cases n <;> rw [Rows] at h <;> exact h.1

theorem Rows.cont (h : Rows I n u) (k : Lattice) : ContinuousOn (fun t => u t k) I := by
  cases n with
  | zero => exact h.2 k
  | succ n =>
    obtain ⟨_,_,_,d⟩ := h
    exact fun t ht => (d t ht k).continuousWithinAt

theorem Rows.lower (h : Rows I (n+1) u) : Rows I n u := by
  induction n generalizing u with
  | zero => exact ⟨h.rapid, h.cont⟩
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := h
    exact ⟨a,b,ih c,d⟩

theorem Rows.add (h : Rows I n u) (g : Rows I n v) :
    Rows I n (fun t => u t + v t) := by
  induction n generalizing u v with
  | zero => exact ⟨h.rapid.add g.rapid,fun k => (h.cont k).add (g.cont k)⟩
  | succ n ih =>
    have r := h.rapid.add g.rapid
    obtain ⟨_,a,A,da⟩ := h
    obtain ⟨_,b,B,db⟩ := g
    exact ⟨r,_,ih A B,fun t ht k => (da t ht k).add (db t ht k)⟩

theorem Rows.map (h : Rows I n u) (L : Lattice → E →L[ℝ] F)
    (m : ℕ) (C : ℝ) (pos : 0 ≤ C)
    (bound : ∀ k x, ‖L k x‖ ≤ C * (length k ^ m * ‖x‖)) :
    Rows I n (fun t k => L k (u t k)) := by
  have rr {v : ℝ → Lattice → E} (hv : Rapid I v) : Rapid I (fun t k => L k (v t k)) := by
    intro j
    obtain ⟨D,d⟩ := hv (j+m)
    refine ⟨C*D, fun t ht k => ?_⟩
    apply (mul_le_mul_of_nonneg_left (bound k _) (pow_nonneg (show 0 ≤ length k from norm_nonneg _) j)).trans
    rw [mul_left_comm, ← mul_assoc (length k ^ j), ← pow_add]
    exact mul_le_mul_of_nonneg_left (d t ht k) pos
  induction n generalizing u with
  | zero => exact ⟨rr h.rapid, fun k => (L k).continuous.comp_continuousOn (h.cont k)⟩
  | succ n ih =>
    obtain ⟨a,_,A,d⟩ := h
    exact ⟨rr a,_,ih A,fun t ht k =>
      (L k).hasFDerivAt.comp_hasDerivWithinAt t (d t ht k)⟩

end
end APulso
