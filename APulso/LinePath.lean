import APulso.LineScale

/-! A finite path bound on the actual arithmetic lines. Give each
vertex a share of its square for the preceding edge and the balance
for the following edge. A continued fraction fixes these shares. -/

namespace APulso.LinePath
open Toromi.Sobolev Finset

def Chain (k : Lattice) (h : ℕ) (S : Finset Lattice) (p : Lattice) : Prop :=
  ∀ j : ℕ, j < h → p - (j:ℤ) • k ∈ S

variable {k : Lattice} {h : ℕ} {S : Finset Lattice} {a : ℝ}

/-- The first missing edge measures the depth of a vertex. -/
private theorem depth (no : ∀ p, ¬Chain k h S p) :
    ∃ d : Lattice → ℕ, (∀ p, d p < h) ∧ ∀ p ∈ S, d p = d (p-k) + 1 := by
  have miss (p : Lattice) : ∃ j : ℕ, p - (j:ℤ) • k ∉ S := by
    by_contra! all
    exact no p (fun j _ => all j)
  let d (p : Lattice) := Nat.find (miss p)
  have absent (p) : p - (d p : ℤ) • k ∉ S := Nat.find_spec (miss p)
  have least (p) (j : ℕ) (hj : p - (j:ℤ) • k ∉ S) : d p ≤ j := Nat.find_min' (miss p) hj
  refine ⟨d, ?_, ?_⟩
  · intro p
    by_contra! ge
    apply no p
    intro j hj
    by_contra gap
    exact (not_le.mpr (hj.trans_le ge)) (least p j gap)
  intro p hp
  have next (j : ℕ) : p - ((j+1:ℕ) : ℤ) • k = p-k - (j:ℤ) • k := by
    push_cast
    rw [add_smul,one_smul]
    abel
  apply le_antisymm
  · apply least
    rw [next]
    exact absent _
  have pos : d p ≠ 0 := by
    intro zero
    exact absent p (by simpa [zero] using hp)
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have vacant := absent p
  rw [e, next] at vacant
  rw [e]
  exact Nat.succ_le_succ (least _ j vacant)

private theorem edge {w r : ℝ} (hw : 0 ≤ w) (prod : w*r = 1) (x y : ℝ) :
    2 * (x*y) ≤ r * x^2 + w * y^2 := by
  have pos : 0 < w := hw.lt_of_ne fun e => by
    rw [← e, zero_mul] at prod
    exact zero_ne_one prod
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add, ← mul_assoc w r, prod]
  linarith only [sq_nonneg (x-w*y)]

/-- If no h consecutive edges occur, each vertex is charged at most
twice. The two coefficients at an interior vertex add to 2a. -/
theorem path (hh : 0 < h) (r : ℕ → ℝ)
    (nn : ∀ i, i < h → 0 ≤ r i ∧ r i ≤ 2*a)
    (step : ∀ i, i+1 < h → (2*a-r i) * r (i+1) = 1)
    (no : ∀ p, ¬Chain k h S p) (x : Lattice → ℝ) :
    ∑ p ∈ S, x p * x (p-k) ≤ a * ∑ p ∈ S ∪ S.image (· - k), (x p)^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨d,bound,advance⟩ := depth no
  let A (p) := r (d p) * (x p)^2
  let B (p) := (2*a - r (d p)) * (x p)^2
  let U := S ∪ S.image (· - k)
  have left (p) : 0 ≤ r (d p) := (nn _ (bound p)).1
  have right (p) : 0 ≤ 2*a - r (d p) := sub_nonneg.mpr (nn _ (bound p)).2
  have both (p) (hp : p ∈ S) : 2 * (x p * x (p-k)) ≤ A p + B (p-k) := by
    have eq : (2*a - r (d (p-k))) * r (d p) = 1 := by
      rw [advance p hp]
      exact step _ ((advance p hp) ▸ bound p)
    exact edge (right _) eq _ _
  have hit : ∑ p ∈ S, A p ≤ ∑ p ∈ U, A p :=
    sum_le_sum_of_subset_of_nonneg subset_union_left fun p _ _ =>
      mul_nonneg (left p) (sq_nonneg _)
  have back : ∑ p ∈ S, B (p-k) ≤ ∑ p ∈ U, B p := by
    have inj : Set.InjOn (fun p => p - k) (↑S) :=
      fun _ _ _ _ eq => sub_left_inj.mp eq
    rw [← sum_image (f := B) inj]
    exact sum_le_sum_of_subset_of_nonneg subset_union_right fun p _ _ =>
      mul_nonneg (right p) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [mul_sum]
  refine (sum_le_sum both).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add hit back).trans_eq ?_
  rw [← sum_add_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  unfold A B
  ring

end APulso.LinePath
