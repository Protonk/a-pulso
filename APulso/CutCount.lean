import APulso.CutFlow

/-! Count a row by the integer distances at which doubling the
distance changes the answer about membership. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Finset
open scoped Classical
noncomputable section

def ball (n : ℕ) := (cube n).filter fun p => length p < n

theorem mem_ball (n : ℕ) (p : Lattice) : p ∈ ball n ↔ length p < n := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  rw [mem_cube]
  exact_mod_cast (radius_le p).trans h.le

def ringAt (n : ℕ) := ball (2*(n+1)) \ ball (n+1)

def count (p : Lattice) := ⌊length p⌋₊ - ⌊length p⌋₊ / 2

theorem distances (p : Lattice) (n : ℕ) :
    p ∈ ringAt n ↔ n ∈ Ico (⌊length p⌋₊/2) ⌊length p⌋₊ := by
  have pos : 0 ≤ length p := norm_nonneg _
  simp only [ringAt,mem_sdiff,mem_ball,not_lt,mem_Ico,← Nat.floor_lt pos]
  omega

theorem compare (p : Lattice) :
    (count p : ℝ) ≤ length p ∧ length p ≤ 4 * (count p : ℝ) := by
  have nn : 0 ≤ length p := norm_nonneg _
  have lo := Nat.floor_le nn
  refine ⟨le_trans (Nat.cast_le.mpr (Nat.sub_le ..)) lo,?_⟩
  by_cases hp : p = 0
  · simp [hp,length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three,count]
  have one : 1 ≤ ⌊length p⌋₊ := (Nat.le_floor_iff nn).mpr (by simpa using frequency_gap hp)
  have hi : ⌊length p⌋₊ + 1 ≤ 4 * count p := by unfold count; omega
  exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hi)

theorem count_sum (p : Lattice) (x : ℝ) :
    HasSum (fun n => if p ∈ ringAt n then x else 0) ((count p : ℝ) * x) := by
  let S := Ico (⌊length p⌋₊/2) ⌊length p⌋₊
  have a : HasSum (fun n : ℕ => if n ∈ S then x else 0) (∑ _n ∈ S, x) := by
    simpa only [sum_ite_eq] using hasSum_sum (s := S) (fun n _ => hasSum_ite_eq n x)
  simpa only [distances,S,sum_const,Nat.card_Ico,nsmul_eq_mul,count] using a

private theorem sum_by_rows {α β : Type*} {f : α × β → ℝ} {g : α → ℝ}
    (nn : ∀ z, 0 ≤ f z) (h : ∀ i, HasSum (fun j => f (i,j)) (g i)) :
    Summable f ↔ Summable g := by
  rw [summable_prod_of_nonneg nn, and_iff_right (fun i => (h i).summable)]
  exact iff_of_eq (congrArg Summable (funext fun i => (h i).tsum_eq))

private theorem sum_by_columns {α β : Type*} {f : α × β → ℝ} {g : β → ℝ}
    (nn : ∀ z, 0 ≤ f z) (h : ∀ j, HasSum (fun i => f (i,j)) (g j)) :
    Summable f ↔ Summable g := by
  let e := Equiv.prodComm β α
  exact e.summable_iff.symm.trans (sum_by_rows (f := f ∘ e) (fun z => nn (e z)) h)


private theorem finite_sum (S : Finset Lattice) (x : Lattice → ℝ) :
    HasSum (fun p => if p ∈ S then x p else 0) (∑ p ∈ S, x p) := by
  simpa only [sum_ite_eq] using hasSum_sum (s := S) (fun p _ => hasSum_ite_eq p (x p))

private theorem sum_by_count {x : Lattice → ℝ} (hx : ∀ p, 0 ≤ x p)
    (S : ℕ → Finset Lattice) (w : Lattice → ℝ)
    (wt : ∀ p, HasSum (fun n => if p ∈ S n then x p else 0) (w p * x p)) :
    Summable (fun n => ∑ p ∈ S n, x p) ↔
    Summable (fun p => w p * x p) := by
  let f (z : ℕ × Lattice) := if z.2 ∈ S z.1 then x z.2 else 0
  have nn (z : ℕ × Lattice) : 0 ≤ f z := by
    unfold f
    split
    · exact hx _
    · exact le_rfl
  have r (n) : HasSum (fun p => f (n,p)) (∑ p ∈ S n, x p) :=
    finite_sum (S n) x
  have c (p) : HasSum (fun n => f (n,p)) (w p * x p) := wt p
  have first : Summable f ↔ Summable (fun n => ∑ p ∈ S n, x p) :=
    sum_by_rows (f := f) nn r
  have second : Summable f ↔ Summable (fun p => w p * x p) :=
    sum_by_columns (f := f) nn c
  exact first.symm.trans second

/-- Nonnegative entries may be summed by distance or by key. -/
theorem ring_sum {x : Lattice → ℝ} (hx : ∀ p, 0 ≤ x p) :
    Summable (fun n => ∑ p ∈ ringAt n, x p) ↔ Summable (fun p => length p * x p) := by
  rw [sum_by_count hx ringAt (fun p => (count p : ℝ)) (fun p => count_sum p (x p))]
  constructor
  · intro sm
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (norm_nonneg _) (hx p))
      (fun p => ?_) (sm.mul_left 4)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (compare p).2 (hx p)
  · intro sm
    exact Summable.of_nonneg_of_le (fun p => mul_nonneg (Nat.cast_nonneg _) (hx p))
      (fun p => mul_le_mul_of_nonneg_right (compare p).1 (hx p)) sm

end
end APulso.CutFlow
