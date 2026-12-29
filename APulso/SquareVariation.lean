import APulso.SquareFlipSum
import APulso.SquareFlipPrice
import APulso.SquarePolynomial

/-! For separated radii the absolute changes of a single rate can be
collected in the difference of two actual completions. The profiles
of coefficient lengths agree exactly. -/

namespace APulso.SquareFlip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open RelayOrders RelayRoots RelayInterval SquarePacking SquareWeights SquareRate SquareScreen
open Finset
open scoped Classical
noncomputable section

variable {C : Finset ℝ} {l R T K α β ε : ℝ}
  {x : State} {P : Set Lattice} {G : Finset Order}

private theorem split (C : Finset ℝ) (f : ℝ → ℝ) :
    (∑ r ∈ C, |f r|) =
      (∑ r ∈ C with 0 ≤ f r, f r) - ∑ r ∈ C with ¬0 ≤ f r, f r := by
  rw [← sum_filter_add_sum_filter_not C (fun r => 0 ≤ f r) (fun r => |f r|),
    sub_eq_add_neg, ← sum_neg_distrib]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun _ h => abs_of_nonneg (mem_filter.mp h).2)
    (sum_congr rfl fun _ h => abs_of_neg (lt_of_not_ge (mem_filter.mp h).2))

private theorem label {e : Order} {p k : Lattice}
    (eq : short e = p ∧ e.1 = k) (h : longest e ≤ l) : longest (k,p) ≤ l := by
  rw [← eq.1, ← eq.2]
  rcases short_cases e with a|a
  · rw [a.1]
    exact h
  rw [a.1]
  simpa only [longest, sub_sub_cancel, max_comm (length e.2) (length (e.1-e.2))] using h

/-- Change in (68) when every pair beyond the cutoff changes sign.
The mark is fixed, so only the balance occurs in this difference. -/
def jump (x : State) (g : Coeffs) (s : Square) (r : ℝ) : ℝ :=
  balance (flip r x) g s.p₁ s.p₂ s.k₁ s.k₂ - balance x g s.p₁ s.p₂ s.k₁ s.k₂

/-- The two completions realize *all* the positive increments
and *all* the negative ones respectively. -/
theorem extremes (x : State) (g : Coeffs) (s : Square)
    (bound : ∀ e ∈ s.edges, longest e ≤ l)
    (hl : l ≤ R) (lo : ∀ r ∈ C, R ≤ r)
    (sep : ∀ r ∈ C, ∀ t ∈ C, r < t → r + l ≤ t) :
    ∃ u v : State,
      (∀ j, length j ≤ R → u.val j = x.val j) ∧
      (∀ j, length j ≤ R → v.val j = x.val j) ∧
      (∀ j, ‖u.val j‖ = ‖x.val j‖) ∧ (∀ j, ‖v.val j‖ = ‖x.val j‖) ∧
      (∑ r ∈ C, |jump x g s r|) =
        balance u g s.p₁ s.p₂ s.k₁ s.k₂ - balance v g s.p₁ s.p₂ s.k₁ s.k₂ := by
  have realize (F : Finset ℝ) (sub : F ⊆ C) :
      ∃ u : State, (∀ j, length j ≤ R → u.val j = x.val j) ∧
        (∀ j, ‖u.val j‖ = ‖x.val j‖) ∧
        balance u g s.p₁ s.p₂ s.k₁ s.k₂ - balance x g s.p₁ s.p₂ s.k₁ s.k₂ =
          ∑ r ∈ F, jump x g s r := by
    obtain ⟨u,low,size,_,eq⟩ := additive x hl (C := F) (fun r hr => lo r (sub hr))
      (fun r hr t ht => sep r (sub hr) t (sub ht))
    exact ⟨u,fun j hj => (low j hj).symm,size,eq g s.p₁ s.p₂ s.k₁ s.k₂
      (label s.h₁₁ (bound _ (by simp [Square.edges])))
      (label s.h₂₂ (bound _ (by simp [Square.edges])))
      (label s.h₁₂ (bound _ (by simp [Square.edges])))
      (label s.h₂₁ (bound _ (by simp [Square.edges])))⟩
  obtain ⟨u,hu,nu,up⟩ := realize _ (filter_subset (fun r => 0 ≤ jump x g s r) C)
  obtain ⟨v,hv,nv,down⟩ := realize _ (filter_subset (fun r => ¬0 ≤ jump x g s r) C)
  refine ⟨u,v,hu,hv,nu,nv,?_⟩
  rw [split, ← up, ← down, sub_sub_sub_cancel_right]

/-- Uniform in the number and positions of the separated radii.
The two extreme choices may depend on the square. -/
def Variation (x : State) (G : Finset Order) (T ε : ℝ) : Prop :=
  ∀ (s : Square), s.edges ⊆ G → ∀ l : ℝ, (∀ e ∈ s.edges, longest e ≤ l) →
    ∀ C : Finset ℝ, (∀ r ∈ C, T*l^2 ≤ r) →
      (∀ r ∈ C, ∀ t ∈ C, r < t → r + l ≤ t) →
      ∀ g : Coeffs, (∑ r ∈ C, |jump x g s r|) < 4 * ε

theorem Diameter.variation {W : ℝ} (diam : Diameter x G T α W ε)
    (h : Kept x P G K β) (ht : 2 ≤ T) (hz : α * Z x ≤ W) :
    Variation x G T ε := by
  intro s sub l bound C lo sep g
  have hs : s.e₁₁ ∈ s.edges := by simp [Square.edges]
  have one := (longest_one h (sub hs)).trans (bound _ hs)
  have hl : l ≤ T*l^2 := by
    rw [sq, ← mul_assoc]
    exact le_mul_of_one_le_left (zero_le_one.trans one)
      (one_le_mul_of_one_le_of_one_le (one_le_two.trans ht) one)
  obtain ⟨u,v,hu,hv,nu,nv,eq⟩ := extremes x g s bound hl lo sep
  rw [eq]
  have zu : α * Z u ≤ W := by simpa only [Z,nu] using hz
  have zv : α * Z v ≤ W := by simpa only [Z,nv] using hz
  exact (le_abs_self _).trans_lt (diam s sub l bound g u v hu hv zu zv)

/-- If the sign is still open, the finite polynomial by itself must
already offset the mark to within the diameter allowance. -/
theorem Diameter.polynomial {W : ℝ} (diam : Diameter x G T α W ε)
    (ha : 0 < α) (hx : α * Z x ≤ W) (s : Square) (sub : s.edges ⊆ G)
    (bound : ∀ e ∈ s.edges, longest e ≤ l) (g : Coeffs) {u v : State}
    (lo : ∀ j, length j ≤ T*l^2 → u.val j = x.val j)
    (hi : ∀ j, length j ≤ T*l^2 → v.val j = x.val j)
    (zu : α * Z u ≤ W) (zv : α * Z v ≤ W)
    (down : -s.mark + balance u g s.p₁ s.p₂ s.k₁ s.k₂ < 0)
    (up : 0 < -s.mark + balance v g s.p₁ s.p₂ s.k₁ s.k₂) :
    |balance (SquarePrice.polynomial x (T*l^2)) g s.p₁ s.p₂ s.k₁ s.k₂ - s.mark| < 4*ε := by
  let h := SquarePrice.polynomial x (T*l^2)
  have same (j) (hj : length j ≤ T*l^2) : h.val j = x.val j := by
    dsimp only [h]
    rw [SquarePrice.polynomial_row,if_pos hj]
  have zh : α * Z h ≤ W := by
    refine (mul_le_mul_of_nonneg_left (SquarePrice.contraction ?_) ha.le).trans hx
    intro j
    dsimp only [h]
    rw [SquarePrice.polynomial_row]
    split <;> simp
  have a := (abs_lt.mp (diam s sub l bound g h u same lo zh zu)).2
  have b := (abs_lt.mp (diam s sub l bound g h v same hi zh zv)).1
  exact abs_lt.mpr ⟨by linarith only [b,up],by linarith only [a,down]⟩

end
end APulso.SquareFlip
