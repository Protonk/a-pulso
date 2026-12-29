import APulso.SquarePriceInterval
import APulso.EraseFourierPair

/-! A concrete rival for (77) on the actual motion. Keeping the finite
part and setting the remaining rows to zero always passes the moment
test. The same is true if no coefficient length increases. -/

namespace APulso.SquarePrice
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Toromi.GlobalControl RelayRoots RelayOrders RelayPositive
open RelayInterval Brocot
open scoped Classical
noncomputable section

def ball (r : ℝ) : Brocot.Rows where
  keys := (cube ⌊r⌋₊).filter (fun j => length j ≤ r)
  paired := by intro j; simp [mem_cube,radius,MildState.length_neg]

/-- The actual Fourier polynomial through r, with no evolution applied. -/
def polynomial (u : State) (r : ℝ) : State := keepRows (ball r) u

theorem polynomial_row (u : State) (r : ℝ) (j : Lattice) :
    (polynomial u r).val j = if length j ≤ r then u.val j else 0 := by
  rw [polynomial,keepRows_apply]
  by_cases h : length j ≤ r
  · have key := (mem_cube j _).mpr (Nat.le_floor ((radius_le j).trans h))
    simp [ball,key,h]
  simp [ball,h]

variable {g u v : ℝ → State} {t H N T α ε L : ℝ}
  {R G : Finset Order} {P : Set Lattice} {e : Order}

/-- A comparison replacing the unknown rows by shorter vectors
automatically satisfies the common third moment bound. -/
theorem contraction {x y : State} (le : ∀ j, ‖y.val j‖ ≤ ‖x.val j‖) : Z y ≤ Z x := by
  refine ((Z_sum y).tsum_eq.symm.trans_le ?_).trans_eq (Z_sum x).tsum_eq
  exact (Z_sum y).summable.tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le j) 2)
      (pow_nonneg (norm_nonneg _) 3)) (Z_sum x).summable

theorem Applies.cheaper (h : Applies g u t H R G N T α ε)
    (sub : G ⊆ R) (ok : Kept (u t) P G L α) (ha : 0 < α) (he : e ∈ R)
    (same : ∀ j, length j ≤ T * longest e^2 → (u t).val j = (v t).val j)
    (le : ∀ j, ‖(v t).val j‖ ≤ ‖(u t).val j‖)
    (arrive : Arc v (fun r => (g r).val) t H) :
    Real.log (longest e) ≤ ∫ r in t..H, wiener (v r).val ^ 2 := by
  obtain ⟨records,test⟩ := (h e he).2 v same
  have eq := Finset.sum_congr (s₁ := G) rfl (fun j hj => (records j (sub hj)).2.2.2)
  exact (test ((mul_le_mul_of_nonneg_left (contraction le) ha.le).trans
    (ok.big.le.trans_eq eq))).1 arrive

/-- Any arrival from the finite polynomial has the same logarithmic
lower bound on its action, without a hypothesis on its Z. -/
theorem Applies.polynomial_price (h : Applies g u t H R G N T α ε)
    (sub : G ⊆ R) (ok : Kept (u t) P G L α) (ha : 0 < α) (he : e ∈ R)
    (start : v t = polynomial (u t) (T * longest e^2))
    (arrive : Arc v (fun r => (g r).val) t H) :
    Real.log (longest e) ≤ ∫ r in t..H, wiener (v r).val ^ 2 := by
  apply h.cheaper sub ok ha he _ _ arrive
  · intro j hj
    rw [start,polynomial_row,if_pos hj]
  · intro j
    rw [start,polynomial_row]
    split <;> simp

end
end APulso.SquarePrice
