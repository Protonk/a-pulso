import APulso.SquareScreenBase
import APulso.SquareSensitivity

/-! Compare two changes to the rows outside a common ball. Only the
rows used by an edge enter its score. Compare two arbitrary tails
under the same third moment bound. -/

namespace APulso.SquareFlip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime RelayOrders RelayPositive RelayRoots RelayInterval
open SquarePacking SquareRate SquareScreen
noncomputable section

variable {x u v : State} {P : Set Lattice} {R : Finset Order}
  {K β l T α S N a b ε : ℝ}

/-- All square rates in the graph, for arbitrary pairs of completions.
The right side of the moment test can be fixed by the surviving edges. -/
def Diameter (x : State) (R : Finset Order) (T α W ε : ℝ) : Prop :=
  ∀ s : Square, s.edges ⊆ R → ∀ l : ℝ, (∀ e ∈ s.edges, longest e ≤ l) →
    ∀ (g : Coeffs) (u v : State),
      (∀ j, length j ≤ T*l^2 → u.val j = x.val j) →
      (∀ j, length j ≤ T*l^2 → v.val j = x.val j) →
      α * Z u ≤ W → α * Z v ≤ W →
      |balance u g s.p₁ s.p₂ s.k₁ s.k₂ - balance v g s.p₁ s.p₂ s.k₁ s.k₂| < 4 * ε

/-- Compare the two alternating corrections directly, paying the diameter once. -/
theorem compare (s : Square) (h : Kept x P R K β) (sub : s.edges ⊆ R)
    (bound : ∀ e ∈ s.edges, longest e ≤ l)
    (ht : 2 ≤ T) (ha : 0 < α)
    (screen : ∀ e ∈ R, tests x S N a b (64/α/T^3) ε e)
    (g : Coeffs)
    (sameU : ∀ j, length j ≤ T*l^2 → u.val j = x.val j)
    (sameV : ∀ j, length j ≤ T*l^2 → v.val j = x.val j)
    (zu : α * Z u ≤ 2*S) (zv : α * Z v ≤ 2*S) :
    |balance u g s.p₁ s.p₂ s.k₁ s.k₂ - balance v g s.p₁ s.p₂ s.k₁ s.k₂| < 4 * ε := by
  have hu : Z u ≤ 2*S/α := (le_div_iff₀' ha).mpr zu
  have hv : Z v ≤ 2*S/α := (le_div_iff₀' ha).mpr zv
  have hl (e) (he : e ∈ s.edges) := SquareWeights.longest_one h (sub he)
  have cut (e) (he : e ∈ s.edges) : T * longest e^2 ≤ T*l^2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (hl e he)) (bound e he) _) (by linarith)
  have same (e) (he : e ∈ s.edges) (j) (hj : length j ≤ T * longest e^2) :
      u.val j = v.val j :=
    (sameU j (hj.trans (cut e he))).trans (sameV j (hj.trans (cut e he))).symm
  have fixed (e) (he : e ∈ s.edges) : c u e = c x e :=
    SquareSensitivity.same_c ht (hl e he) (fun j hj => sameU j (hj.trans (cut e he)))
  have pos (e) (he : e ∈ s.edges) : 0 < c u e := by
    rw [fixed e he]
    exact h.positive e (sub he)
  have scale : 32 * (2*S/α) / T^3 = 64/α/T^3 * S := by ring
  have score (e) (he : e ∈ s.edges) :
      32 * (2*S/α) / T^3 * SquareErrors.weight u e < ε * c u e := by
    rw [scale, fixed e he]
    have low := cut e he
    have eq (k) (hk : length k ≤ longest e) := sameU k (hk.trans
      ((le_mul_of_one_le_left (zero_le_one.trans (hl e he))
        (one_le_mul_of_one_le_of_one_le (one_le_two.trans ht) (hl e he))).trans
        (by rw [mul_assoc, ← sq]; exact low)))
    rw [SquareErrors.weight, eq e.1 (le_max_left _ _),
      eq e.2 ((le_max_right _ _).trans (le_max_right _ _)),
      eq (e.1-e.2) ((le_max_left _ _).trans (le_max_right _ _))]
    exact (screen e (sub he)).2.2.2
  exact (SquareSensitivity.four_states s g ht hu hv hl same pos score).2

theorem diameter (h : Kept x P R K β)
    (ht : 2 ≤ T) (ha : 0 < α) {W : ℝ} (hw : W ≤ 2*S)
    (screen : ∀ e ∈ R, tests x S N a b (64/α/T^3) ε e) :
    Diameter x R T α W ε := by
  intro s sub l bound g u v low low' zu zv
  exact compare s h sub bound ht ha screen g low low' (zu.trans hw) (zv.trans hw)

end
end APulso.SquareFlip
