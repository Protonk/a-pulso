import APulso.SquarePrice
import APulso.SquareScreenBase
import APulso.SquareSensitivity
import APulso.RelayLate

/-! Use a screened graph at a date of an attained prefix, before and
after an allowed deletion. The rival may start at the date in question. -/

namespace APulso.SquarePrice
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set RelayRoots RelayOrders RelayPositive
open RelayLate RelayInterval SquareScreen SquarePacking SquareRate
noncomputable section

/-- The records concern the entire screened graph R. The test on the
rival's third moment uses its own total on the surviving family G.
Local rate comparisons use only the force at the chosen date. The
action price requires attainment under the same force throughout. -/
def Applies (g u : ℝ → State) (t H : ℝ) (R G : Finset Order) (N T α ε : ℝ) : Prop :=
  ∀ e ∈ R, N < longest e ∧ ∀ v : ℝ → State,
    (∀ j, length j ≤ T * longest e^2 → (u t).val j = (v t).val j) →
    (∀ f ∈ R, (u t).val f.1 = (v t).val f.1 ∧ (u t).val f.2 = (v t).val f.2 ∧
      (u t).val (f.1-f.2) = (v t).val (f.1-f.2) ∧ c (u t) f = c (v t) f) ∧
    (α * Z (v t) ≤ (∑ f ∈ G, c (v t) f) →
      (Arc v (fun r => (g r).val) t H →
        Real.log (longest e) ≤ ∫ r in t..H, wiener (v r).val ^ 2) ∧
      ∀ h' force, t < h' → Arc v force t h' → force t = (g t).val →
        |derivWithin (fun r => Real.log (c (u r) e)) (Ici t) t -
          derivWithin (fun r => Real.log (c (v r) e)) (Ici t) t| < ε ∧
        ∀ q : Square, q.edges ⊆ R → (∀ f ∈ q.edges, longest f ≤ longest e) →
          |derivWithin (fun r => Real.log (ratio (u r) q.p₁ q.p₂ q.k₁ q.k₂)) (Ici t) t -
            derivWithin (fun r => Real.log (ratio (v r) q.p₁ q.p₂ q.k₁ q.k₂)) (Ici t) t| < 4 * ε)

variable {x : State} {g u : ℝ → State} {s H h t S N a b T K L α β ε : ℝ}
  {P : Set Lattice} {R G : Finset Order}

theorem residual_miss (pre : Prefix x g s H t u) (miss : forcedEndpoint g s H x = none) :
    forcedEndpoint g t H (u t) = none := by
  apply (forcedEndpoint_eq_none_iff pre.date.2).mpr
  rintro ⟨v,init,hv⟩
  obtain ⟨w,start,hw⟩ := pre.arc.glue hv pre.date.1 pre.date.2 init.symm
  exact (forcedEndpoint_eq_none_iff (pre.date.1.trans pre.date.2)).mp miss
    ⟨w,start.trans pre.init,hw⟩

/-- Apply the datewise clauses of the screen to any surviving family
which passes (59). The original miss rules out a fresh arrival along
the attained prefix, at every date where the clauses hold. -/
theorem at_date (pre : Prefix x g s H h u) (hs : 0 ≤ s)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g s H x = none) (date : t ∈ Ioo s h)
    (ha : 0 ≤ a) (hα : 0 < α) (ht : 2 ≤ T) (wide : b ≤ T*a^2)
    (large : 36 * Real.sqrt (2/α) ≤ T*a^((7:ℝ)/4))
    (kept : Kept (u t) P R K β)
    (test : ∀ e ∈ R, tests (u t) S N a b (64/α/T^3) ε e)
    (cap : ∀ F ⊆ R, (∑ e ∈ F, c (u t) e) < 2*S)
    (sub : G ⊆ R) (ok : Kept (u t) P G L α) :
    Applies g u t H R G N T α ε := by
  have pre' := pre.restrict (Ioo_subset_Icc_self date)
  have cu := (ok.big.trans (cap G sub)).le
  have hS : 0 ≤ S := by linarith only [(mul_nonneg hα.le (Z_nn (u t))).trans cu]
  have ht' := one_le_two.trans ht
  have t0 := zero_le_one.trans ht'
  have high (f) (hf : f ∈ R) := (test f hf).2.2.1.le
  have score (f) (hf : f ∈ R) :
      32 * (2*S/α) / T^3 * SquareErrors.weight (u t) f < ε * c (u t) f := by
    rw [show 32 * (2*S/α) / T^3 = (64/α/T^3) * S by ring]
    exact (test f hf).2.2.2
  intro e he
  refine ⟨(test e he).1, ?_⟩
  intro v same
  have low := (test e he).2.1.le
  have hl := SquareWeights.longest_one kept he
  have eq := records hS ha t0 low wide high same
  refine ⟨eq, ?_⟩
  intro rival
  have cv : α * Z (v t) ≤ 2*S := rival.trans <| le_trans
    (Finset.sum_le_sum fun f hf => (eq f (sub hf)).2.2.2.ge) (cap G sub).le
  constructor
  · intro arc
    exact price ⟨hs.trans date.1.le,pre'.date.2⟩ cg (residual_miss pre' miss) arc
      ha hα ht' hl low large cu cv same
  intro h' force future arc common
  have d₁ : t ∈ Ico s h := ⟨date.1.le,date.2⟩
  have d₂ : t ∈ Ico t h' := ⟨le_rfl,future⟩
  have hu := (le_div_iff₀' hα).mpr cu
  have hv := (le_div_iff₀' hα).mpr cv
  refine ⟨SquareSensitivity.single (k := e.1) (p := e.2) pre.arc arc d₁ d₂ common.symm
    ht hl hu hv same (kept.positive e he) (score e he), ?_⟩
  intro q inside smaller
  refine SquareSensitivity.four q pre.arc arc d₁ d₂ common.symm ht hu hv
    (fun _ hf => SquareWeights.longest_one kept (inside hf)) ?_
    (fun f hf => kept.positive f (inside hf)) (fun f hf => score f (inside hf))
  intro f hf j hj
  have nn := zero_le_one.trans (SquareWeights.longest_one kept (inside hf))
  exact same j (hj.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ nn (smaller f hf) 2) t0))

end
end APulso.SquarePrice
