import APulso.LineWork
import APulso.SupplyLabels

/-! A bound on the supply lines at each occupied output can replace
a bound on the number of output rows. Each output uses its own
arithmetic step. The lines themselves may be infinite. -/

namespace APulso.LineWork
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Brocot Finset
open scoped Classical
noncomputable section

/-- For an occupied row p, cover the transported keys of every
nonzero ordered input by at most C |p|² lines of step p. -/
def Supported (v : State) (C : ℝ) (p : Lattice) : Prop :=
  v.val p = 0 ∨ ∃ R : Finset Lattice, (R.card : ℝ) ≤ C * length p ^ 2 ∧
    ∀ q, incoming v p q ≠ 0 → ∃ a ∈ R, ∃ j : ℤ, q = a + j • p

/-- The source estimate is needed only on occupied rows. -/
theorem sources (v : State) {C : ℝ} (hc : 0 ≤ C) {F : Finset Lattice}
    (ok : ∀ p ∈ F, v.val p ≠ 0 →
      ‖bilinear v.val v.val p‖ ^ 2 ≤ length p ^ 2 * (C * inputSquares v p)) :
    ∑ p ∈ F, |work v p| ≤ (1 + C * energy v) * slopeSize v := by
  let bound (p) := profile 1 v.val p ^ 2 + C * inputSquares v p
  have nn (p) : 0 ≤ bound p :=
    add_nonneg (sq_nonneg _) (mul_nonneg hc (inputSquares_nn v p))
  have each (p) (hp : p ∈ F) : |work v p| ≤ bound p := by
    by_cases h : v.val p = 0
    · simpa [work,h] using nn p
    have ne : p ≠ 0 := fun z => h (z ▸ v.property.1.1)
    exact charge v p (zero_lt_one.trans_le (frequency_gap ne)) (ok p hp h)
  have total : HasSum bound ((1+C*energy v) * slopeSize v) := by
    rw [add_mul,one_mul,mul_assoc]
    exact (squares v 1 (by decide)).add ((inputSquares_sum v).mul_left C)
  exact (sum_le_sum each).trans
    ((total.summable.sum_le_tsum F (fun p _ => nn p)).trans_eq total.tsum_eq)

/-- Count the contributing orders themselves. No relation between
the choices at different outputs is needed. -/
theorem few (v : State) {C : ℝ} (hc : 0 ≤ C) {F : Finset Lattice}
    (ok : ∀ p ∈ F, v.val p ≠ 0 → ∃ Q : Finset Lattice, (Q.card : ℝ) ≤ C * length p ^ 2 ∧
      ∀ q, incoming v p q ≠ 0 → q ∈ Q) :
    ∑ p ∈ F, |work v p| ≤ (1 + C * energy v) * slopeSize v := by
  apply sources v hc
  intro p hp ne
  obtain ⟨Q,cap,hit⟩ := ok p hp ne
  have eq : bilinear v.val v.val p = ∑ q ∈ Q, incoming v p q :=
    (incoming_sum v p).tsum_eq.symm.trans (tsum_eq_sum fun q hq => by
      by_contra n
      exact hq (hit q n))
  rw [eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    ((incoming_list v p Q).trans ?_)
  exact (mul_le_mul_of_nonneg_right cap (inputSquares_nn v p)).trans_eq (by ring)

/-- Count whole lines instead. On each line the square-sum estimate
uses decay along that line, regardless of the number of inputs. -/
theorem lines (v : State) {C : ℝ} (hc : 0 ≤ C) {F : Finset Lattice}
    (ok : ∀ p ∈ F, Supported v C p) :
    ∑ p ∈ F, |work v p| ≤ (1 + 16*C*energy v) * slopeSize v := by
  apply sources v (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hc)
  intro p hp ne
  have nz : p ≠ 0 := fun z => ne (z ▸ v.property.1.1)
  obtain ⟨R,cap,hit⟩ := (ok p hp).resolve_left ne
  let D := {q | incoming v p q ≠ 0}
  have bound := SupplyLabels.label_cost v nz D R hit
  have cover := (incoming_sum v p).norm_le_of_bounded (ReturnQuota.series v p D).hasSum
    (fun q => by
      by_cases h : incoming v p q = 0 <;> simp [D,h])
  refine (pow_le_pow_left₀ (norm_nonneg _) cover 2).trans (bound.trans ?_)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap
    (by norm_num : (0:ℝ) ≤ 16)) (inputSquares_nn v p)).trans_eq (by ring)

end
end APulso.LineWork
