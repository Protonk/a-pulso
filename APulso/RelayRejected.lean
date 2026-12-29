import APulso.RelaySurplus
import APulso.RelayOutside

/-! Current production away from the passing rows in §§1.32.10–11.
An omitted output tests the full product against the omitted velocity.
When a marked output fails, its majorant instead contains a product
with one omitted input. -/

namespace APulso.RelayRejected
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot SupplyBound RelayRoots RelayFirst
open RelayMarks (marked occupied Passing component direction)
open Finset Filter Real
open scoped Classical InnerProductSpace
noncomputable section

theorem interpolate (x : State) : slopeSize x ^ 2 ≤ X x * Z x := by
  have ys := (squares x 1 (by decide)).pow 2
  have xs := (X_sum x).mul_const (Z x)
  refine le_of_tendsto_of_tendsto ys xs (Eventually.of_forall fun S => ?_)
  simpa only [profile, pow_one] using RelayInputs.interpolate x S

private def pair (a b : Lattice → ℝ) (k : Lattice) := length k * a k * b k

private def mixed (x : State) (P : Set Lattice) (k : Lattice) :=
  length k * ∑' q, missing x P q * ‖x.val (k - q)‖

private def cheap (x : State) (k : Lattice) := sqrt (length k * inputSquares x k)

private theorem full (x : State) :
    HasSum (fun k => (length k * ‖x.val k‖) ^ 2) (slopeSize x) := by
  simpa only [profile, pow_one, slopeSize] using squares x 1 (by decide)

private theorem test (S : Finset Lattice) {a b : Lattice → ℝ} {A B : ℝ}
    (ha : HasSum (fun k => length k ^ 3 * a k ^ 2) A)
    (hb : (∑ k ∈ S, b k ^ 2 / length k) ≤ B) :
    (∑ k ∈ S, pair a b k) ≤ sqrt A * sqrt B := by
  have ann (k : Lattice) : 0 ≤ length k ^ 3 * a k ^ 2 :=
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have bnn (k : Lattice) : 0 ≤ b k ^ 2 / length k := div_nonneg (sq_nonneg _) (norm_nonneg _)
  have hA := (ha.summable.sum_le_tsum S fun k _ => ann k).trans_eq ha.tsum_eq
  have nn := (sum_nonneg fun k _ => ann k).trans hA
  rw [← sqrt_mul nn]
  apply le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul hA hb (sum_nonneg fun k _ => bnn k) nn)
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun k _ => ann k
  · exact fun k _ => bnn k
  intro k _
  unfold pair
  by_cases h : length k = 0
  · simp [h]
  exact le_of_eq (by field_simp)

private theorem test_mixed (x : State) (P : Set Lattice) (S : Finset Lattice)
    {a : Lattice → ℝ} {A : ℝ} (ha : HasSum (fun k => length k ^ 3 * a k ^ 2) A) :
    (∑ k ∈ S, pair a (mixed x P) k) ≤
      sqrt A * sqrt 312 * sqrt (SupplyConvolution.rest x P * slopeSize x) := by
  have h := SupplyConvolution.bound (by simp [missing, x.property.1.1])
    (by simp [x.property.1.1]) (SupplyConvolution.rest_sum x P) (full x)
  rw [mul_assoc, ← sqrt_mul (by norm_num : (0 : ℝ) ≤ 312)]
  exact test S ha ((h.1.sum_le_tsum S
    (fun k _ => div_nonneg (sq_nonneg _) (norm_nonneg _))).trans h.2)

private theorem test_cheap (x : State) (S : Finset Lattice) :
    (∑ k ∈ S, pair (fun q => ‖x.val q‖) (cheap x) k) ≤
      sqrt (Z x) * sqrt (energy x * slopeSize x) := by
  apply test S (Z_sum x)
  have h := inputSquares_sum x
  refine le_trans ?_ ((h.summable.sum_le_tsum S (fun k _ => inputSquares_nn x k)).trans_eq h.tsum_eq)
  apply sum_le_sum
  intro k _
  have nn : 0 ≤ length k := norm_nonneg _
  have p := inputSquares_nn x k
  rw [cheap, sq_sqrt (mul_nonneg nn p)]
  rcases nn.eq_or_lt with e | lt
  · simpa [← e] using p
  exact le_of_eq (by field_simp)

private theorem test_out (x : State) (P : Set Lattice) (S : Finset Lattice) :
    (∑ k ∈ S, pair (missing x P) (mixed x ∅) k) ≤
      sqrt (Zout x P) * sqrt 312 * slopeSize x := by
  have eq : SupplyConvolution.rest x ∅ = slopeSize x := by
    simpa [SupplyConvolution.rest, missing] using (full x).tsum_eq
  have h := test_mixed x ∅ S (Zout_sum x P)
  rwa [eq, sqrt_mul_self (show 0 ≤ slopeSize x from sq_nonneg _)] at h

private theorem outside (x : State) {k : Lattice} {P : Set Lattice} (hk : k ∉ P) :
    SupplyRoots.production x k ≤ pair (missing x P) (mixed x ∅) k := by
  have z : ‖x.val 0‖ = 0 := by simp [x.property.1.1]
  have len : 0 ≤ length k := norm_nonneg _
  have coef : ‖bilinear x.val x.val k‖ ≤ length k * ∑' q, ‖x.val q‖ * ‖x.val (k - q)‖ := by
    have sm := (incoming_sum x k).summable.norm
    have maj := (SupplyConvolution.converges (a := fun q => ‖x.val q‖)
      (b := fun q => ‖x.val q‖) z z (full x).summable (full x).summable k).mul_left (length k)
    rw [← (incoming_sum x k).tsum_eq, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm sm).trans (sm.tsum_le_tsum (ReturnQuota.at_output x k) maj)
  simp only [pair, mixed, missing, if_neg hk, Set.notMem_empty, ↓reduceIte,
    SupplyRoots.production, along, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ len
  exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left coef (norm_nonneg _))))

private theorem failed (u : ℝ → State) (P : RelayMarks.Rows) (k : Lattice) (t : ℝ) {η M : ℝ}
    (he : 0 < η) (hm : 0 ≤ M) (occ : 0 < ‖(u t).val k‖)
    (no : ¬ Passing u η M P (fun _ => ∅) k t t) :
    SupplyRoots.production (u t) k ≤
      M * pair (fun q => ‖(u t).val q‖) (cheap (u t)) k +
      (2 / η) * pair (fun q => ‖(u t).val q‖) (mixed (u t) (P t)) k := by
  have scale : SupplyRoots.production (u t) k =
      length k * ‖(u t).val k‖ * component u k t t := by
    rw [SupplyRoots.production, component, direction, along, along, ← Complex.coe_smul,
      inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    field_simp
  have h : component u k t t ≤ M * cheap (u t) k + (2 / η) * mixed (u t) (P t) k := by
    simpa only [cheap, mixed, missing, Set.notMem_empty, ↓reduceIte, mul_assoc] using
      SupplyBound.rejected (u t) k (P t) ∅ (b := component u k t t) hm he no
  rw [scale]
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (show 0 ≤ length k from norm_nonneg _) occ.le)).trans_eq ?_
  unfold pair
  ring

private theorem row (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (t : ℝ)
    (he : 0 < η) (hm : 0 ≤ M) (k : Lattice) :
    SupplyRoots.production (u t) k ≤
      (RelaySurplus.rows u s θ η M d t).indicator (SupplyRoots.production (u t)) k +
      pair (missing (u t) (marked u s θ η M d t)) (mixed (u t) ∅) k +
      (M * pair (fun q => ‖(u t).val q‖) (cheap (u t)) k +
        (2 / η) * pair (fun q => ‖(u t).val q‖) (mixed (u t) (marked u s θ η M d t)) k) := by
  let P := marked u s θ η M d
  have len : 0 ≤ length k := norm_nonneg _
  have nonneg : 0 ≤ M * pair (fun q => ‖(u t).val q‖) (cheap (u t)) k +
      (2 / η) * pair (fun q => ‖(u t).val q‖) (mixed (u t) (P t)) k := by
    have hn : 0 ≤ mixed (u t) (P t) k := by
      apply mul_nonneg len (tsum_nonneg _)
      intro q
      unfold missing
      split <;> positivity
    unfold pair cheap
    positivity
  by_cases hk : k ∈ P t
  · have zero : pair (missing (u t) (P t)) (mixed (u t) ∅) k = 0 := by
      simp [pair, missing, hk]
    rw [zero, add_zero]
    by_cases pass : Passing u η M P (fun _ => ∅) k t t
    · rw [Set.indicator_of_mem (show k ∈ RelaySurplus.rows u s θ η M d t from ⟨hk, pass⟩)]
      exact le_add_of_nonneg_right nonneg
    rw [Set.indicator_of_notMem (show k ∉ RelaySurplus.rows u s θ η M d t from
      fun h => pass h.2), zero_add]
    exact failed u P k t he hm (occupied hk) pass
  rw [Set.indicator_of_notMem (show k ∉ RelaySurplus.rows u s θ η M d t from
    fun h => hk h.1), zero_add]
  exact (outside (u t) hk).trans (le_add_of_nonneg_right nonneg)

/-- At the current date the omitted outputs cost a factor of √Zout.
When a marked row fails a test, one omitted input is measured in H¹. -/
theorem bound (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (t : ℝ) (he : 0 < η) (hm : 0 ≤ M) :
    (∑' k, SupplyRoots.production (u t) k) ≤ RelaySurplus.production u s θ η M d t +
      sqrt (Zout (u t) (marked u s θ η M d t)) * sqrt 312 * slopeSize (u t) +
      sqrt (Z (u t)) * (M * sqrt (energy (u t) * slopeSize (u t)) +
        (2 / η) * sqrt 312 * sqrt (SupplyConvolution.rest (u t) (marked u s θ η M d t) *
          slopeSize (u t))) := by
  let P := marked u s θ η M d t
  have hp := production_sum (u t)
  have hi := hp.indicator (RelaySurplus.rows u s θ η M d t)
  unfold RelaySurplus.production
  refine le_of_tendsto_of_tendsto hp.hasSum ((hi.hasSum.add_const _).add_const _)
    (Eventually.of_forall fun S => ?_)
  refine (sum_le_sum (fun k (_ : k ∈ S) => row u s θ η M d t he hm k)).trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  refine add_le_add (add_le_add le_rfl (test_out (u t) P S)) ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (test_cheap (u t) S) hm)
    (mul_le_mul_of_nonneg_left (test_mixed (u t) P S (Z_sum (u t)))
      (show 0 ≤ 2 / η by positivity))).trans_eq ?_
  unfold P
  ring

end
end APulso.RelayRejected
