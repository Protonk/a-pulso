import APulso.HistoryContinuous
import APulso.CutTailEnergy

/-! Sum the absolute work lost to an allowance and a further finite
list of erasures. Only the lower edge of the band is needed. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set Brocot Finset
noncomputable section

variable {u g : ℝ → State} {s T A N : ℝ} {V Z : Lattice → ℝ}

private theorem amplitude_slope (v : State) :
    HasSum (fun p => (length p * ‖v.val p‖)^2) (slopeSize v) := by
  simpa only [profile,pow_one,slopeSize] using squares v 1 (by decide)

/-- The convolution bound pays for the same lower cutoff at each output. -/
theorem mixCost_band_sq (v : State) (hz : V 0 = 0) {H : ℝ}
    (h : HasSum (fun p => (length p * V p)^2) H) (np : 0 < N)
    (F : Finset Lattice) (high : ∀ p ∈ F, N ≤ length p) :
    N * (∑ p ∈ F, mixCost V v p ^ 2) ≤ 312 * (H * slopeSize v) := by
  have conv := SupplyConvolution.bound hz (by simp [v.property.1.1]) h (amplitude_slope v)
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) ((conv.1.sum_le_tsum F
    (fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _))).trans conv.2)
  intro p hp
  have pp := np.trans_le (high p hp)
  refine (mul_le_mul_of_nonneg_right (high p hp) (sq_nonneg _)).trans_eq ?_
  change length p * mixCost V v p ^ 2 = (length p * mixCost V v p)^2 / length p
  field_simp

/-- Place the output derivative on either the current amplitude or the
allowance. The resulting two Cauchy–Schwarz bounds are equal. -/
private theorem mix_pair (v : State) (hz : V 0 = 0) {H W : ℝ}
    (h : HasSum (fun p => (length p * V p)^2) H)
    (w : HasSum (fun p => (length p * Z p)^2) W)
    (np : 0 < N) (F : Finset Lattice) (high : ∀ p ∈ F, N ≤ length p) :
    (∑ p ∈ F, length p * Z p * mixCost V v p) ≤
      Real.sqrt (312 * (W * H) * slopeSize v) / Real.sqrt N := by
  have cap := (w.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq w.tsum_eq
  have wn : 0 ≤ W := (sum_nonneg fun _ _ => sq_nonneg _).trans cap
  apply (le_div_iff₀' (Real.sqrt_pos.mpr np)).mpr
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt np.le]
  refine (mul_le_mul_of_nonneg_left
    (sum_mul_sq_le_sq_mul_sq F (fun p => length p * Z p) (mixCost V v)) np.le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul cap (mixCost_band_sq v hz h np F high)
    (mul_nonneg np.le (sum_nonneg fun _ _ => sq_nonneg _)) wn).trans_eq ?_
  ring

private theorem list_pair (v : State) (k : ℕ) (np : 0 < N)
    (F : Finset Lattice) (high : ∀ p ∈ F, N ≤ length p) :
    (∑ p ∈ F, ‖v.val p‖ * Real.sqrt (k * inputSquares v p)) ≤
      Real.sqrt (k * energy v) * slopeSize v / N := by
  have yn : 0 ≤ slopeSize v := sq_nonneg _
  have h := inputSquares_sum v
  have cap := (h.summable.sum_le_tsum F (fun p _ => inputSquares_nn v p)).trans_eq h.tsum_eq
  have inp : (∑ p ∈ F, (Real.sqrt (k * inputSquares v p)) ^ 2) ≤
      k * (energy v * slopeSize v) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg k))
    rw [mul_sum]
    exact sum_congr rfl fun p _ => Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg k)
      (inputSquares_nn v p))
  apply (le_div_iff₀' np).mpr
  rw [← Real.sqrt_sq yn, ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg k) (energy_nn v))]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq F (fun p => ‖v.val p‖)
    (fun p => Real.sqrt (k * inputSquares v p))) (sq_nonneg N)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul (high_energy_le_slope v np.le F high) inp
    (sum_nonneg fun _ _ => sq_nonneg _) yn).trans_eq ?_
  ring

/-- The cost of erasing all orders failing the test at any of the three
keys and up to k further orders per output. The finite lists gain a
full power of the lower cutoff. -/
theorem historyCost_band_le (v : State) (hv : Allowance V) (ha : 1 ≤ A)
    (k : ℕ) (np : 0 < N) (F : Finset Lattice) (high : ∀ p ∈ F, N ≤ length p) :
    (∑ p ∈ F, historyCost V A k v p) ≤
      6 * Real.sqrt 312 * A * Real.sqrt (∑' p, (length p * V p)^2) * slopeSize v /
        Real.sqrt N + 2 * Real.sqrt (k * energy v) * slopeSize v / N := by
  let H := ∑' p, (length p * V p)^2
  have hn : 0 ≤ H := tsum_nonneg fun _ => sq_nonneg _
  have yn : 0 ≤ slopeSize v := sq_nonneg _
  have an := zero_le_one.trans ha
  have input := mix_pair v hv.zero hv.slope.hasSum (amplitude_slope v) np F high
  have output := mix_pair v (by simp [v.property.1.1]) (amplitude_slope v)
    hv.slope.hasSum np F high
  have eq : Real.sqrt (312 * (H * slopeSize v) * slopeSize v) =
      Real.sqrt 312 * Real.sqrt H * slopeSize v := by
    rw [show 312 * (H * slopeSize v) * slopeSize v = 312 * H * slopeSize v ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq yn, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 312)]
  rw [mul_comm (slopeSize v) H,eq] at input
  rw [eq] at output
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left input (show 0 ≤ 4*A by positivity))
    (mul_le_mul_of_nonneg_left (list_pair v k np F high) zero_le_two))
    (mul_le_mul_of_nonneg_left output (show 0 ≤ 2*A by positivity))).trans_eq ?_)
  · simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold historyCost inputCost
    ring
  · unfold H
    ring

/-- One constant controls the cost along the whole run, including any
chosen finite subset above the lower cutoff. -/
theorem historyCost_band (run : Run u g s T) (hv : Allowance V) (ha : 1 ≤ A)
    (k : ℕ) : ∃ C > 0, ∀ y ∈ Ico s T, ∀ N : ℝ, 1 ≤ N → ∀ F : Finset Lattice,
      (∀ p ∈ F, N ≤ length p) →
      Real.sqrt N * (∑ p ∈ F, historyCost V A k (u y) p) ≤ C * slopeSize (u y) := by
  let B := 6 * Real.sqrt 312 * A * Real.sqrt (∑' p, (length p * V p)^2)
  let D := 2 * Real.sqrt (k * RelayLate.reserve (u s) g s T)
  have an := zero_le_one.trans ha
  have bn : 0 ≤ B := by unfold B; positivity
  have dn : 0 ≤ D := by unfold D; positivity
  refine ⟨B+D+1, by positivity, ?_⟩
  intro y hy R one F high
  have rp := zero_lt_one.trans_le one
  have root := Real.sqrt_pos.mpr rp
  have rn : Real.sqrt R ≤ R :=
    Real.sqrt_le_iff.mpr ⟨rp.le, le_self_pow₀ one (by decide)⟩
  have yn : 0 ≤ slopeSize (u y) := sq_nonneg _
  have cap : 2 * Real.sqrt (k * energy (u y)) ≤ D :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (run.energy_le hy) (Nat.cast_nonneg _))) zero_le_two
  refine (mul_le_mul_of_nonneg_left (historyCost_band_le (u y) hv ha k rp F high)
    root.le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ root.ne', add_mul, add_mul]
  refine le_trans (add_le_add le_rfl ?_) (le_add_of_nonneg_right (by positivity))
  refine (mul_le_mul_of_nonneg_right rn (by positivity)).trans ?_
  rw [mul_div_cancel₀ _ rp.ne']
  exact mul_le_mul_of_nonneg_right cap yn

end
end APulso.CutFlow
