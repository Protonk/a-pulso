import APulso.TerminalRows
import APulso.SquarePartition

/-! One upper bound per dyadic band. The row and the date may both
be chosen after the band, independently of all other choices. -/

namespace APulso.LineScale
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Set
open scoped Classical
noncomputable section

abbrev band (F : Finset Lattice) (n : ℕ) :=
  SquarePartition.band length F ((2:ℝ)^n)

/-- A fresh finite set is allowed at every use. -/
def Thin (C : ℝ) (F : Finset Lattice) : Prop :=
  ∀ n : ℕ, ((band F n).card : ℝ) ≤ C * (2:ℝ)^(2*n)

structure Envelope (u : ℝ → State) (s T : ℝ) (d : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ d n
  summable : Summable d
  row : ∀ (t : ℝ), t ∈ Ico s T → ∀ (n : ℕ) (p : Lattice),
    (2:ℝ)^n ≤ length p → length p < 2 * (2:ℝ)^n →
    (2:ℝ)^(2*n) * ‖(u t).val p‖^2 ≤ d n

theorem Thin.mono {C : ℝ} {F G : Finset Lattice} (thin : Thin C F) (sub : G ⊆ F) :
    Thin C G := by
  intro n
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ sub)))
    (thin n)

/-- At or above the dyadic cutoff, the squared H³ norm of the state
times `(1/4)^n` bounds the row's squared amplitude times squared frequency. -/
theorem dyadic_row_bound_h3 {n : ℕ} {p : Lattice} (lo : (2:ℝ)^n ≤ length p) (v : State) :
    length p ^ 2 * ‖v.val p‖ ^ 2 ≤ (1/4:ℝ)^n * ‖hilbert3 v‖ ^ 2 := by
  have nn : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have pp := nn.trans lo
  have ht : 0 ≤ length p := norm_nonneg _
  have a : ‖length p ^ 3 • v.val p‖ ≤ ‖hilbert3 v‖ :=
    lp.norm_apply_le_norm (by norm_num) (hilbert3 v) p
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at a
  have b := pow_le_pow_left₀ (by positivity) a 2
  have eq : (1/4 : ℝ)^n = (((2:ℝ)^n) ^ 2)⁻¹ := by
    rw [one_div, inv_pow,← pow_mul, mul_comm n, pow_mul]
    norm_num
  rw [eq,le_inv_mul_iff₀ (by positivity)]
  apply le_trans _ b
  rw [mul_pow,← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ length p * length p := mul_le_mul_of_nonneg_right lo ht
    _ ≤ length p ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ pp (by decide)

@[deprecated (since := "2026-12-31")] alias smooth := dyadic_row_bound_h3

end
end APulso.LineScale
