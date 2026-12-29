import APulso.FourierProducts
import APulso.RelayOrders

/-! Reversing the signs beyond a cutoff changes the nonlinear input
at a short output only through pairs straddling the cutoff. -/

namespace APulso.SquareFlip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot FourierProducts
noncomputable section

private def rows (r : ℝ) (u : State) : Coeffs :=
  fun j => if length j ≤ r then u.val j else -u.val j

private theorem rows_size (r : ℝ) (u : State) (j : Lattice) :
    ‖rows r u j‖ = ‖u.val j‖ := by
  unfold rows
  split <;> simp

/-- Both members of a conjugate pair have the same sign change. -/
def flip (r : ℝ) (u : State) : State := by
  refine ⟨rows r u, ?_, ?_⟩
  · let sign := fun j => if length j ≤ r then (1 : ℝ) else -1
    have even (j : Lattice) : sign (-j) = sign j := by simp [sign, MildState.length_neg]
    unfold rows
    simpa [sign, ite_smul] using MildState.even_weight sign even u.property.1
  · unfold regular
    simp only [profile, rows_size]
    exact u.property.2

theorem row (r : ℝ) (u : State) (j : Lattice) :
    (flip r u).val j = if length j ≤ r then u.val j else -u.val j := rfl

theorem size (r : ℝ) (u : State) (j : Lattice) :
    ‖(flip r u).val j‖ = ‖u.val j‖ := rows_size r u j

variable {r l : ℝ} {u v : State} {k : Lattice}

private theorem mixed (hk : length k ≤ l)
    (same : ∀ j, r-l < length j → length j ≤ r+l → u.val j = v.val j)
    (p : Lattice) (lo : length p ≤ r) (hi : ¬ length (k-p) ≤ r) :
    u.val p = v.val p ∧ u.val (k-p) = v.val (k-p) := by
  have tri : length (k-p) ≤ length k + length p :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (RelayOrders.longest_le k p))
  have nk : 0 ≤ length k := norm_nonneg _
  constructor <;> apply same <;> linarith

/-- Only the rows in the half-open band about the cutoff matter. -/
theorem band (hk : length k ≤ l)
    (same : ∀ j, r-l < length j → length j ≤ r+l → u.val j = v.val j) :
    bilinear (flip r u).val (flip r u).val k - bilinear u.val u.val k =
      bilinear (flip r v).val (flip r v).val k - bilinear v.val v.val k := by
  rw [← ((incoming_sum (flip r u) k).sub (incoming_sum u k)).tsum_eq,
      ← ((incoming_sum (flip r v) k).sub (incoming_sum v k)).tsum_eq]
  apply tsum_congr
  intro q
  simp only [incoming_eq, row]
  by_cases hp : length (k-q) ≤ r <;> by_cases hq : length q ≤ r
  · simp [hp, hq]
  · have h := mixed hk same (k-q) hp (by simpa only [sub_sub_cancel] using hq)
    rw [sub_sub_cancel] at h
    rw [h.1, h.2]
  · have h := mixed hk same q hq hp
    rw [h.1, h.2]
  · simp [hp, hq]

theorem locality (hk : length k ≤ l)
    (same : ∀ j, length j ≤ r+l → u.val j = v.val j) :
    bilinear (flip r u).val (flip r u).val k - bilinear u.val u.val k =
      bilinear (flip r v).val (flip r v).val k - bilinear v.val v.val k :=
  band hk (fun j _ hj => same j hj)

end
end APulso.SquareFlip
