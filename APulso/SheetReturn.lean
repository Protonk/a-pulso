import APulso.HeatMoments

/-! Restriction to a subgroup of Fourier keys. On any retained output
the exact error in commuting the restriction with self-advection comes
from the omitted field paired with itself. -/

namespace APulso.SheetReturn
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot FourierProducts Diameters
open scoped Classical
noncomputable section

variable (H : AddSubgroup Lattice)

/-- Retain all the rows in the subgroup, or all the others. -/
def part (inside : Bool) (u : State) : State := by
  let keep (k : Lattice) := decide (k ∈ H) = inside
  refine ⟨fun k => if keep k then u.val k else 0, ?_, ?_⟩
  · let w := fun k => if keep k then (1:ℝ) else 0
    have even (k : Lattice) : w (-k) = w k := by simp [w, keep]
    simpa [w, ite_smul] using MildState.even_weight w even u.property.1
  · refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ u.property.2
    intro k
    by_cases h : keep k
    · simp [h, profile]
    · simp [h, profile, sq_nonneg]

def kept := part H true
def omitted := part H false

@[simp] theorem kept_row (u : State) (k : Lattice) :
    (kept H u).val k = if k ∈ H then u.val k else 0 := by
  simp [kept, part]

@[simp] theorem omitted_row (u : State) (k : Lattice) :
    (omitted H u).val k = if k ∈ H then 0 else u.val k := by
  simp [omitted, part]

variable {H} {k : Lattice}

theorem opposite (hk : k ∈ H) (q : Lattice) : k-q ∈ H ↔ q ∈ H :=
  ⟨fun h => by simpa using H.sub_mem hk h, H.sub_mem hk⟩

theorem split (hk : k ∈ H) (u : State) (q : Lattice) :
    incoming u k q = incoming (kept H u) k q + incoming (omitted H u) k q := by
  simp only [incoming_eq, kept_row, omitted_row, opposite hk]
  split <;> simp

theorem residual (hk : k ∈ H) (u : State) :
    bilinear u.val u.val k - bilinear (kept H u).val (kept H u).val k =
      bilinear (omitted H u).val (omitted H u).val k := by
  rw [sub_eq_iff_eq_add']
  exact (incoming_sum u k).unique (by
    simpa only [← split hk] using
      (incoming_sum (kept H u) k).add (incoming_sum (omitted H u) k))

theorem at_rate (hk : k ∈ H) (u : State) (r : ℝ) :
    grouped u k r - grouped (kept H u) k r = grouped (omitted H u) k r := by
  rw [sub_eq_iff_eq_add']
  simp only [grouped, ← Finset.sum_add_distrib, ← split hk]

/-- Exact extra term on a row retained in a forced motion. -/
theorem equation {v : ℝ → State} {f : ℝ → Coeffs} {l b t : ℝ} (hv : Arc v f l b)
    (ht : t ∈ Set.Ico l b) (hk : k ∈ H) :
    HasDerivWithinAt (fun s => (kept H (v s)).val k)
      (vectorField 1 (kept H (v t)).val k + f t k +
        bilinear (omitted H (v t)).val (omitted H (v t)).val k) (Set.Ici t) t := by
  simp only [kept_row, hk, if_true]
  refine (hv.equation t ht k).congr_deriv ?_
  rw [← residual hk]
  simp only [vectorField, PeriodicStability.laplacian,
    kept_row, hk, if_true]
  abel

theorem goes_out {u : State} {p q : Lattice} (hk : p+q ∈ H) (hp : p ∉ H)
    (active : combined u p q ≠ 0)
    (alone : ∀ r s, p+q = r+s →
      length p ^ 2 + length q ^ 2 = length r ^ 2 + length s ^ 2 →
      p ≠ r → p ≠ s → u.val r ≠ 0 → u.val s ≠ 0 → False) :
    grouped (omitted H u) (p+q) (length p ^ 2 + length q ^ 2) = combined u p q := by
  have hq : q ∉ H := fun h => hp (by simpa using H.sub_mem hk h)
  have same : combined (omitted H u) p q = combined u p q := by
    simp [combined_eq, both, hp, hq]
  rw [← same]
  apply exact_group (by rwa [same])
  intro r s out rate pr ps hr hs
  apply alone r s out rate pr ps
  · exact fun h => hr (by simp [h])
  · exact fun h => hs (by simp [h])

theorem heat {u : State} {r : ℝ}
    (witness : grouped (omitted H u) k r ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ,
      (∑' n : ℕ, Real.exp (-(n : ℝ) * t) • grouped (omitted H u) k n) ≠ 0 :=
  HeatMoments.grouped_nonzero witness hd

end
end APulso.SheetReturn
