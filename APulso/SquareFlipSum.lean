import APulso.SquareFlip
import APulso.SquareRemainder

/-! At separated radial cuts, one choice of signs realizes the sum of
the individual changes at every observed row. The logarithmic rates
on all squares in the observed ball use this same state. -/

namespace APulso.SquareFlip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot RelayOrders RelayPositive FourierProducts SupplyBound SquareRate SquareRemainder Finset
open scoped InnerProductSpace
noncomputable section

variable {C : Finset ℝ} {R l : ℝ} {u v : State} {p p' k k' : Lattice}

private theorem edge_change (g : Coeffs)
    (same : ∀ j, length j ≤ l → u.val j = v.val j) (cut : longest (k,p) ≤ l) :
    adjustment v g k p / c v (k,p) - adjustment u g k p / c u (k,p) =
      change u (drive v g - drive u g) k p / c u (k,p) := by
  obtain ⟨hk,hq,hp⟩ : length k ≤ l ∧ length (k-p) ≤ l ∧ length p ≤ l := by
    simpa only [longest, max_le_iff] using cut
  have row := (same k hk).symm
  have denom : c v (k,p) = c u (k,p) := by
    simp only [c, incoming_eq, sub_sub_cancel, row, (same _ hq).symm, (same _ hp).symm]
  have diff (q : Lattice) (hq : length q ≤ l) (ha : length (k-q) ≤ l) :
      orderedDrive v g k q - orderedDrive u g k q =
        variation u (drive v g - drive u g) k q := by
    simp only [orderedDrive, correction, variation, incoming_eq, row, (same _ hq).symm,
      (same _ ha).symm, Pi.sub_apply, map_sub, sub_apply, along, inner_sub_left, inner_sub_right,
      inner_add_right, Complex.add_re, Complex.sub_re]
    ring
  rw [denom, ← sub_div, adjustment, adjustment, change, ← diff p hp hq,
    ← diff (k-p) hq (by rwa [sub_sub_cancel])]
  ring

private theorem variation_sum (u : State) (d : ℝ → Coeffs) (C : Finset ℝ) (k p : Lattice) :
    variation u (∑ r ∈ C, d r) k p = ∑ r ∈ C, variation u (d r) k p := by
  induction C using Finset.induction_on with
  | empty => simp [variation, along]
  | @insert r C hr ih =>
    rw [sum_insert hr, sum_insert hr, ← ih]
    simp only [variation, Pi.add_apply, map_add, add_apply, along, inner_add_left,
      inner_add_right, Complex.add_re]
    ring

private theorem edge_sum {F : ℝ → State} (g : Coeffs)
    (same : ∀ j, length j ≤ l → u.val j = v.val j)
    (each : ∀ r ∈ C, ∀ j, length j ≤ l → u.val j = (F r).val j)
    (total : ∀ j, length j ≤ l → drive v g j - drive u g j =
      ∑ r ∈ C, (drive (F r) g j - drive u g j)) (cut : longest (k,p) ≤ l) :
    adjustment v g k p / c v (k,p) - adjustment u g k p / c u (k,p) =
      ∑ r ∈ C, (adjustment (F r) g k p / c (F r) (k,p) - adjustment u g k p / c u (k,p)) := by
  obtain ⟨hk,hq,hp⟩ : length k ≤ l ∧ length (k-p) ≤ l ∧ length p ≤ l := by
    simpa only [longest, max_le_iff] using cut
  let d := fun r => drive (F r) g - drive u g
  have eq : change u (drive v g - drive u g) k p = change u (∑ r ∈ C, d r) k p := by
    simp only [change, variation, sub_sub_cancel, d, Finset.sum_apply, Pi.sub_apply,
      total k hk, total p hp, total (k-p) hq]
  rw [edge_change g same cut, eq, change, variation_sum, variation_sum, ← sum_add_distrib,
    mul_sum, Finset.sum_div]
  exact sum_congr rfl fun r hr => (edge_change g (each r hr) cut).symm

/-- Additivity of the drive on the observed rows suffices. The four
denominators are fixed and each replacement is real linear in the drive. -/
theorem balance_sum {F : ℝ → State} (g : Coeffs)
    (same : ∀ j, length j ≤ l → u.val j = v.val j)
    (each : ∀ r ∈ C, ∀ j, length j ≤ l → u.val j = (F r).val j)
    (total : ∀ j, length j ≤ l → drive v g j - drive u g j =
      ∑ r ∈ C, (drive (F r) g j - drive u g j)) (h₁₁ : longest (k,p) ≤ l)
    (h₂₂ : longest (k',p') ≤ l) (h₁₂ : longest (k',p) ≤ l) (h₂₁ : longest (k,p') ≤ l) :
    balance v g p p' k k' - balance u g p p' k k' =
      ∑ r ∈ C, (balance (F r) g p p' k k' - balance u g p p' k k') := by
  have edge := fun {k p : Lattice} (h : longest (k,p) ≤ l) => edge_sum g same each total h
  simp only [balance, sum_sub_distrib, sum_add_distrib]
  have a := edge h₁₁
  have b := edge h₂₂
  have c := edge h₁₂
  have d := edge h₂₁
  simp only [sum_sub_distrib] at a b c d
  linarith only [a,b,c,d]

/-- Start with the larger cuts and perform the smallest reversal last.
Before that reversal all rows through r + l still agree, including the
boundary when two successive cuts are exactly l apart. -/
theorem drive_sum (u : State) (lo : ∀ r ∈ C, R ≤ r)
    (sep : ∀ r ∈ C, ∀ s ∈ C, r < s → r + l ≤ s) :
    ∃ v : State, (∀ j, length j ≤ R → u.val j = v.val j) ∧
      (∀ j, ‖v.val j‖ = ‖u.val j‖) ∧
      ∀ (g : Coeffs) k, length k ≤ l → drive v g k - drive u g k =
        ∑ r ∈ C, (drive (flip r u) g k - drive u g k) := by
  induction C using Finset.induction_on_min generalizing R with
  | empty => exact ⟨u, fun _ _ => rfl, fun _ => rfl, by simp⟩
  | insert r C least ih =>
    have hr := mem_insert_self r C
    have stop := lo r hr
    have next : ∀ s ∈ C, max R (r+l) ≤ s := fun s hs =>
      max_le (lo s (mem_insert_of_mem hs)) (sep r hr s (mem_insert_of_mem hs) (least s hs))
    obtain ⟨v,same,norms,added⟩ := ih next (fun a ha b hb =>
      sep a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    refine ⟨flip r v, ?_, fun j => (size r v j).trans (norms j), ?_⟩
    · intro j hj
      rw [row, if_pos (hj.trans stop)]
      exact same j (hj.trans (le_max_left ..))
    intro g k hk
    have step : drive (flip r v) g k - drive v g k = drive (flip r u) g k - drive u g k := by
      simp only [drive, Pi.add_apply, add_sub_add_right_eq_sub]
      exact (locality (r := r) hk (fun j hj => same j (hj.trans (le_max_right ..)))).symm
    have out : r ∉ C := fun hr => lt_irrefl r (least r hr)
    rw [sum_insert out, ← added g k hk, ← step, sub_add_sub_cancel]

/-- One state realizes the sum of all the increments, simultaneously
for every force and every observed square. On a positive square the
heat term in the logarithmic rate depends only on the keys. -/
theorem additive (u : State) (hl : l ≤ R) (lo : ∀ r ∈ C, R ≤ r)
    (sep : ∀ r ∈ C, ∀ s ∈ C, r < s → r + l ≤ s) :
    ∃ v : State, (∀ j, length j ≤ R → u.val j = v.val j) ∧
      (∀ j, ‖v.val j‖ = ‖u.val j‖) ∧
      (∀ (g : Coeffs) k, length k ≤ l → drive v g k - drive u g k =
        ∑ r ∈ C, (drive (flip r u) g k - drive u g k)) ∧
      ∀ (g : Coeffs) p p' k k', longest (k,p) ≤ l → longest (k',p') ≤ l →
        longest (k',p) ≤ l → longest (k,p') ≤ l →
        balance v g p p' k k' - balance u g p p' k k' =
          ∑ r ∈ C, (balance (flip r u) g p p' k k' - balance u g p p' k k') := by
  obtain ⟨v,same,norms,total⟩ := drive_sum u lo sep
  refine ⟨v,same,norms,total,?_⟩
  have each : ∀ r ∈ C, ∀ j, length j ≤ l → u.val j = (flip r u).val j := by
    intro r hr j hj
    rw [row, if_pos ((hj.trans hl).trans (lo r hr))]
  intro g p p' k k'
  exact balance_sum (F := fun r => flip r u) g (fun j hj => same j (hj.trans hl)) each (total g)

end
end APulso.SquareFlip
