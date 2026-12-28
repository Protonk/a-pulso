import APulso.RedistributionRise
import APulso.RowHistory

/-! At a late rise, discard a chosen list and every row still below a
growing multiple of its size on an earlier date. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Filter Set
noncomputable section

def coveredKeys (u v : State) (N : ℕ) (A : Finset Lattice) : Set Lattice :=
  {k | k ∈ A ∨ ‖u.val k‖ ≤ Real.sqrt N * ‖v.val k‖}

variable {u v a : State} {b s H L : ℝ} {N : ℕ}

theorem covered_amplitude (u v : State) (A : Finset Lattice) (size : A.card ≤ N) :
    amplitudeSum u (coveredKeys u v N A) ^ 2 ≤
      2 * (energy u + wiener v.val ^ 2) * N := by
  let S := coveredKeys u v N A
  have mask : HasSum (fun k => if k ∈ A then ‖u.val k‖ else 0) (amplitudeSum u A) := by
    have h : amplitudeSum u A = ∑ k ∈ A, ‖u.val k‖ :=
      Finset.tsum_subtype A (fun k => ‖u.val k‖)
    rw [h]
    simpa only [Finset.sum_ite_eq] using hasSum_sum (s := A) (fun k _ => hasSum_ite_eq k ‖u.val k‖)
  have amp (w : State) : HasSum (fun k => ‖w.val k‖) (wiener w.val) :=
    (summable_masses w.property.1.1
      (lower_order w.property.1.1 (by decide : 3 ≤ 5) w.property.2)).2.1.hasSum
  have both := mask.add ((amp v).mul_left (Real.sqrt N))
  have bound : amplitudeSum u S ≤ amplitudeSum u A + Real.sqrt N * wiener v.val := by
    rw [← both.tsum_eq]
    apply ((amp u).summable.subtype S).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      _ _ both.summable
    · intro k _
      split <;> positivity
    · intro k
      rcases k.property with hit|small
      · rw [if_pos hit]
        exact le_add_of_nonneg_right (by positivity)
      exact small.trans (le_add_of_nonneg_left (by split <;> positivity))
  apply (pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _) bound 2).trans
  have list := (amplitudeSum_list u A).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (energy_nn u))
  have gap := sq_nonneg (amplitudeSum u A - Real.sqrt N * wiener v.val)
  rw [add_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [sub_sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at gap
  linarith only [list,gap]

theorem positive_outside (u : State) (S : Set Lattice)
    (small : absoluteRedistribution u S < 6 * production u) :
    ∃ k ∉ S, 0 < redistribution u k := by
  have h := (redistribution_sum u).summable
  have total := h.tsum_subtype_add_tsum_subtype_compl S
  rw [(redistribution_sum u).tsum_eq] at total
  have inside : ∑' k : S, redistribution u k ≤ absoluteRedistribution u S :=
    (h.subtype S).tsum_le_tsum (fun _ => le_abs_self _) (h.abs.subtype S)
  by_contra! none
  have outside : ∑' k : (Sᶜ : Set Lattice), redistribution u k ≤ 0 := tsum_nonpos fun k => none k k.property
  linarith only [total,small,inside,outside]

/-- Fix the earlier date before selecting the late visit. Each list may
then be chosen with the full present state in view. -/
theorem late_redistribution_history (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ioo (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ b < s ∧ InteriorZeros a s ∧
      let w := PeriodicIVP.flow.value a
      slopeSize (w s) < (N:ℝ)/16384 ∧ (N:ℝ) * (1 + slopeSize (w s)) < production (w s) - loss (w s) ∧
      ∀ A : Finset Lattice, A.card ≤ N →
        2 * L * absoluteRedistribution (w s) (coveredKeys (w s) (w b) N A) < 6 * production (w s) ∧
        ∃ k ∉ A, Real.sqrt N * ‖(w b).val k‖ < ‖(w s).val k‖ ∧
          0 < redistribution (w s) k ∧ ∃ r ∈ Ico b s, 0 < gain (w r) k := by
  let w := PeriodicIVP.flow.value a
  let B := 2 * (energy a + wiener (w b).val ^ 2)
  have nn : 0 ≤ B := by have := energy_nn a; unfold B; positivity
  filter_upwards [late_redistribution stop nn (zero_le_one.trans hL), opening_late hb.2,
    eventually_ge_atTop 1] with n h late one
  obtain ⟨s,hs,live,zeros,cap,rise,all⟩ := h
  have bs := late.trans_lt hs.1
  refine ⟨s,hs,live,bs,zeros,cap,?_,?_⟩
  · have y : 0 ≤ slopeSize (w s) := sq_nonneg _
    apply lt_of_le_of_lt _ rise
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  intro A card
  let S := coveredKeys (w s) (w b) n A
  have e : energy (w s) ≤ energy a := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (FlowEnergy.nonincrease a live.1 live.2) 2
  have small := all S ((covered_amplitude (w s) (w b) A card).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add e le_rfl) (by norm_num)) (by positivity)))
  refine ⟨small,?_⟩
  have abs : 0 ≤ absoluteRedistribution (w s) S := tsum_nonneg fun _ => abs_nonneg _
  obtain ⟨k,hk,pos⟩ := positive_outside (w s) S
    ((le_mul_of_one_le_left abs (show 1 ≤ 2 * L by linarith)).trans_lt small)
  have more : Real.sqrt n * ‖(w b).val k‖ < ‖(w s).val k‖ := lt_of_not_ge (not_or.mp hk).2
  have big := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ n by exact_mod_cast one)
  exact ⟨k,(not_or.mp hk).1,more,pos,grew_before hb.1 bs.le live k
    ((le_mul_of_one_le_left (norm_nonneg _) big).trans_lt more)⟩

end
end APulso.Brocot
