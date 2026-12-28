import APulso.WorkIntervals

/-! The selection of pairs can depend on the state at the late visit. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Filter Set
noncomputable section

def amplitudeSum (u : State) (S : Set Lattice) : ℝ := ∑' k : S, ‖u.val k‖

def absoluteRedistribution (u : State) (S : Set Lattice) : ℝ :=
  ∑' k : S, |redistribution u k|

theorem absoluteRedistribution_bound (u : State) (S : Set Lattice) :
    absoluteRedistribution u S ≤ amplitudeSum u S * (6 * (sizeAt 1 u.val * sizeAt 2 u.val)) := by
  have h := (summable_masses u.property.1.1
    (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)).2.1
  unfold absoluteRedistribution amplitudeSum
  rw [← tsum_mul_right]
  exact ((redistribution_sum u).summable.abs.subtype S).tsum_le_tsum
    (fun k => redistribution_bound u k) ((h.subtype S).mul_right _)

theorem amplitudeSum_list (u : State) (S : Finset Lattice) :
    amplitudeSum u S ^ 2 ≤ S.card * energy u := by
  have h : HasSum (fun k => ‖u.val k‖ ^ 2) (energy u) := by
    simpa [profile,energy_eq] using squares u 0 (by decide)
  change (∑' k : S, ‖u.val k‖) ^ 2 ≤ _
  rw [Finset.tsum_subtype S (fun k => ‖u.val k‖)]
  have a := abs_list (fun k => ‖u.val k‖) S
  simp only [abs_norm] at a
  exact a.trans (mul_le_mul_of_nonneg_left
    ((h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans h.tsum_eq.le) (by positivity))

/-- The same viscous loss pays for the selection, however many rows it contains. -/
theorem redistribution_price (u : State) (S : Set Lattice) {L : ℝ} (hL : 0 ≤ L) :
    2 * L * absoluteRedistribution u S ≤
      6 * (loss u + L ^ 2 * amplitudeSum u S ^ 2 * slopeSize u) := by
  apply (mul_le_mul_of_nonneg_left (absoluteRedistribution_bound u S) (by positivity :
    0 ≤ 2 * L)).trans
  rw [loss_eq,slopeSize]
  linarith only [sq_nonneg (sizeAt 2 u.val - L * amplitudeSum u S * sizeAt 1 u.val)]

/-- One date works for all sets, including the rows with zero work or a
chosen tolerance on the work. Both the allowance and the factor are arbitrary. -/
theorem late_redistribution {a : State} {H : ℝ} (stop : PeriodicIVP.flow.limit a = some H)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ioo (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ InteriorZeros a s ∧
        let u := PeriodicIVP.flow.value a s
        slopeSize u < (N:ℝ)/16384 ∧
        (1 + L^2 * B) * N * (1 + slopeSize u) < production u - loss u ∧
        ∀ S : Set Lattice, amplitudeSum u S ^ 2 ≤ B * N →
          2 * L * absoluteRedistribution u S < 6 * production u := by
  filter_upwards [late_interior_rise stop (M := 1 + L^2 * B) (by positivity)] with n h
  obtain ⟨s,hs,live,zeros,cap,rise⟩ := h
  refine ⟨s,hs,live,zeros,cap,rise,?_⟩
  let u := PeriodicIVP.flow.value a s
  change (1 + L^2 * B) * n * (1 + slopeSize u) < production u - loss u at rise
  intro S budget
  have y : 0 ≤ slopeSize u := sq_nonneg _
  have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left budget (sq_nonneg L)) y
  apply (redistribution_price u S hL).trans_lt
  linarith only [rise,p,Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) y,
    mul_nonneg (mul_nonneg (sq_nonneg L) hB) (Nat.cast_nonneg (α := ℝ) n)]

theorem late_redistribution_list {a : State} {H : ℝ} (stop : PeriodicIVP.flow.limit a = some H)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧
        let u := PeriodicIVP.flow.value a s
        slopeSize u < (N:ℝ)/16384 ∧ (N:ℝ) * (1 + slopeSize u) < production u - loss u ∧
        ∀ S : Finset Lattice, (S.card:ℝ) ≤ B * N →
          2 * L * (∑ k ∈ S, |redistribution u k|) < 6 * production u := by
  have e : 0 ≤ energy a := sq_nonneg _
  filter_upwards [late_redistribution stop (mul_nonneg hB e) hL] with n h
  obtain ⟨s,hs,live,_,cap,rise,all⟩ := h
  let u := PeriodicIVP.flow.value a s
  refine ⟨s,⟨hs.1.le,hs.2⟩,live,cap,?_,?_⟩
  · have y : 0 ≤ slopeSize u := sq_nonneg _
    apply lt_of_le_of_lt _ rise
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  intro S card
  have drop : energy u ≤ energy a := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (FlowEnergy.nonincrease a live.1 live.2) 2
  have budget : amplitudeSum u S ^ 2 ≤ B * energy a * n :=
    (amplitudeSum_list u S).trans ((mul_le_mul card drop (sq_nonneg _) (by positivity)).trans_eq
      (by ring))
  have g := all S budget
  change 2 * L * (∑' k : S, |redistribution u k|) < 6 * production u at g
  rw [Finset.tsum_subtype S (fun k => |redistribution u k|)] at g
  exact g

end
end APulso.Brocot
