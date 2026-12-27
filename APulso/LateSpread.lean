import APulso.EffectList
import APulso.Distributed

/-! A rapid rise forces many rows with a distributed response. Choose
the row before the list of observers, with no restriction on frequency. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter Finset
noncomputable section

theorem spread_outside (u : State) (L : ℝ) {N : ℕ}
    (rise : (1 + 4 * L ^ 2) * N * (energy u * slopeSize u) < production u - loss u)
    (F : Finset Lattice) (size : F.card ≤ N) :
    ∃ k ∉ F, Spread u k N L := by
  have first : HasSum (fun k => if k ∈ F then energy u * slopeSize u else 0)
      (F.card * (energy u * slopeSize u)) := by
    have h := hasSum_sum (s := F) (fun k _ => hasSum_ite_eq k (energy u * slopeSize u))
    simpa only [sum_ite_eq,sum_const,nsmul_eq_mul] using h
  have second := (inputSquares_sum u).mul_left (4 * L ^ 2 * N)
  have := energy_nn u
  have y : 0 ≤ slopeSize u := sq_nonneg _
  by_contra! no
  have le : production u - loss u ≤
      F.card * (energy u * slopeSize u) + 4 * L ^ 2 * N * (energy u * slopeSize u) := by
    apply hasSum_le _ (gain_sum u) (first.add second)
    intro k
    have c := inputSquares_nn u k
    split
    · exact (gain_bound u k).trans (le_add_of_nonneg_right (by positivity))
    · rw [zero_add]
      exact le_of_not_gt (no k ‹_›)
  have a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size : (F.card:ℝ) ≤ N)
    (show 0 ≤ energy u * slopeSize u by positivity)
  linarith only [le,a,rise]

/-- In each sufficiently late window choose one time. No set of N
signed keys contains every witness. Each witness works simultaneously
for all input and output lists of at most N keys. -/
theorem late_spread {a : State} {H : ℝ} (stop : PeriodicIVP.flow.limit a = some H)
    (L : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧
      let u := PeriodicIVP.flow.value a s
      ∀ F : Finset Lattice, F.card ≤ N → ∃ k ∉ F, Spread u k N L := by
  have e := energy_nn a
  filter_upwards [late_rise stop ((1 + 4 * L ^ 2) * (1 + energy a)) (by positivity)]
    with n hn
  obtain ⟨s,hs,live,rise⟩ := hn
  let u := PeriodicIVP.flow.value a s
  have eu : energy u ≤ 1 + energy a :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (FlowEnergy.nonincrease a live.1 live.2) 2).trans
      (le_add_of_nonneg_left zero_le_one)
  have y : 0 ≤ slopeSize u := sq_nonneg _
  refine ⟨s,hs,live,spread_outside u L ?_⟩
  refine lt_of_le_of_lt ?_ rise
  calc
    _ ≤ (1 + 4 * L ^ 2) * n * ((1 + energy a) * (1 + slopeSize u)) := by gcongr; linarith
    _ = _ := by ring

end
end APulso.Brocot
