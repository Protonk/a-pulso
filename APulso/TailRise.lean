import APulso.Distributed

/-! The date of a rapid rise can precede the choice of the rows to
be tested. Recompute all interactions at that date. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter
noncomputable section

/-- At this state, omitting any N rows leaves substantial production
from the surviving rows alone. The loss on the right is the original one. -/
theorem after_omission (u : State) {N : ℕ} {M : ℝ} (hM : 0 < M)
    (rise : (M + 20 * energy u) * N * (1 + slopeSize u) < production u - loss u)
    (S : Rows) (count : S.keys.card ≤ N) :
    loss u / 2 + M * N * (1 + slopeSize u) < production (omitRows S u) ∧
    ∃ k ∉ S.keys, ∃ l ∉ S.keys, length k < length l ∧
      rowWork (omitRows S u) k < 0 ∧ 0 < rowWork (omitRows S u) l := by
  have e := energy_nn u
  have y : 0 ≤ slopeSize u := sq_nonneg _
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count : (S.keys.card:ℝ) ≤ N)
    (show 0 ≤ 20 * energy u * slopeSize u by positivity)
  have bound : loss u / 2 + M * N * (1 + slopeSize u) < production (omitRows S u) := by
    linarith only [mixed_bound S u, rise,h,mul_nonneg e (Nat.cast_nonneg (α := ℝ) N)]
  have l : 0 ≤ loss u := by rw [loss_eq]; positivity
  obtain ⟨k,j,lt,neg,pos⟩ := exchange (omitRows S u) (lt_of_le_of_lt (by positivity) bound)
  have outside (q : Lattice) (ne : rowWork (omitRows S u) q ≠ 0) : q ∉ S.keys := by
    intro hq
    apply ne
    rw [rowWork, omitRows_apply, if_pos hq,inner_zero_left,Complex.zero_re]
  exact ⟨bound,k,outside k neg.ne,j,outside j pos.ne',lt,neg,pos⟩

/-- Choose a tolerance, then the date, then the list S. A row outside
S is growing. Remove its pair alone. The absolute response recorded
in S can be made arbitrarily small relative to the actual gain.
At that same date the complementary state has positive production
even for lists with no length restriction. -/
theorem late_responses {a : State} {H : ℝ} (stop : PeriodicIVP.flow.limit a = some H)
    (L : ℝ) (hL : 0 < L) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧
      let u := PeriodicIVP.flow.value a s
      L * N * (1 + slopeSize u) < production u - loss u ∧
      ∀ S : Rows, S.keys.card ≤ N →
        (loss u / 2 + L * N * (1 + slopeSize u) < production (omitRows S u) ∧
          ∃ k ∉ S.keys, ∃ l ∉ S.keys, length k < length l ∧
            rowWork (omitRows S u) k < 0 ∧ 0 < rowWork (omitRows S u) l) ∧
        ((∑ q ∈ S.keys, length q) ≤ N →
          ∃ k ∉ S.keys, 0 < gain u k ∧
            L * (∑ q ∈ S.keys, |outsideReceipt (Rows.pair k) u q|) < gain u k) := by
  let C := L + 20 * energy a + L * (2 + 8 * energy a)
  have e₀ := energy_nn a
  have hp : 0 < C := by unfold C; positivity
  filter_upwards [late_rise stop C hp] with n hn
  obtain ⟨s,hs,live,rise⟩ := hn
  let u := PeriodicIVP.flow.value a s
  have e : energy u ≤ energy a := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (FlowEnergy.nonincrease a live.1 live.2) 2
  have y : 0 ≤ slopeSize u := sq_nonneg _
  have eu := energy_nn u
  have plenty (A : ℝ) (hA : A ≤ C) :
      A * n * (1 + slopeSize u) < production u - loss u :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)) (by positivity)) rise
  have b : L + 20 * energy u ≤ C := by
    unfold C
    exact (by linarith : L + 20 * energy u ≤ L + 20 * energy a).trans
      (le_add_of_nonneg_right (by positivity))
  refine ⟨s,hs,live,plenty L (by linarith),?_⟩
  intro S size
  refine ⟨after_omission u hL (plenty _ b) S size, ?_⟩
  intro keySum
  apply distributed u _ L hL.le
  have h : energy u + L * (2 + 8 * energy u) ≤ C := by
    unfold C
    nlinarith only [hL,e,e₀,mul_le_mul_of_nonneg_left e hL.le]
  calc
    _ ≤ (n:ℝ) * (energy u * slopeSize u) +
        L * (n * ((2 + 8 * energy u) * slopeSize u)) :=
      add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right keySum (by positivity)) hL.le)
    _ = (energy u + L * (2 + 8 * energy u)) * n * slopeSize u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    _ < _ := plenty _ h

end
end APulso.Brocot
