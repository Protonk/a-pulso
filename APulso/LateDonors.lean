import APulso.BandRate
import APulso.DonorSplit
import APulso.DonorSpread
import APulso.WorkTotals

/-! At a finite stop, avoiding many direct donors costs more than
any integrable allowance in the squared-slope weighted test. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter MeasureTheory
noncomputable section

variable {a : State} {b H M K : ℝ} {f : ℝ → ℝ}

def ManyDirect (u v : State) (N : ℕ) (M : ℝ) : Prop :=
  ∀ F : Finset Lattice, F.card ≤ N →
    ∃ q ∉ F, length q ≤ N ∧ DirectlySupplied u v q N M

/-- Fix the comparison date and the allowance before choosing the window.
The two lists, in ManyDirect and DirectlySupplied.donor, come last. -/
theorem late_donors (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (M : ℝ) (hk : 0 ≤ K) (hf : IntegrableOn f (Ico b H)) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ b ≤ s ∧
        let u := PeriodicIVP.flow.value a s
        (N:ℝ)/131072 ≤ slopeSize u ∧ slopeSize u < (N:ℝ)/16384 ∧
        (ManyDirect u (PeriodicIVP.flow.value a b) N M ∨
          K * slopeSize u + f s < slopeSize u * uncoveredTotal u) := by
  let v := PeriodicIVP.flow.value a b
  let A := 1 + donorCost (energy a) v M + 262144*K
  have ha : 0 < A := by
    have := energy_nn a
    unfold A donorCost
    positivity
  filter_upwards [late_band stop hb (hf.const_mul 262144) ha] with n h
  obtain ⟨s,hs,live,bs,low,cap,rise⟩ := h
  let u := PeriodicIVP.flow.value a s
  refine ⟨s,hs,live,bs,low,cap,?_⟩
  apply or_iff_not_imp_right.mpr
  intro small
  have cost : slopeSize u * uncoveredTotal u ≤ K * slopeSize u + f s := le_of_not_gt small
  have nn := Nat.cast_nonneg (α := ℝ) n
  have y : 0 ≤ slopeSize u := sq_nonneg _
  have r : 0 ≤ uncoveredTotal u := tsum_nonneg (uncovered_nn u)
  have e : energy u ≤ energy a := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (FlowEnergy.nonincrease a live.1 live.2) 2
  have c : donorCost (energy u) v M + 262144*K ≤ A := by
    unfold A donorCost
    linarith only [e]
  have bound : 2 * (n:ℝ) * uncoveredTotal u ≤ 262144 * (K * slopeSize u + f s) := by
    change (n:ℝ)/131072 ≤ slopeSize u at low
    linarith only [mul_le_mul_of_nonneg_right low r,cost]
  change A * n * slopeSize u + n * (262144 * f s) < bandGain n u at rise
  apply direct_outside u v M
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c nn) y,
    mul_le_mul_of_nonneg_left bound nn,rise]

/-- The allowance need only majorize the cost on the attained half-open
interval. No convention for a nonexistent final state is required. -/
theorem direct_of_majorant (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (M : ℝ) (hk : 0 ≤ K) (hf : IntegrableOn f (Ico b H))
    (pay : ∀ s ∈ Ico b H, let u := PeriodicIVP.flow.value a s
      slopeSize u * uncoveredTotal u ≤ K * slopeSize u + f s) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ b ≤ s ∧
      ManyDirect (PeriodicIVP.flow.value a s) (PeriodicIVP.flow.value a b) N M := by
  filter_upwards [eventually_ge_atTop 4,late_donors stop hb M hk hf] with n hn h
  obtain ⟨s,hs,live,bs,_,_,alt⟩ := h
  exact ⟨s,hs,live,bs,alt.resolve_right (not_lt.mpr (pay s ⟨bs,hs.2.trans (span H hn).2.1⟩))⟩

/-- It suffices to integrate the positive part of the signed test on
growing rows, weighted by the squared slope. -/
theorem direct_of_uncovered (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (M : ℝ)
    (hf : IntegrableOn (fun s => let u := PeriodicIVP.flow.value a s
      slopeSize u * uncoveredTotal u) (Ico b H)) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ b ≤ s ∧
      ManyDirect (PeriodicIVP.flow.value a s) (PeriodicIVP.flow.value a b) N M := by
  apply direct_of_majorant stop hb M le_rfl hf
  intro s _
  simp only [zero_mul, zero_add, le_refl]

/-- A test involving totals alone, with no choice of donors or recipients. -/
theorem direct_of_overlap (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (M : ℝ) (hk : 0 ≤ K) (hf : IntegrableOn f (Ico b H))
    (pay : ∀ s ∈ Ico b H, let u := PeriodicIVP.flow.value a s
      slopeSize u * (grossWork u - drawdown u) ≤ K * slopeSize u + f s) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ b ≤ s ∧
      ManyDirect (PeriodicIVP.flow.value a s) (PeriodicIVP.flow.value a b) N M := by
  apply direct_of_majorant stop hb M hk hf
  intro s hs
  let u := PeriodicIVP.flow.value a s
  exact (mul_le_mul_of_nonneg_left ((uncovered_total_le u).trans (compensation_le_overlap u))
    (show 0 ≤ slopeSize u from sq_nonneg _)).trans (pay s hs)

/-- Integrability with the full overlap gives the same conclusion. -/
theorem direct_of_integrable_overlap (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (M : ℝ)
    (hf : IntegrableOn (fun s => let u := PeriodicIVP.flow.value a s
      slopeSize u * (grossWork u - drawdown u)) (Ico b H)) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ b ≤ s ∧
      ManyDirect (PeriodicIVP.flow.value a s) (PeriodicIVP.flow.value a b) N M := by
  apply direct_of_overlap stop hb M le_rfl hf
  intro s _
  simp only [zero_mul, zero_add, le_refl]

/-- Without direct help the signed test itself must defeat every
proposed allowance. -/
theorem uncovered_of_avoidance (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (hk : 0 ≤ K) (hf : IntegrableOn f (Ico b H))
    (avoid : ∀ s ∈ Ico b H, let u := PeriodicIVP.flow.value a s
      ∀ q, 0 < gain u q → ∀ k, rowWork u k < 0 → effect u k u.val q ≤ 0) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ b ≤ s ∧
        let u := PeriodicIVP.flow.value a s
        K * slopeSize u + f s < slopeSize u * uncoveredTotal u := by
  filter_upwards [eventually_ge_atTop 4,late_donors stop hb 1 hk hf] with n hn h
  obtain ⟨s,hs,live,bs,_,_,alt⟩ := h
  refine ⟨s,hs,live,bs,alt.resolve_left ?_⟩
  intro many
  obtain ⟨q,_,_,direct⟩ := many ∅ (by simp)
  obtain ⟨k,_,_,gives,helps⟩ := direct.donor zero_le_one ∅ (by simp)
  exact (avoid s ⟨bs,hs.2.trans (span H hn).2.1⟩ q direct.1.spread.grows k gives).not_gt helps

/-- If every donor fails to help every growing row, the work sent by
non-donors must itself defeat each proposed allowance. -/
theorem price_of_avoidance (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (hk : 0 ≤ K) (hf : IntegrableOn f (Ico b H))
    (avoid : ∀ s ∈ Ico b H, let u := PeriodicIVP.flow.value a s
      ∀ q, 0 < gain u q → ∀ k, rowWork u k < 0 → effect u k u.val q ≤ 0) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ico (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ b ≤ s ∧
        let u := PeriodicIVP.flow.value a s
        K * slopeSize u + f s < slopeSize u * compensation u := by
  filter_upwards [uncovered_of_avoidance stop hb hk hf avoid] with n h
  obtain ⟨s,hs,live,bs,large⟩ := h
  let u := PeriodicIVP.flow.value a s
  exact ⟨s,hs,live,bs,large.trans_le
    (mul_le_mul_of_nonneg_left (uncovered_total_le u) (sq_nonneg _))⟩

end
end APulso.Brocot
