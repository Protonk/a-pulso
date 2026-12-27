import APulso.DrawdownClock
import APulso.WorkMask

/-! The discarded rows may change at each date. Integrate a continuous
lower bound valid for every choice of list, without requiring measurable
choices of the discarded keys. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set MeasureTheory
noncomputable section

def excess (u : State) (B : ℝ) : ℝ :=
  max (drawdown u - B * Real.sqrt (slopeSize u)) 0

theorem excess_le {u : State} (v : State) {M E : ℝ} (hM : 0 ≤ M)
    (e : energy u ≤ E) {K : ℕ} {A : Finset Lattice} (size : A.card ≤ K) :
    excess u (2 * Real.sqrt E * (M * wiener v.val + Real.sqrt (K * E))) ≤
      ∑' k, if k ∈ A ∨ ‖u.val k‖ ≤ M * ‖v.val k‖ then 0 else max (-rowWork u k) 0 := by
  let rest := fun k => if k ∈ A ∨ ‖u.val k‖ ≤ M * ‖v.val k‖ then 0 else max (-rowWork u k) 0
  have nn (k) : 0 ≤ rest k := by unfold rest; split <;> simp
  have sr : Summable rest := Summable.of_nonneg_of_le nn
    (fun k => by unfold rest; split <;> simp) (drawdown_sum u).summable
  apply max_le _ (tsum_nonneg nn)
  rw [sub_le_iff_le_add]
  apply le_trans _ (add_le_add le_rfl (coveredWork_bound v hM e size))
  apply hasSum_le _ (drawdown_sum u) (sr.hasSum.add (coveredWork_sum u v M A).hasSum)
  intro k
  unfold rest coveredWork
  split
  · rw [zero_add]; exact max_le (neg_le_abs _) (abs_nonneg _)
  · simp

theorem excess_unbounded {a : State} {b H : ℝ} (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (B M : ℝ) :
    ∃ t ∈ Ico b H, M < ∫ s in b..t, excess (PeriodicIVP.flow.value a s) B ^ 2 := by
  let u := PeriodicIVP.flow.value a
  obtain ⟨t,ht,large⟩ := drawdown_unbounded stop hb (2*M + B^2 * energy (u b))
  have live := ((endpoint_iff a H).mp stop).2.1 (show t ∈ Ico 0 H from ⟨hb.1.trans ht.1,ht.2⟩)
  have c : ContinuousOn (fun s => slopeSize (u s)) (Icc b t) :=
    ((sobolev_path _ a (by decide : 1 ≤ 3) live.1 live.2).pow 2).mono (Icc_subset_Icc_left hb.1)
  have d := (drawdown_cont live).mono (Icc_subset_Icc_left hb.1)
  have r : ContinuousOn (fun s => excess (u s) B) (Icc b t) :=
    (d.sub (c.sqrt.const_mul B)).sup continuousOn_const
  have ci := (c.const_mul (2*B^2)).intervalIntegrable_of_Icc ht.1 (μ := volume)
  have ri := ((r.pow 2).const_mul 2).intervalIntegrable_of_Icc ht.1 (μ := volume)
  simp only [Pi.pow_apply] at ri
  have le : (∫ s in b..t, drawdown (u s) ^ 2) ≤
      ∫ s in b..t, 2 * excess (u s) B ^ 2 + 2 * B^2 * slopeSize (u s) := by
    apply intervalIntegral.integral_mono_on ht.1
      ((d.pow 2).intervalIntegrable_of_Icc ht.1) (ri.add ci)
    intro s _
    have p : drawdown (u s) ≤ excess (u s) B + B * Real.sqrt (slopeSize (u s)) :=
      sub_le_iff_le_add.mp (le_max_left ..)
    have sq := sq_nonneg (excess (u s) B - B * Real.sqrt (slopeSize (u s)))
    have bound := pow_le_pow_left₀ (drawdown_nn _) p 2
    rw [sub_sq,mul_pow,Real.sq_sqrt (by unfold slopeSize; positivity)] at sq
    rw [add_sq,mul_pow,Real.sq_sqrt (by unfold slopeSize; positivity)] at bound
    simp only [Pi.pow_apply]
    linarith only [sq,bound]
  rw [intervalIntegral.integral_add ri ci,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at le
  have bal := FlowEnergy.balance a hb.1 ht.1 live.2
  change energy (u t) + 2 * (∫ s in b..t, slopeSize (u s)) = energy (u b) at bal
  have save := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (energy_nn (u t))).trans_eq bal) (sq_nonneg B)
  refine ⟨t,ht,?_⟩
  change _ < ∫ s in b..t, excess (u s) B ^ 2
  linarith only [save,large,le]

end
end APulso.Brocot
