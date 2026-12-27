import APulso.EffectList

/-! A rate at a single instant and growth since an earlier observation
answer different questions. Only attained states enter the comparison. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Toromi.PeriodicL2 Set
noncomputable section

theorem grew_before {a : State} {b t : ℝ} (hb : 0 ≤ b) (bt : b ≤ t)
    (live : t ∈ (flowPrefix a).attained) (k : Lattice)
    (more : ‖(PeriodicIVP.flow.value a b).val k‖ < ‖(PeriodicIVP.flow.value a t).val k‖) :
    ∃ r ∈ Ico b t, 0 < gain (PeriodicIVP.flow.value a r) k := by
  let u := PeriodicIVP.flow.value a
  let get := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp unweight
  have c : ContinuousOn (fun r => ‖(u r).val k‖ ^ 2) (Icc b t) := by
    apply (((get.continuous.comp_continuousOn (Arc.of_coast live).regular).norm.pow 2).mono
      (Icc_subset_Icc_left hb)).congr
    intro r _
    exact congrArg (fun z => ‖z‖ ^ 2) (unweight_modes (E := hilbert3 (u r))
      (u r).property.1.1 (fun _ => rfl) k).symm
  by_contra! no
  have le := SlowMode.decrease bt c (d := fun r => 2 * gain (u r) k)
    (fun r hr => gain_rate a k (hb.trans hr.1) (fun m hm => hr.2.trans (live.2 m hm)))
    (fun r hr => mul_nonpos_of_nonneg_of_nonpos (by norm_num) (no r hr))
  exact (pow_lt_pow_left₀ more (norm_nonneg _) (by decide : 2 ≠ 0)).not_ge le

/-- On a row doing negative work, keeping the pair helps the other
rows in total, while its current motion lowers their rates in total. -/
theorem donor_signs (u : State) (k : Lattice) (gives : rowWork u k < 0) :
    gain u k < 0 ∧ 0 < ∑' q, effect u k u.val q ∧ ∑' q, motionEffect u k q < 0 := by
  have strict : k ≠ 0 := by
    intro h
    simp [rowWork,h,u.property.1.1] at gives
  have pos : 0 < length k := zero_lt_one.trans_le (frequency_gap strict)
  have neg := mul_neg_of_pos_of_neg (pow_pos pos 2) gives
  rw [(effect_sum u k u.property.1).tsum_eq,(motionEffect_sum u k).tsum_eq]
  change _ ∧ 0 < -2 * rowWork u k ∧ -2 * motionWork u k < 0
  refine ⟨(sub_le_self _ (by positivity)).trans_lt gives,by linarith,?_⟩
  unfold motionWork
  linarith [sq_nonneg ‖bilinear u.val u.val k‖]

end
end APulso.Brocot
