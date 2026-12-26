import APulso

/-! A family of short histories with exact return to rest and fixed action. -/

namespace APulso.Example
open Toromi.Lifetime Toromi.Lifetime.Certificate Real Filter
open scoped Topology
noncomputable section

variable {N : ℕ} (h : 0 < N)

export APulso.Shear (wave wave_observable wave_size wave_live wave_flow)
open APulso.Shear APulso.Replay

include h in
/-- Three kicks with zero net impulse and zero final velocity in a vanishing
time interval. Their action and total kick mass are independent of N. -/
theorem loop :
    ∃ w : History (shearState 0) (shearState 0),
      w.elapsed = 2 * (log 2 / (N:ℝ)^2) ∧ w.impulse = 0 ∧
      3 * w.kickMass = 3 / 4 ∧ w.action = 1 / 192 := by
  have zero : wave h 0 = shearState 0 := by
    apply Subtype.ext
    rw [linear h 0, zero_smul]
    exact (zero_smul ℝ _).symm
  let cs : List Move := [⟨1,1/12⟩, ⟨1/2,-1/8⟩, ⟨1/2,1/24⟩]
  have v : Valid cs := by norm_num [cs, Valid]
  have finish : wave h (run rest cs).x = shearState 0 := by
    rw [show (run rest cs).x = 0 by norm_num [cs, run, step, rest], zero]
  suffices result : ∃ w : History (wave h 0) (wave h (run rest cs).x),
      w.elapsed = 2 * (log 2 / (N:ℝ)^2) ∧ w.impulse = 0 ∧
      3 * w.kickMass = 3 / 4 ∧ w.action = 1 / 192 by
    rwa [zero, finish] at result
  refine ⟨execute h cs v, ?_, ?_, ?_, ?_⟩
  · rw [execute_elapsed]
    norm_num [cs, duration, Real.log_div]
    ring
  · rw [execute_impulse, linear]
    norm_num [cs]
  · rw [execute_kickMass]
    norm_num [cs]
  · rw [execute_action]
    norm_num [cs, run, step, rest]

/-- Small elapsed time, zero net impulse and exact return to rest do not
force the discounted observable to approach one, even with a strict margin. -/
theorem short_loop {ε : ℝ} (he : 0 < ε) :
    ∃ w : History (shearState 0) (shearState 0),
      0 < w.elapsed ∧ w.elapsed < ε ∧ w.impulse = 0 ∧ w.cost ≤ 3 / 4 ∧
      w.weight * observable (shearState 0) = exp (-(1:ℝ) / 192) := by
  have ht : Tendsto (fun n : ℕ => 2 * (log 2 / (n:ℝ)^2)) atTop (𝓝 0) := by
    have grow := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_const_nhds (x := log 2)).div_atTop grow).const_mul 2
  obtain ⟨n,hn,small⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (gt_mem_nhds he))).exists
  obtain ⟨w,time,net,mass,act⟩ := loop hn
  refine ⟨w, ?_, time.trans_lt small, net, w.cost_le_kickMass.trans_eq mass, ?_⟩
  · rw [time]
    have : 0 < log 2 := log_pos (by norm_num)
    positivity
  · rw [History.weight, act, shear_zero, mul_one, neg_div]

end
end APulso.Example
