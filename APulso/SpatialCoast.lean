import APulso.RowSupremum
import APulso.SpatialIteration
import APulso.TimeCoast
import APulso.TimeEquation

/-! Spatial exponential summability at positive dates of the actual coast.
The envelope is chosen on the attained prefix before the restart date. -/

namespace APulso.TimeContinuation
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set Filter Topology
noncomputable section

variable {a : State} {t T : ℝ}

/-- Both orders in §1.28.9. The larger sum lets each row take its own
supremum. The initial envelope A need not have an exponential weight. -/
theorem weighted_restart (live : t ∈ (flowPrefix a).attained) (hT : T ∈ Ioc 0 t)
    {A : Lattice → ℝ} (ha : Summable A)
    (bound : ∀ y ∈ Icc 0 t, ∀ k, ‖(PeriodicIVP.flow.value a y).val k‖ ≤ A k)
    (small : Real.sqrt (2 * Real.exp 1 * T) * (Real.exp (1/4) * ∑' k, A k) ≤ 1/8) :
    RowSupremum.Bounds (fun (x : Icc 0 T) k => Real.exp (Real.sqrt x.val * length k) *
      ‖(PeriodicIVP.flow.value a (t - T + x.val)).val k‖) (2 * Real.exp (1/4) * ∑' k, A k) := by
  let b := t - T
  have hb : 0 ≤ b := sub_nonneg.mpr hT.2
  have mem (x : ℝ) (hx : x ∈ Icc 0 T) : b+x ∈ Icc 0 t :=
    ⟨add_nonneg hb hx.1, by unfold b; linarith [hx.2]⟩
  have hna (k) := (norm_nonneg _).trans (bound 0 ⟨le_rfl,live.1⟩ k)
  have cont (k) : ContinuousOn (fun x : ℝ => coast a b x k) (Icc 0 T) :=
    (Brocot.coefficient_cont live k).comp (continuous_const.add continuous_id).continuousOn mem
  have eq (x : ℝ) (hx : x ∈ Ioc 0 T) :=
    coast_step (a := a) hb hx.1.le
      ⟨add_nonneg hb hx.1.le, fun m h => (mem x ⟨hx.1.le,hx.2⟩).2.trans_lt (live.2 m h)⟩
  obtain ⟨M,hm,mass,maj⟩ := weighted_envelope hT.1 ha hna small (coast a b)
    (fun x hx => bound _ (mem x hx)) cont eq
  have : Nonempty (Icc 0 T) := ⟨⟨0,le_rfl,hT.1.le⟩⟩
  have sums := RowSupremum.bound (b := fun (x : Icc 0 T) k =>
    Real.exp (Real.sqrt x.val * length k) * ‖(PeriodicIVP.flow.value a (b+x.val)).val k‖)
    hm (fun _ _ => by positivity) (fun x => maj x.val x.property)
  exact { sums with sum_sup_le := sums.sum_sup_le.trans mass }

/-- A positive attained date supplies the hypothesis of §1.28.6.
Here the weight and the time of restart are chosen after the date. -/
theorem coast_exponential (live : t ∈ (flowPrefix a).attained) (ht : 0 < t) :
    ∃ s : ℝ, 0 < s ∧ Summable (fun k =>
      Real.exp (s * length k) * ‖(PeriodicIVP.flow.value a t).val k‖) := by
  obtain ⟨A,ha,_,bound⟩ := coast_inputs live
  let cost (x : ℝ) := Real.sqrt (2 * Real.exp 1 * x) * (Real.exp (1/4) * ∑' k, A k)
  have c : Continuous cost := by unfold cost; fun_prop
  have small : ∀ᶠ T in 𝓝[>] (0:ℝ), cost T < 1/8 :=
    (c.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (gt_mem_nhds (by norm_num [cost]))
  have within : ∀ᶠ T in 𝓝[>] (0:ℝ), T ∈ Ioc 0 t := Ioc_mem_nhdsGT ht
  obtain ⟨T,hT,hs⟩ := (within.and small).exists
  have sums := weighted_restart live hT ha bound hs.le
  refine ⟨Real.sqrt T, Real.sqrt_pos.2 hT.1, ?_⟩
  simpa only [sub_add_cancel] using sums.summable ⟨T,hT.1.le,le_rfl⟩

/-- Failure of every exponential weight excludes every positive attained
unforced past, regardless of what prescribed force could have produced the state. -/
theorem no_coast_past {v : State}
    (fail : ∀ s : ℝ, 0 < s → ¬ Summable (fun k => Real.exp (s * length k) * ‖v.val k‖))
    (live : t ∈ (flowPrefix a).attained) (ht : 0 < t) :
    PeriodicIVP.flow.value a t ≠ v := by
  rintro rfl
  obtain ⟨s,hs,sm⟩ := coast_exponential live ht
  exact fail s hs sm

end
end APulso.TimeContinuation
