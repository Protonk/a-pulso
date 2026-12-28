import APulso.TimeCoast
import APulso.TimeContinuation
import APulso.TimeEquation
import APulso.QuietWork

/-! Analyticity on attained positive time intervals. A separate disc
is allowed at every date. No radius is required at launch or at a stop. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set Filter Topology APulso.TimeContinuation
noncomputable section

variable {a : State} {H : ℝ}

/-- Put the date strictly inside the diameter by restarting slightly earlier. -/
theorem coefficient_analytic (live : Ico 0 H ⊆ (flowPrefix a).attained) (k : Lattice) :
    AnalyticOnNhd ℝ (fun t => (PeriodicIVP.flow.value a t).val k) (Ioo 0 H) := by
  intro t ht
  obtain ⟨T,lo,hi⟩ := exists_between ht.2
  have last := live (show T ∈ Ico 0 H from ⟨ht.1.le.trans lo.le,hi⟩)
  obtain ⟨A,ha,nn,bound⟩ := coast_inputs last
  obtain ⟨δ,hd,small⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ) < 1/8) (∑' p, A p)
  obtain ⟨R,hr,short⟩ := exists_between
    (lt_min ht.1 (lt_min (sub_pos.mpr lo) (half_pos (sq_pos_of_pos hd))))
  obtain ⟨rt,rt',rδ⟩ := lt_min_iff.mp short |>.imp_right (fun h => lt_min_iff.mp h)
  let b := t - R
  have hb : 0 ≤ b := sub_nonneg.mpr rt.le
  have mem (x : ℝ) (hx : x ∈ Ico 0 (2*R)) : b+x ∈ Icc 0 T :=
    ⟨add_nonneg hb hx.1,by unfold b; linarith [hx.2]⟩
  have c (p : Lattice) : ContinuousOn (fun x : ℝ => TimeContinuation.coast a b x p) (Ico 0 (2*R)) :=
    (coefficient_cont last p).comp (continuous_const.add continuous_id).continuousOn mem
  have realStep (x : ℝ) (hx : x ∈ Ioo 0 (2*R)) :=
    coast_step (a := a) hb hx.1.le (live (show b+x ∈ Ico 0 H from
      ⟨(mem x ⟨hx.1.le,hx.2⟩).1,(mem x ⟨hx.1.le,hx.2⟩).2.trans_lt hi⟩))
  have an := continuation hr hd (by linarith) ha nn (by rw [mul_comm]; exact small.le)
    (TimeContinuation.coast a b) (fun x hx => bound _ (mem x hx)) c realStep k
  have date : t-b ∈ Ioo 0 (2*R) := by unfold b; constructor <;> linarith
  have sub : AnalyticAt ℝ (fun x => x-b) t := analyticAt_id.sub analyticAt_const
  apply ((an _ date).comp (f := fun x => x-b) sub).congr
  exact Eventually.of_forall fun x => by simp [TimeContinuation.coast]

theorem amplitude_sq_analytic (live : Ico 0 H ⊆ (flowPrefix a).attained) (k : Lattice) :
    AnalyticOnNhd ℝ (fun t => ‖(PeriodicIVP.flow.value a t).val k‖ ^ 2) (Ioo 0 H) := by
  intro t ht
  have h := coefficient_analytic live k t ht
  have inn := ((innerSL ℝ : CVec →L[ℝ] CVec →L[ℝ] ℝ).analyticAt_bilinear _).comp₂ h h
  apply inn.congr
  exact Eventually.of_forall fun x => real_inner_self_eq_norm_sq ((PeriodicIVP.flow.value a x).val k)

/-- Differentiate the squared amplitude on the real line, so no complex
analyticity of a conjugate or of a norm is needed. -/
theorem work_analytic (live : Ico 0 H ⊆ (flowPrefix a).attained) (k : Lattice) :
    AnalyticOnNhd ℝ (fun t => rowWork (PeriodicIVP.flow.value a t) k) (Ioo 0 H) := by
  let f := fun t => ‖(PeriodicIVP.flow.value a t).val k‖ ^ 2
  have hf : AnalyticOnNhd ℝ f (Ioo 0 H) := amplitude_sq_analytic live k
  intro t ht
  have h := hf t ht
  apply ((h.deriv.div_const (c := 2)).add
    ((analyticAt_const (v := length k ^ 2)).mul h)).congr
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have e : deriv f s = 2 * gain (PeriodicIVP.flow.value a s) k :=
    (((hf s hs).differentiableAt.hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ici s)).symm.trans
        ((gain_rate a k hs.1.le (live (show s ∈ Ico 0 H from ⟨hs.1.le,hs.2⟩)).2).derivWithin
          (uniqueDiffWithinAt_Ici s))
  simp only [Pi.add_apply,Pi.mul_apply,e,gain,f]
  ring

end
end APulso.Brocot
