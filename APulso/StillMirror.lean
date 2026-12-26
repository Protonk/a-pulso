import APulso.CarryReflection
import APulso.StillStart

/-! Opposite vertical amplitudes exchange signed signals while preserving
the action and every fresh switch-off reading. -/

namespace APulso.Slice
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.Lifetime Set Vertical
noncomputable section

/-- A reflected initial velocity costs exactly the same single kick
from rest. Orthogonality preserves the norm at every frequency. -/
theorem mirror_size {a w : State} (gap : Vertical (a.val - w.val))
    (flat : ∀ k, w.val k 2 = 0) :
    minusOne (mirror a w).val = minusOne a.val := by
  have rev : Vertical ((mirror a w).val - w.val) := by rw [mirror_gap]; exact gap.neg
  apply tsum_congr
  intro k
  have h := congrFun (mirror_gap a w) k
  rw [Pi.sub_apply,Pi.neg_apply,Pi.sub_apply] at h
  apply congrArg (fun x : ℝ => (length k)⁻¹ * x)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),vertical_norm_sq flat rev,
    vertical_norm_sq flat gap,h,norm_neg]

/-- Reflection on a common horizontal coast at any attained clock. The
two action factors in the restart law cancel, even for zero readings. -/
theorem mirror_coast {a a' : State} (w : ℝ → State)
    (coasting : ∀ t, 0 ≤ t → Arc w (fun _ => 0) 0 t)
    (plane : ∀ t, 0 ≤ t → ∀ k : Lattice, k.2.2 ≠ 0 → (w t).val k = 0)
    (flat : ∀ t, 0 ≤ t → ∀ k, (w t).val k 2 = 0)
    (gap : Vertical (a.val - (w 0).val)) (reflect : a' = mirror a (w 0))
    {t : ℝ} (ta : t ∈ (flowPrefix a).attained) (ta' : t ∈ (flowPrefix a').attained) :
    flowAction a t = flowAction a' t ∧
    observable (PeriodicIVP.flow.value a t) = observable (PeriodicIVP.flow.value a' t) ∧
    ∀ k, (PeriodicIVP.flow.value a' t).val k 2 = -(PeriodicIVP.flow.value a t).val k 2 := by
  have hw := coasting t ta.1
  have p (x : ℝ) (hx : x ∈ Icc 0 t) := plane x hx.1
  have v := (Arc.of_coast ta).vertical_difference hw p (fun _ _ => Vertical.zero.sub Vertical.zero)
    (by simpa only [PeriodicIVP.flow.initial] using gap)
  have arc := (Arc.of_coast ta).mirror_vertical hw p v
  simp only [neg_zero] at arc
  have eq := Arc.unique (Arc.of_coast ta') arc (by simp [PeriodicIVP.flow.initial,reflect])
  have act : flowAction a t = flowAction a' t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ta.1]
    intro x hx
    rw [flowDensity,flowDensity,eq hx,mirror_mass (v x hx) (flat x hx.1)]
  refine ⟨act,?_,fun k => ?_⟩
  · have same : observable a = observable a' := by
      rw [reflect, mirror_observable w coasting plane flat gap]
    rw [observable_restart a ta, observable_restart a' ta',act] at same
    exact mul_left_cancel₀ (Real.exp_pos _).ne' same
  · rw [eq (right_mem_Icc.mpr ta.1)]
    simp [Vertical.mirror,stateDifference,flat t ta.1]

variable {K N : ℕ}

theorem start_mirror (hk : 0 < K) (hn : 0 < N) (m : ℕ) (b c : ℝ) :
    start hk hn m b (-c) = mirror (start hk hn m b c) (wind hn b) := by
  apply Subtype.ext
  simp only [start,addKick,Vertical.mirror,stateDifference,add_sub_cancel_left,neg_div]
  rw [Wave.cosine_scaled _ (-(c/2)),Wave.cosine_scaled _ (-(c/2)),neg_smul,neg_smul,
    Wave.cosine_scaled _ (c/2),Wave.cosine_scaled _ (c/2)]
  abel

theorem start_size_eq (hk : 0 < K) (hn : 0 < N) (m : ℕ) (b c : ℝ) :
    minusOne (start hk hn m b c).val = minusOne (start hk hn m b (-c)).val := by
  rw [start_mirror,mirror_size (start_gap hk hn m b c) (wind_flat hn b)]

theorem start_observable (hk : 0 < K) (hn : 0 < N) (m : ℕ) (b c : ℝ) :
    observable (start hk hn m b c) = observable (start hk hn m b (-c)) := by
  rw [start_mirror,← breeze_zero hn b]
  exact (mirror_observable (breeze hn b) (fun _ _ => coast _ _ _)
    (fun _ _ => wind_plane _ _) (fun _ _ => wind_flat _ _)
    (by rw [breeze_zero]; exact start_gap hk hn m b c)).symm

theorem start_reflect (hk : 0 < K) (hn : 0 < N) (m : ℕ) (b c : ℝ)
    {t : ℝ} (ta : t ∈ (flowPrefix (start hk hn m b c)).attained)
    (ta' : t ∈ (flowPrefix (start hk hn m b (-c))).attained) :
    flowAction (start hk hn m b c) t = flowAction (start hk hn m b (-c)) t ∧
    observable (PeriodicIVP.flow.value (start hk hn m b c) t) =
      observable (PeriodicIVP.flow.value (start hk hn m b (-c)) t) ∧
    ∀ k, (PeriodicIVP.flow.value (start hk hn m b (-c)) t).val k 2 =
      -(PeriodicIVP.flow.value (start hk hn m b c) t).val k 2 :=
  mirror_coast (breeze hn b) (fun _ _ => coast _ _ _) (fun _ _ => wind_plane _ _)
    (fun _ _ => wind_flat _ _) (by rw [breeze_zero]; exact start_gap hk hn m b c)
    (by rw [breeze_zero]; exact start_mirror hk hn m b c) ta ta'

end
end APulso.Slice
