import APulso.VerticalReading

/-! Negate the vertical part around a common horizontal velocity.
Transport of this part by the horizontal flow is linear, so the
reflection respects the equation as well as preserving row norms. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.Lifetime Set
noncomputable section

namespace Vertical

/-- Reflect a around b. On a vertical perturbation of a planar
background this changes only the sign of the vertical velocity. -/
def mirror (a b : State) : State := stateDifference b (stateDifference a b)

theorem mirror_gap (a b : State) : (mirror a b).val - b.val = -(a.val - b.val) := by
  change b.val - (a.val - b.val) - b.val = _
  abel

variable {a b : State}

theorem mirror_mass (gap : Vertical (a.val - b.val)) (flat : ∀ k, b.val k 2 = 0) :
    wiener (mirror a b).val = wiener a.val := by
  have rev : Vertical ((mirror a b).val - b.val) := by rw [mirror_gap]; exact gap.neg
  apply tsum_congr
  intro k
  have h := congrFun (mirror_gap a b) k
  rw [Pi.sub_apply,Pi.neg_apply,Pi.sub_apply] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),vertical_norm_sq flat rev,
    vertical_norm_sq flat gap,h,norm_neg]

private theorem neg_right (x y : Coeffs) : bilinear x (-y) = -bilinear x y := by
  funext k
  simp only [bilinear,advectTerm,projection,Pi.neg_apply,smul_neg,tsum_neg,
    inner_neg_right,neg_div,neg_smul]
  abel

private theorem mirror_field (gap : Vertical (a.val - b.val))
    (plane : ∀ k : Lattice, k.2.2 ≠ 0 → b.val k = 0) (k : Lattice) :
    vectorField 1 (mirror a b).val k =
      vectorField 1 b.val k - (vectorField 1 a.val k - vectorField 1 b.val k) := by
  have rev : Vertical ((mirror a b).val - b.val) := by rw [mirror_gap]; exact gap.neg
  have n := rev.nonlinear_eq plane
  rw [mirror_gap,neg_right,← gap.nonlinear_eq plane] at n
  have row := congrFun n k
  rw [Pi.sub_apply,Pi.neg_apply,Pi.sub_apply] at row
  have eq := sub_eq_iff_eq_add.mp row
  rw [vectorField,eq]
  simp only [vectorField,PeriodicStability.laplacian,one_smul]
  change (-(length k)^2) • (b.val k - (a.val k - b.val k)) + _ = _
  rw [smul_sub,smul_sub]
  abel

end Vertical
open Vertical

/-- Reflect a vertical excess around an unforced horizontal background.
The reflected path sees the opposite command. -/
theorem Arc.mirror_vertical {u w : ℝ → State} {f : ℝ → Coeffs} {s H : ℝ}
    (hu : Arc u f s H) (hw : Arc w (fun _ => 0) s H)
    (plane : ∀ t ∈ Icc s H, ∀ k : Lattice, k.2.2 ≠ 0 → (w t).val k = 0)
    (gap : ∀ t ∈ Icc s H, Vertical ((u t).val - (w t).val)) :
    Arc (fun t => mirror (u t) (w t)) (fun t => -f t) s H := by
  refine ⟨difference_cont hw.regular (difference_cont hu.regular hw.regular), ?_⟩
  intro t ht k
  have ht' : t ∈ Icc s H := ⟨ht.1,ht.2.le⟩
  have d := hw.equation t ht k
  apply (d.sub ((hu.equation t ht k).sub d)).congr_deriv
  rw [mirror_field (gap t ht') (plane t ht') k, Pi.neg_apply, Pi.zero_apply]
  abel

private theorem reading_le {a b : State}
    (ordered : ∀ t, t ∈ (flowPrefix a).attained → t ∈ (flowPrefix b).attained →
      wiener (PeriodicIVP.flow.value b t).val ≤ wiener (PeriodicIVP.flow.value a t).val) :
    observable a ≤ observable b := by
  have h := observable_gap_of_wiener ordered (flowPrefix a).zero_mem (flowPrefix b).zero_mem
  simpa only [show flowAction a 0 = 0 from (flowPrefix a).action_zero,
    show flowAction b 0 = 0 from (flowPrefix b).action_zero,sub_self,Real.exp_zero,mul_one] using h

/-- Opposite vertical perturbations of a common planar reference
have equal fresh readings. Agreement of the Wiener mass along common
attained prefixes suffices, even when a reading vanishes. -/
theorem Vertical.mirror_observable {a : State} (w : ℝ → State)
    (coast : ∀ t, 0 ≤ t → Arc w (fun _ => 0) 0 t)
    (plane : ∀ t, 0 ≤ t → ∀ k : Lattice, k.2.2 ≠ 0 → (w t).val k = 0)
    (flat : ∀ t, 0 ≤ t → ∀ k, (w t).val k 2 = 0)
    (init : Vertical (a.val - (w 0).val)) :
    observable (mirror a (w 0)) = observable a := by
  let b := mirror a (w 0)
  have mass (t : ℝ) (ha : t ∈ (flowPrefix a).attained) (hb : t ∈ (flowPrefix b).attained) :
      wiener (PeriodicIVP.flow.value b t).val = wiener (PeriodicIVP.flow.value a t).val := by
    have p (x : ℝ) (hx : x ∈ Icc 0 t) := plane x hx.1
    have hw := coast t ha.1
    have gap := (Arc.of_coast ha).vertical_difference hw p
      (fun _ _ => Vertical.zero.sub Vertical.zero)
      (by simpa only [PeriodicIVP.flow.initial] using init)
    have arc := (Arc.of_coast ha).mirror_vertical hw p gap
    simp only [neg_zero] at arc
    have eq := Arc.unique (Arc.of_coast hb) arc (by simp [PeriodicIVP.flow.initial,b])
    have ht := right_mem_Icc.mpr ha.1
    rw [eq ht]
    exact mirror_mass (gap t ht) (flat t ha.1)
  exact le_antisymm (reading_le fun t hb ha => (mass t ha hb).ge)
    (reading_le fun t ha hb => (mass t ha hb).le)

end
end APulso
