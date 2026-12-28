import APulso.HelpCost

/-! Dependence on just one edit throughout a coast. The velocity is
affine in the complex change, since the shear is kept fixed. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Lifetime Toromi.PeriodicStability APulso.Slice APulso.Brocot Set Filter Topology
noncomputable section

variable (p : Profile) (r : ℕ)

def unitEdit : Profile := (core 0).edit r 1

theorem edit_path (w : ℂ) (j : ℤ) (T : ℝ) (ht : 0 ≤ T) :
    (p.edit r w).z j T = p.z j T + w * (unitEdit r).z j T := by
  let b := p.edit r w
  let e := unitEdit r
  let y := fun i t => b.z i t - (p.z i t + w * e.z i t)
  have law (u : Profile) : Chain u.z 1 1 2 T := u.gap.law (u.live ht)
  have c : Chain y 1 1 2 T := by
    refine ⟨fun i => ((law b).cont i).sub (((law p).cont i).add
      (((law e).cont i).const_mul w)),?_⟩
    intro i t hx
    apply (((law b).law i t hx).sub (((law p).law i t hx).add
      (((law e).law i t hx).const_mul w))).congr_deriv
    simp only [y,Complex.real_smul]
    ring
  let W := fun (u : Profile) t => wiener (u.coast t).val
  have wc (u : Profile) : ContinuousOn (W u) (Icc 0 T) :=
    (path_masses (Arc.of_coast (u.live ht)).regular
      (fun t _ => (u.coast t).property.1.1) (fun _ _ _ => rfl)).2.1
  let M := fun t => 2 + (W b t + (W p t + ‖w‖ * W e t))
  have cm : ContinuousOn M (Icc 0 T) :=
    continuousOn_const.add ((wc b).add ((wc p).add ((wc e).const_mul _)))
  have bound (u : Profile) (i : ℤ) (t : ℝ) : ‖u.z i t‖ ≤ W u t := trace_bound u.state i t
  have nn (u : Profile) (t : ℝ) : 0 ≤ W u t := (norm_nonneg _).trans (bound u 0 t)
  apply sub_eq_zero.mp
  apply c.zero_rows ht cm _ _ _ j
  · intro t h
    have x := Real.exp_le_one_iff.mpr (show -((1:ℝ)^2*t) ≤ 0 by linarith [h.1])
    rw [abs_of_nonneg (by positivity)]
    unfold M
    linarith only [x,nn p t,nn b t,mul_nonneg (norm_nonneg w) (nn e t)]
  · intro i t _
    have z : ‖w * e.z i t‖ ≤ ‖w‖ * W e t := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bound _ _ _) (norm_nonneg _)
    apply (norm_sub_le ..).trans
    apply (add_le_add (bound b i t) ((norm_add_le ..).trans (add_le_add (bound p i t) z))).trans
    unfold M
    linarith only [nn p t,nn b t,mul_nonneg (norm_nonneg w) (nn e t)]
  · intro i
    simp only [y,start,b,e,unitEdit,edit,core,Complex.ofReal_zero,zero_mul]
    split_ifs <;> ring

theorem edit_gain (w : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    gain ((p.edit r w).coast t) (V 0) = gain (p.coast t) (V 0) := by
  have d (u : Profile) := gain_rate u.state (V 0) ht (u.live ht).2
  have h := (d p).congr (f₁ := fun s => ‖((p.edit r w).coast s).val (V 0)‖^2)
    (fun s hs => by rw [p.edit_film r w s (ht.trans hs)]) (by rw [p.edit_film _ _ _ ht])
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    (((d (p.edit r w)).derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
      (h.derivWithin (uniqueDiffWithinAt_Ici t)))

end
end APulso.Interference.Cosine.Profile
