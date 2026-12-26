import APulso.SineRows

/-! Auxiliary columns for the half-line equation. Each column comes
from a small vertical perturbation of the same shear. Only the rows
of the current are normalized after solving the physical problem. -/

namespace APulso.Slice.Exact
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Filter Current
open scoped Topology
noncomputable section

private theorem vertical_rows {r : ℝ} (small : 3 * minusOne (Late.wind r).shear.val < 1)
    (v : State) (hv : Vertical v.val) :
    ∃ z : Field, Current z (sineWind r) 1 ∧ ∀ j, z j 0 = v.val (key 1 1 j) 2 := by
  let w := (Late.wind r).shear
  have lim : ∀ᶠ a : ℝ in 𝓝 0, 3 * (minusOne w.val + |a| * minusOne v.val) < 1 :=
    (show Continuous (fun a => 3 * (minusOne w.val + |a| * minusOne v.val))
      by fun_prop).continuousAt.eventually (gt_mem_nhds (by simpa [w] using small))
  have pos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,le⟩ := (pos.and (mem_nhdsWithin_of_mem_nhds lim)).exists
  let x := addKick w (rescale v a)
  have live : 0 < observable x := by
    apply lt_of_lt_of_le _ (terminal_floor x)
    apply sub_pos.mpr
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((NegativeBound.state w).add ((NegativeBound.state v).smul a)).total
      (by norm_num : (0:ℝ) ≤ 3)) le
  have gap : Vertical (x.val - ((Late.wind r).drift 0).val) := by
    rw [Band.drift_zero]
    simp only [x,w,addKick,add_sub_cancel_left]
    exact hv.smul a
  let u := rows 1 1 (PeriodicIVP.flow.value x)
  have law : Current u (sineWind r) 1 := by
    rw [← Late.multiplier]
    simpa only [Nat.cast_one,one_pow] using! Band.current_of_vertical (Late.wind r) live gap 1
  refine ⟨fun j t => (a:ℂ)⁻¹ * u j t,?_,fun j => ?_⟩
  · simpa only [Fin.sum_univ_one] using
      Current.combine law.rapid (fun _ : Fin 1 => law) (fun _ => (a:ℂ)⁻¹)
  simp only [u,rows,PeriodicIVP.flow.initial,x,w,addKick,rescale,Pi.add_apply,PiLp.add_apply,
    Band.flat,zero_add,Pi.smul_apply,PiLp.smul_apply,Complex.real_smul]
  exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ha.ne') _

/-- The half-line basis vector at k has a reflected partner at −k.
At zero there is only one harmonic. These columns are used to analyze
the linear equation even when the experiment admits only odd sines. -/
theorem auxiliary {r : ℝ} (small : 3 * minusOne (Late.wind r).shear.val < 1) (k : ℕ) :
    ∃ z : Field, Column r k z := by
  let a : ℂ := if k = 0 then 0 else if Even (k:ℤ) then Complex.I else -Complex.I
  let v := addKick (Wave.harmonic (oblique one_pos 1 k) Complex.I)
    (Wave.harmonic (oblique one_pos 1 (-k)) a)
  have hv : Vertical v.val := (oblique_vertical _ _ _ _).add (oblique_vertical _ _ _ _)
  obtain ⟨z,law,init⟩ := vertical_rows small v hv
  have read (j : ℤ) : z j 0 = if j = k then Complex.I else
      if j = -(k:ℤ) then (if Even j then Complex.I else -Complex.I) else 0 := by
    simp only [init,v,addKick,Pi.add_apply,PiLp.add_apply,oblique_row one_pos one_pos]
    by_cases h : j = -(k:ℤ)
    · subst j
      by_cases hk : k = 0
      · simp [a,hk]
      simp [a,hk,show -(k:ℤ) ≠ k by omega]
    simp [h]
  refine ⟨z,law,⟨fun j => ?_,fun j => ?_⟩,fun i => ?_⟩
  · rw [read]
    split_ifs <;> simp
  · by_cases h : j = 0
    · subst j
      simp
    simp only [read,even_neg,neg_eq_iff_eq_neg,neg_neg]
    split_ifs <;> first | omega | simp
  rw [read]
  split_ifs <;> first | omega | rfl

end
end APulso.Slice.Exact
