import APulso.CoastH3
import APulso.MeshHistory
import APulso.Primitive

/-! A mesh retains control of the H³ norm whenever its discount stays
positive uniformly. Neither the number of cells nor their positions enter. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set MeasureTheory
noncomputable section
variable {g : ℝ → State} {H K s t h : ℝ} {a b : State}

theorem Primitive.h3_increment (hH : 0 ≤ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (bound : ∀ x ∈ Icc 0 H, ‖hilbert3 (g x)‖ ≤ K)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) :
    ‖hilbert3 (stateDifference (path g hH t) (path g hH s))‖ ≤ K * (t-s) := by
  have sub := Icc_subset_Icc hs ht
  have integ := ((continuous3 cg).mono sub).intervalIntegrable_of_Icc hst (μ := volume)
  have eq : hilbert3 (stateDifference (path g hH t) (path g hH s)) =
      ∫ x in s..t, hilbert3 (g x) := by
    apply lp.ext
    funext k
    let read3 := lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k
    change length k ^ 3 • ((path g hH t).val k - (path g hH s).val k) =
      read3 (∫ x in s..t, hilbert3 (g x))
    rw [increment hH cg hs hst ht, ← read3.intervalIntegral_comp_comm integ,
      ← intervalIntegral.integral_smul]
    rfl
  rw [eq, ← abs_of_nonneg (sub_nonneg.mpr hst)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le hst]
  exact fun x hx => bound _ (sub ⟨hx.1.le,hx.2⟩)

theorem hilbert3_addKick (a d : State) :
    hilbert3 (addKick a d) = hilbert3 a + hilbert3 d := by
  apply lp.ext
  funext k
  exact smul_add (length k ^ 3) (a.val k) (d.val k)

theorem History.h3_step (w : History a b) (live : t ∈ (flowPrefix b).attained) (d : State) :
    ((w.coast t live).kick d).weight ^ 32 * ‖hilbert3 (addKick (PeriodicIVP.flow.value b t) d)‖ ≤
      w.weight ^ 32 * ‖hilbert3 b‖ + ‖hilbert3 d‖ := by
  rw [weight_kick, hilbert3_addKick]
  have p := (w.coast t live).weight_pos.le
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg p 32)).trans
  rw [mul_add]
  apply add_le_add
  · rw [weight_coast, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (coast_h3 b live) (pow_nonneg w.weight_pos.le _)
  · exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ p (w.coast t live).weight_le_one)

theorem Mesh.h3_paid (p : Mesh h t) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (bound : ∀ x ∈ Icc 0 H, ‖hilbert3 (g x)‖ ≤ K) (ht : t ≤ H)
    (w : History a b) (eq : w.events = p.events (Primitive.path g hH)) :
    w.weight ^ 32 * ‖hilbert3 b‖ ≤ ‖hilbert3 a‖ + K*t := by
  let P := Primitive.path g hH
  induction p generalizing b with
  | start =>
    cases w with
    | start => simp [History.weight, History.action]
    | coast | kick => simp [History.events, events] at eq
  | @step s t p le width ih =>
    obtain ⟨x,v,live,pre,_⟩ := p.last_cell le width P w eq
    let d := stateDifference (P t) (P s)
    let r := (v.coast (t-s) live).kick d
    have same : w.events = r.events := by
      simp only [eq, events, r, History.events, pre, List.append_assoc, List.singleton_append]
      rfl
    have agree := w.events_inj r same
    have weight : w.weight = r.weight := by rw [History.weight, History.weight, agree.2]
    rw [weight, agree.1]
    apply (v.h3_step live d).trans
    have inc := Primitive.h3_increment hH cg bound p.nonneg le ht
    have prev := ih (le.trans ht) v pre
    exact (add_le_add prev inc).trans_eq (by ring)

end
end APulso
