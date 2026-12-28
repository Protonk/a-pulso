import APulso.PresenceSum

/-! Test a whole class of pairs at once, using the ordered terms already
in the equation. A mixed input has exactly one marked participant. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Toromi.GlobalControl
open scoped InnerProductSpace
noncomputable section

/-- Work received by q from p under transport by q-p. -/
def orderedWork (u : State) (q p : Lattice) : ℝ :=
  (inner ℂ (u.val q) (incoming u q p)).re

theorem orderedWork_sum (u : State) (q : Lattice) :
    HasSum (orderedWork u q) (rowWork u q) :=
  Complex.hasSum_re ((innerSL ℂ (u.val q)).hasSum (incoming_sum u q))

theorem orderedWork_eq (u : State) (q p : Lattice) :
    orderedWork u q p = Sobolev.work p (u.val (q-p)) (u.val p) (u.val q) := by
  have tr : inner ℂ (u.val q) (freq q) = 0 := by
    rw [← inner_conj_symm, u.property.1.2.2]; simp
  rw [orderedWork, incoming, pressure_pair _ _ _ tr, advectTerm, sub_sub_cancel,
    inner_smul_right, Sobolev.work]

theorem orderedWork_swap (u : State) (q p : Lattice) :
    orderedWork u p q = -orderedWork u q p := by
  rw [orderedWork_eq, orderedWork_eq]
  simpa only [sub_add_cancel, neg_sub] using work_swap u.val u.val u.property.1 (q-p) p

/-- Absolute convergence even when both the source and the observer vary. -/
theorem orderedWork_summable (u : State) :
    Summable (Function.uncurry (orderedWork u)) := by
  obtain ⟨_,sx,sy⟩ := summable_masses u.property.1.1
    (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)
  let f (z : Lattice × Lattice) := profile 1 u.val z.1 * ‖u.val z.2‖
  have sf : Summable f := summable_mul_of_summable_norm
    (f := profile 1 u.val) (g := fun k => ‖u.val k‖) sy.norm sx.norm
  have h : Summable (fun z : Lattice × Lattice => profile 1 u.val z.2 * ‖u.val (z.1-z.2)‖) :=
    TorusSeries.routes.summable_iff.mpr sf
  refine Summable.of_norm_bounded (h.mul_right (wiener u.val)) ?_
  rintro ⟨q,p⟩
  change ‖orderedWork u q p‖ ≤ profile 1 u.val p * ‖u.val (q-p)‖ * wiener u.val
  rw [Real.norm_eq_abs, orderedWork_eq, profile, pow_one, mul_right_comm (length p)]
  exact (Sobolev.work_bound ..).trans (mul_le_mul_of_nonneg_left
    (sx.le_tsum q fun _ _ => norm_nonneg _) (by unfold length; positivity))

/-- Count losses as donations only when the total work is strictly negative. -/
def donorPart (u : State) (k : Lattice) (x : ℝ) := if rowWork u k < 0 then x else 0

/-- The net work from two non-donors less that from two donors. -/
def sameSide (u : State) (q : Lattice) : ℝ :=
  ∑' p, (orderedWork u q p - (donorPart u p (orderedWork u q p) +
    donorPart u (q-p) (orderedWork u q p)))

theorem sameSide_sum (u : State) (q : Lattice) :
    HasSum (fun p => orderedWork u q p - (donorPart u p (orderedWork u q p) +
      donorPart u (q-p) (orderedWork u q p))) (sameSide u q) := by
  unfold sameSide
  apply Summable.hasSum
  refine Summable.of_norm_bounded (orderedWork_sum u q).summable.abs ?_
  intro p
  rw [Real.norm_eq_abs]
  unfold donorPart
  split_ifs <;> simp

/-- Each signed donor indexes its whole conjugate pair. -/
theorem donor_test (u : State) (q : Lattice) :
    HasSum (fun k => donorPart u k (effect u k u.val q))
      (2 * (rowWork u q - sameSide u q)) := by
  let a (p : Lattice) := donorPart u p (orderedWork u q p)
  let b (p : Lattice) := donorPart u (q-p) (orderedWork u q p)
  have sa : Summable a := by
    refine Summable.of_norm_bounded (orderedWork_sum u q).summable.abs ?_
    intro p
    simp only [a,donorPart,Real.norm_eq_abs]
    split <;> simp
  have sb : Summable b := by
    refine Summable.of_norm_bounded (orderedWork_sum u q).summable.abs ?_
    intro p
    simp only [b,donorPart,Real.norm_eq_abs]
    split <;> simp
  have total : HasSum (fun p => a p + b p) (rowWork u q - sameSide u q) :=
    ((orderedWork_sum u q).sub (sameSide_sum u q)).congr_fun (fun p => (sub_sub_cancel ..).symm)
  rw [two_mul, ← total.tsum_eq, sa.tsum_add sb]
  have h := (sa.hasSum.add ((Equiv.subLeft q).hasSum_iff.mpr sb.hasSum)).add
    (((Equiv.neg Lattice).hasSum_iff.mpr sa.hasSum).add ((Equiv.addLeft q).hasSum_iff.mpr sb.hasSum))
  refine h.congr_fun ?_
  intro k
  simp only [a,b,Function.comp_apply,Equiv.subLeft_apply,show Equiv.addLeft q k = q+k from rfl,Equiv.neg_apply,sub_sub_cancel,
    show q-(q+k) = -k by abel,donorPart,rowWork_neg,← presence_terms,orderedWork]
  split <;> ring

theorem donor_of_sameSide_lt {u : State} {q : Lattice} (h : sameSide u q < rowWork u q) :
    ∃ k, rowWork u k < 0 ∧ 0 < effect u k u.val q := by
  by_contra! none
  have le : (∑' k, donorPart u k (effect u k u.val q)) ≤ 0 := tsum_nonpos (by
    intro k
    unfold donorPart
    split
    · exact none k ‹_›
    · exact le_rfl)
  rw [(donor_test u q).tsum_eq] at le
  linarith

end
end APulso.Brocot
