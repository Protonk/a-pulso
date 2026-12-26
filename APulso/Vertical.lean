import APulso.VerticalProjection
import APulso.ZeroError

/-! If the reference is supported on the horizontal frequency plane,
a vertical change of input and initial data keeps the entire difference
vertical. The perturbed path has no assumed support or smallness. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.Lifetime Set
noncomputable section

namespace Vertical

/-- The nonlinear source of the complementary component. Compare u
with the field obtained by deleting that component from u. -/
private def source (u h : State) (k : Lattice) : CVec :=
  let q := adjust u h
  remainder k (bilinear u.val u.val k - bilinear q.val q.val k)

private theorem source_bound (u h : State) :
    let e := residual (stateDifference u h)
    NegativeBound (source u h) ((wiener (adjust u h).val + wiener e.val / 2) * wiener e.val) := by
  intro e S
  have price := wiener_difference u (adjust u h)
  dsimp only at price
  rw [adjust_diff] at price
  refine le_trans ?_ (le_trans (NegativeBound.of_sum price.1 price.2 S) ?_)
  · apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left (remainder_norm k _) (inv_nonneg.mpr (norm_nonneg _))
  · unfold e
    exact le_of_eq (by ring)

private theorem source_eq (u h : State) (f g : Coeffs)
    (plane : ∀ k : Lattice, k.2.2 ≠ 0 → h.val k = 0) (src : Vertical (f-g)) (k : Lattice) :
    remainder k ((vectorField 1 u.val k + f k) - (vectorField 1 h.val k + g k)) =
      (-(length k)^2) • (residual (stateDifference u h)).val k + source u h k := by
  have cancel := src.remainder_zero k
  have close := ((adjusted u h).nonlinear plane).remainder_zero k
  rw [Pi.sub_apply, map_sub, sub_eq_zero] at cancel close
  change _ = (-(length k)^2) • remainder k (u.val k - h.val k) + _
  simp only [source, vectorField, PeriodicStability.laplacian, one_smul,
    map_sub, map_add, map_smul, smul_sub, cancel, close]
  abel

end Vertical
open Vertical

/-- On a plane-supported reference arc a vertical perturbation evolves
within the vertical class, even if the force changes by a vertical term. -/
theorem Arc.vertical_difference {u h : ℝ → State} {f g : ℝ → Coeffs} {s t : ℝ}
    (hu : Arc u f s t) (hh : Arc h g s t)
    (plane : ∀ x ∈ Icc s t, ∀ k : Lattice, k.2.2 ≠ 0 → (h x).val k = 0)
    (src : ∀ x ∈ Ico s t, Vertical (f x - g x))
    (init : Vertical ((u s).val - (h s).val)) :
    ∀ x ∈ Icc s t, Vertical ((u x).val - (h x).val) := by
  let e x := residual (stateDifference (u x) (h x))
  let q x := adjust (u x) (h x)
  have ce := residual_cont (difference_cont hu.regular hh.regular)
  have cq : ContinuousOn (fun x => hilbert3 (q x)) (Icc s t) := difference_cont hu.regular ce
  have we := (path_masses ce (fun x _ => (e x).property.1.1) (fun _ _ _ => rfl)).2.1
  have wq := (path_masses cq (fun x _ => (q x).property.1.1) (fun _ _ _ => rfl)).2.1
  obtain ⟨K, upper⟩ := isCompact_Icc.bddAbove_image (wq.add (we.div_const 2))
  have zero : ∀ x ∈ Icc s t, minusOne (e x).val = 0 := by
    apply heat_error_zero (n := fun y => source (u y) (h y)) (K := K) ce
    · intro x hx k
      have d := (remainder k).hasFDerivAt.comp_hasDerivWithinAt x
        ((hu.equation x hx k).sub (hh.equation x hx k))
      rw [source_eq _ _ _ _ (plane x ⟨hx.1, hx.2.le⟩) (src x hx)] at d
      exact d
    · intro x hx
      apply (source_bound (u x) (h x)).mono
      exact mul_le_mul_of_nonneg_right (upper (mem_image_of_mem _ ⟨hx.1, hx.2.le⟩))
        (tsum_nonneg (fun _ => norm_nonneg _))
    · exact funext init.remainder_zero
  intro x hx
  have eq : u x = q x := (minusOne_sub_eq_zero_iff _ _).mp (by
    unfold q
    rw [adjust_diff]
    exact zero x hx)
  rw [eq]
  exact adjusted _ _

end
end APulso
