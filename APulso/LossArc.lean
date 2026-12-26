import APulso.Disturbance
import APulso.ForcedLinear
import APulso.LossBarrier

/-! Backward uniqueness for regular arcs with a controlled force difference.
The H² Fourier rows of the difference satisfy the backward test.
Their dissipation is the full H³ distance squared. -/

namespace APulso.Arc
open Toromi Toromi.Lifetime Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Set
noncomputable section

/-- The difference of two weighted H³ fields dissipates the H² difference. -/
theorem dissipation (v u : State) :
    HasSum (fun k => length k ^ 2 * ‖weighted 2 (v.val - u.val) k‖ ^ 2)
      (‖hilbert3 v - hilbert3 u‖ ^ 2) := by
  have h : HasSum (fun k => ‖(hilbert3 v - hilbert3 u) k‖ ^ 2)
      (‖hilbert3 v - hilbert3 u‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) (hilbert3 v - hilbert3 u)
  apply h.congr_fun
  intro k
  change _ = ‖length k ^ 3 • v.val k - length k ^ 3 • u.val k‖ ^ 2
  rw [← smul_sub, weighted, Pi.sub_apply, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

open MildState in
private theorem product_diff (x y : MildState.State) :
    ‖product x x - product y y‖ ≤ 64 * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  have left : product (x-y) x = product x x - product y x :=
    bounded_product.map_sub_left
  have right : product y (x-y) = product y x - product y y :=
    bounded_product.map_sub_right
  have eq : product x x - product y y = product (x-y) x + product y (x-y) := by
    rw [left,right]
    abel
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add
    (product_bound (x-y) x) (product_bound y (x-y))).trans_eq (by ring))

/-- H² cost of the nonlinear difference on any finite set of rows. -/
theorem difference_cost (v u : State) (S : Finset Lattice) :
    (∑ k ∈ S, ‖weighted 2 (bilinear v.val v.val - bilinear u.val u.val) k‖ ^ 2) ≤
      (64 * (‖hilbert3 v‖ + ‖hilbert3 u‖)) ^ 2 * ‖hilbert3 v - hilbert3 u‖ ^ 2 := by
  let x := Forced.lower (Primitive.encode v)
  let y := Forced.lower (Primitive.encode u)
  let z := MildState.product x x - MildState.product y y
  have h : HasSum (fun k => ‖z.val k‖ ^ 2) (‖z.val‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) z.val
  have eq (k : Lattice) :
      z.val k = weighted 2 (bilinear v.val v.val - bilinear u.val u.val) k := by
    change (MildState.product x x).val k - (MildState.product y y).val k = _
    rw [MildState.product_modes, MildState.product_modes]
    simp only [x,y,Forced.raw_lower_encode,weighted,Pi.sub_apply,smul_sub]
  simp only [← eq]
  apply (h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans
  rw [h.tsum_eq, ← mul_pow, ← Forced.lower_encode, ← Forced.lower_encode u]
  exact pow_le_pow_left₀ (norm_nonneg _) (product_diff x y) 2

variable {u v : ℝ → State} {f g : ℝ → Coeffs} {s t C : ℝ}

/-- A bound along a pair of trajectories. It follows for instance from
Lipschitz control of a common force law from H³ to H² on their range. -/
def ForceControl (u v : ℝ → State) (f g : ℝ → Coeffs) (s t C : ℝ) : Prop :=
  ∀ x ∈ Ico s t, ∀ S : Finset Lattice,
    (∑ k ∈ S, ‖weighted 2 (g x - f x) k‖ ^ 2) ≤ C * ‖hilbert3 (v x) - hilbert3 (u x)‖ ^ 2

private theorem add_cost (a b : Lattice → CVec) (S : Finset Lattice) :
    (∑ k ∈ S, ‖a k + b k‖ ^ 2) ≤ 2 * (∑ k ∈ S, ‖a k‖ ^ 2) + 2 * (∑ k ∈ S, ‖b k‖ ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith only [sq_nonneg (‖a k‖ - ‖b k‖)]

/-- Row equation for the H² difference with arbitrary applied forces. -/
theorem difference_law (hu : Arc u f s t) (hv : Arc v g s t)
    {x : ℝ} (hx : x ∈ Ico s t) (k : Lattice) :
    HasDerivWithinAt (fun y => weighted 2 ((v y).val - (u y).val) k)
      ((-(length k ^ 2)) • weighted 2 ((v x).val - (u x).val) k +
        (weighted 2 (bilinear (v x).val (v x).val - bilinear (u x).val (u x).val) k +
          weighted 2 (g x - f x) k)) (Ici x) x := by
  apply (((hv.equation x hx k).sub (hu.equation x hx k)).const_smul (length k ^ 2)).congr_deriv
  simp only [weighted,Pi.sub_apply,vectorField,PeriodicStability.laplacian,
    one_mul,smul_add,smul_sub,smul_smul]
  rw [mul_comm (length k ^ 2)]
  abel

private theorem initial_eq (hu : Arc u f s t) (hv : Arc v g s t)
    (control : ForceControl u v f g s t C) (st : s ≤ t) (terminal : u t = v t) : u s = v s := by
  let z (k : Lattice) (x : ℝ) := weighted 2 ((v x).val - (u x).val) k
  let b (k : Lattice) (x : ℝ) := weighted 2
    (bilinear (v x).val (v x).val - bilinear (u x).val (u x).val) k + weighted 2 (g x - f x) k
  let D (x : ℝ) := ‖hilbert3 (v x) - hilbert3 (u x)‖ ^ 2
  have cd : ContinuousOn D (Icc s t) := (hv.regular.sub hu.regular).norm.pow 2
  have cz (k : Lattice) : ContinuousOn (z k) (Icc s t) := by
    let read := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp PeriodicL2.unweight
    have c := read.continuous.comp_continuousOn (difference_cont hv.regular hu.regular)
    apply (c.const_smul (length k ^ 2)).congr
    intro x _
    exact congrArg ((length k ^ 2) • ·)
      (PeriodicL2.unweight_modes (stateDifference (v x) (u x)).property.1.1
        (fun _ => rfl) k).symm
  have cm : ContinuousOn
      (fun x => (64 * (‖hilbert3 (v x)‖ + ‖hilbert3 (u x)‖)) ^ 2) (Icc s t) :=
    ((hv.regular.norm.add hu.regular.norm).const_mul _).pow _
  obtain ⟨M,hm⟩ := isCompact_Icc.bddAbove_image cm
  let K := max 1 (2*M+2*C)
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have cost (x) (hx : x ∈ Ico s t) (S : Finset Lattice) :
      (∑ k ∈ S, ‖b k x‖ ^ 2) ≤ K * D x := by
    have gap : 0 ≤ D x := sq_nonneg _
    have nonlinear := (difference_cost (v x) (u x) S).trans (mul_le_mul_of_nonneg_right
      (hm (mem_image_of_mem _ ⟨hx.1,hx.2.le⟩)) gap)
    apply (add_cost (weighted 2
      (bilinear (v x).val (v x).val - bilinear (u x).val (u x).val)) (weighted 2 (g x - f x)) S).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 (2*M+2*C)) gap)
    unfold D at *
    linarith only [nonlinear,control x hx S]
  have zero (k : Lattice) : z k t = 0 := by simp [z,terminal,weighted]
  let : InnerProductSpace ℝ CVec := InnerProductSpace.rclikeToReal ℂ CVec
  have vanish := Backward.initial_zero (r := fun k => length k ^ 2) st hk (fun _ => sq_nonneg _)
    cz cd (fun x _ => dissipation (v x) (u x)) (fun _ hx => difference_law hu hv hx) cost zero
  apply Subtype.ext
  funext k
  by_cases h : k = 0
  · rw [h, (u s).property.1.1, (v s).property.1.1]
  have pos := zero_lt_one.trans_le (frequency_gap h)
  have eq := (smul_eq_zero.mp (vanish k)).resolve_left (pow_ne_zero 2 pos.ne')
  exact (sub_eq_zero.mp eq).symm

/-- The criterion concerns the actual difference of applied forces, so it
also applies to feedback laws that respect this bound along the arcs. -/
theorem backward_of_cost (hu : Arc u f s t) (hv : Arc v g s t)
    (control : ForceControl u v f g s t C) (terminal : u t = v t) : EqOn u v (Icc s t) := by
  intro x hx
  exact initial_eq (hu.restrict hx.1 le_rfl) (hv.restrict hx.1 le_rfl)
    (C := C) (fun y hy => control y ⟨hx.1.trans hy.1,hy.2⟩) hx.2 terminal

/-- An actual merger of two distinct initial states must violate every
finite control constant, as witnessed on some finite set of rows. -/
theorem collision_cost (hu : Arc u f s t) (hv : Arc v g s t) (st : s ≤ t)
    (distinct : u s ≠ v s) (terminal : u t = v t) (C : ℝ) :
    ∃ x ∈ Ico s t, ∃ S : Finset Lattice,
      C * ‖hilbert3 (v x) - hilbert3 (u x)‖ ^ 2 < ∑ k ∈ S, ‖weighted 2 (g x - f x) k‖ ^ 2 := by
  by_contra! control
  exact distinct (initial_eq hu hv (C := C) control st terminal)

/-- On attained regular arcs, the same applied force and the same final
velocity imply agreement on the whole interval. -/
theorem backward_unique (hu : Arc u f s t) (hv : Arc v f s t)
    (st : s ≤ t) (terminal : u t = v t) : EqOn u v (Icc s t) := by
  have control : ForceControl u v f f s t 0 := by
    intro x _ S
    simp [weighted]
  exact hu.unique hv (initial_eq hu hv control st terminal)

end
end APulso.Arc
