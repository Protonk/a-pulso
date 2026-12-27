import APulso.TripData
import APulso.PlanarReading
import Toromi.HalfPeriod

/-! Symmetry and planarity of the two-wave initial data, and persistence
of its half-period symmetry along the unforced flow. -/

namespace APulso.Trip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.StrongRestart Toromi.MaximalFourier
noncomputable section

/-- Fourier support on even vertical frequencies. -/
def EvenY (v : Coeffs) : Prop :=
  ∀ k : Lattice, k.2.1 % 2 ≠ 0 → v k = 0

private def ySign (k : Lattice) : ℝ := if k.2.1 % 2 = 0 then 1 else -1

private theorem ySign_neg (k : Lattice) : ySign (-k) = ySign k := by
  change (if -k.2.1 % 2 = 0 then (1:ℝ) else -1) = _
  by_cases h : k.2.1 % 2 = 0
  · simp [ySign, h, show -k.2.1 % 2 = 0 by omega]
  · simp [ySign, h]

private theorem ySign_mul (k p : Lattice) : ySign p * ySign (k-p) = ySign k := by
  change (if p.2.1 % 2 = 0 then (1:ℝ) else -1) *
    (if (k.2.1-p.2.1) % 2=0 then 1 else -1) =
      if k.2.1 % 2=0 then 1 else -1
  split_ifs <;> norm_num <;> omega

private theorem ySign_norm (k : Lattice) : ‖ySign k‖ = 1 := by
  unfold ySign
  split <;> simp

private def yTranslate (a : Coeffs) (k : Lattice) : CVec := ySign k • a k

private theorem yProfile (a : Coeffs) (j : ℕ) :
    profile j (yTranslate a) = profile j a := by
  funext k
  simp only [profile, yTranslate, norm_smul, ySign_norm, one_mul]

private theorem yNonlinear (a b : Coeffs) (k : Lattice) :
    bilinear (yTranslate a) (yTranslate b) k = ySign k • bilinear a b k := by
  have term (p : Lattice) :
      advectTerm (yTranslate a) (yTranslate b) k p =
        ySign k • advectTerm a b k p := by
    rw [← ySign_mul k p]
    unfold advectTerm yTranslate
    have vals (q : Lattice) : ySign q = 1 ∨ ySign q = -1 := by
      unfold ySign
      split <;> simp
    rcases vals p with hp | hp <;> rcases vals (k-p) with hq | hq
      <;> rw [hp, hq] <;> simp
  simp_rw [bilinear, term, tsum_const_smul'']
  unfold ySign
  split <;> simp [projection, neg_div, sub_eq_add_neg, add_comm]

private theorem yRhs (a : Coeffs) (k : Lattice) :
    vectorField 1 (yTranslate a) k = ySign k • vectorField 1 a k := by
  simp only [vectorField, one_smul, yNonlinear, smul_add,
    PeriodicStability.laplacian, yTranslate]
  rw [smul_comm (-(length k ^ 2))]

private def yOperator : Hilbert →L[ℝ] Hilbert :=
  lp.mapCLM 2 (fun k => ySign k • ContinuousLinearMap.id ℝ CVec) zero_le_one
    (fun k => (norm_smul_le ..).trans (by simpa only [ySign_norm, one_mul] using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := CVec))))

private theorem yOperator_apply (x : Hilbert) (k : Lattice) :
    yOperator x k = ySign k • x k := rfl

private theorem yFieldOperator (x : Hilbert) :
    field (yOperator x) = yTranslate (field x) := by
  funext k
  simp only [field, PeriodicL2.unweight_apply, yOperator_apply, yTranslate,
    smul_comm (ySign k)]

private theorem yPreserves (U : ℝ → Hilbert) (t : ℝ) (h : law U t) :
    law (fun r => yOperator (U r)) t := by
  obtain ⟨c,c4,⟨sol⟩⟩ := h
  refine ⟨yOperator.continuous.continuousAt.comp c, ?_, ⟨?_⟩⟩
  · simpa only [yFieldOperator, sizeAt, yProfile] using c4
  refine {
    legal := by rw [yFieldOperator]; exact MildState.even_weight ySign ySign_neg sol.legal
    spatial := by simpa only [yFieldOperator, regular, yProfile] using sol.spatial
    du := yOperator sol.du
    right := yOperator.hasFDerivAt.comp_hasDerivWithinAt t sol.right
    mode := fun k => ?_
    equation := fun k => ?_ }
  · simp only [yOperator_apply, sol.mode, yFieldOperator, PeriodicStability.weighted,
      yTranslate, smul_comm (ySign k)]
  · simp only [yOperator_apply, sol.equation, yFieldOperator, yRhs,
      PeriodicStability.weighted, smul_comm (ySign k)]

/-- The y half-period symmetry persists along the unforced flow. -/
theorem EvenY.propagates (v : State) (init : EvenY v.val) {t : ℝ}
    (ht : 0 ≤ t) (live : before (PeriodicIVP.flow.limit v) t) :
    EvenY (PeriodicIVP.flow.value v t).val := by
  have fixed : yOperator (hilbert3 v) = hilbert3 v := by
    apply Subtype.ext
    funext k
    change ySign k • (length k ^ 3 • v.val k) = length k ^ 3 • v.val k
    by_cases hp : k.2.1 % 2 = 0
    · simp [ySign, hp]
    · simp [ySign, hp, init k hp]
  have eq := MaximalFourier.invariant MildStrongTime.uniform_local v yOperator
    yPreserves fixed ht live
  let out := PeriodicIVP.flow.value v t
  change yOperator (hilbert3 out) = hilbert3 out at eq
  have un (u : State) : field (hilbert3 u) = u.val :=
    funext (PeriodicL2.unweight_modes u.property.1.1 (fun _ => rfl))
  have f := congrArg field eq
  rw [yFieldOperator, un] at f
  intro k hk
  have signEq := congrFun f k
  rw [yTranslate, ySign, if_neg hk, neg_one_smul] at signEq
  have two : (2:ℝ) • out.val k = 0 := by
    rw [two_smul]
    exact (congrArg (fun z => z + out.val k) signEq.symm).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp two).resolve_left (by norm_num)

theorem initial_even (A ε : ℝ) : EvenY (initial A ε).val := by
  intro k hk
  unfold initial addKick
  change Wave.rows shear ((A:ℂ)/2) k + Wave.rows kick ((ε:ℂ)/2) k = 0
  have hs : k ≠ shear.k ∧ k ≠ -shear.k := by
    constructor <;> intro heq <;> simp [shear, heq] at hk
  have hy : k ≠ kick.k ∧ k ≠ -kick.k := by
    constructor <;> intro heq <;> simp [kick, heq] at hk
  rw [Wave.rows_off shear _ (by simpa [Finset.mem_insert, Finset.mem_singleton] using hs),
    Wave.rows_off kick _ (by simpa [Finset.mem_insert, Finset.mem_singleton] using hy)]
  simp

theorem initial_planar (A ε : ℝ) : Planar (initial A ε).val := by
  constructor
  · intro k hk
    unfold initial addKick
    change Wave.rows shear ((A:ℂ)/2) k + Wave.rows kick ((ε:ℂ)/2) k = 0
    have hs : k ≠ shear.k ∧ k ≠ -shear.k := by
      constructor <;> intro heq <;> simp [shear, heq] at hk
    have hy : k ≠ kick.k ∧ k ≠ -kick.k := by
      constructor <;> intro heq <;> simp [kick, heq] at hk
    rw [Wave.rows_off shear _ (by simpa [Finset.mem_insert, Finset.mem_singleton] using hs),
      Wave.rows_off kick _ (by simpa [Finset.mem_insert, Finset.mem_singleton] using hy)]
    simp
  · intro k
    have hs : ((Wave.cosine shear A).val k) 2 = 0 := by
      change (Wave.rows shear ((A:ℂ)/2) k).ofLp 2 = 0
      unfold Wave.rows
      split_ifs <;> simp [shear]
    have hk : ((Wave.cosine kick ε).val k) 2 = 0 := by
      change (Wave.rows kick ((ε:ℂ)/2) k).ofLp 2 = 0
      unfold Wave.rows
      split_ifs <;> simp [kick]
    change ((Wave.cosine shear A).val k) 2 + ((Wave.cosine kick ε).val k) 2 = 0
    rw [hs, hk, add_zero]

end
end APulso.Trip
