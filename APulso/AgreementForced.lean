import APulso.AgreementBasis
import APulso.AgreementSign

/-! Two actual forced arcs differing only in the initial sign of the
central vertical cosine. Their common input has fixed spatial shape.
We identify the entire signed line at longitudinal frequency one. -/

namespace APulso.Agreement
open Toromi Toromi.Sobolev
open Toromi.SuccessorProcedure hiding step
open APulso.Slice Set Complex
open OddPair (step)
noncomputable section

/-- Before scaling, the central coefficient is one and both second
harmonics have coefficient 1/2. The second column undoes i². -/
def sharedForce (t : ℝ) : State :=
  rescale (addKick (column 0 1) (column 2 (-1/2))) (prescription 0 t)

theorem sharedForce_row (j : ℤ) (t : ℝ) :
    (sharedForce t).val (key 1 1 j) 2 = signedRows prescription j t := by
  simp only [sharedForce, rescale, addKick, Pi.smul_apply, Pi.add_apply, PiLp.smul_apply,
    PiLp.add_apply, column_row, Complex.real_smul, signedRows]
  match j.natAbs with
  | 0 | 1 | 2 => norm_num [prescription] <;> ring
  | k+3 =>
    rw [if_neg (by omega : k+3 ≠ 0), if_neg (by omega : k+3 ≠ 2)]
    simp [show prescription (k+3) t = 0 from rfl]

/-- The occupied input coefficients before rotation are F/4 and F/8. -/
theorem sharedForce_coefficients (j : ℤ) (t : ℝ) :
    let F := (1+t) * Real.exp (-3*t) / 4
    (sharedForce t).val (key 1 1 j) 2 =
      if j.natAbs = 0 then (F:ℂ)/4 else if j.natAbs = 2 then (F:ℂ)/8 else 0 := by
  rw [sharedForce_row, signedRows]
  match j.natAbs with
  | 0 | 1 | 2 => norm_num [prescription] <;> ring
  | k+3 =>
    simp [show prescription (k+3) t = 0 from rfl, show k+3 ≠ 2 by omega]

private theorem force_cont : Continuous (fun t => hilbert5 (sharedForce t)) := by
  let v := addKick (column 0 1) (column 2 (-1/2))
  have c : Continuous (prescription 0) := by simp only [prescription]; fun_prop
  apply (c.smul (continuous_const (y := hilbert5 v))).congr
  intro t
  apply lp.ext
  funext k
  exact smul_comm (prescription 0 t) (length k ^ 5) (v.val k)

theorem force_vertical (t : ℝ) : Vertical (sharedForce t).val :=
  ((column_vertical 0 1).add (column_vertical 2 (-1/2))).smul (prescription 0 t)

/-- The only changing coefficient is the one at level zero. -/
def signedStart (m : ℝ) : State :=
  polynomialStart (1/4) 1 (fun j => if j = 0 then m/2 else finiteRows j 0)

theorem signedStart_row (m : ℝ) (j : ℤ) :
    (signedStart m).val (key 1 1 j) 2 =
      if j.natAbs = 0 then (m:ℂ)/2 else if j.natAbs = 1 then -I/8 else 0 := by
  simp only [signedStart, polynomialStart, addKick, Pi.add_apply, PiLp.add_apply, wind_flat,
    zero_add, sumState_apply, column_row, Finset.sum_ite_eq, Finset.mem_range]
  match j.natAbs with
  | 0 | 1 => norm_num [finiteRows] <;> ring
  | k+2 => simp [show ¬k+2 < 1+1 by omega, show k+2 ≠ 1 by omega]

variable {a : ℕ → ℝ → ℝ} {H : ℝ}

private theorem rows_start (m : ℝ) (head : a 0 0 = m/2)
    (tail : ∀ j, a (j+1) 0 = finiteRows (j+1) 0) :
    polynomialStart (1/4) 1 (fun j => a j 0) = signedStart m := by
  unfold signedStart
  congr 1
  funext j
  cases j with
  | zero => exact head
  | succ j => exact tail j

/-- The finite solution vanishes on the higher levels. For the other
one the rotation of each signed row recovers a strictly negative number. -/
private theorem high_sign (h : SignChange a H) {j : ℤ} (hj : 2 ≤ j.natAbs)
    {t : ℝ} (ht : t ∈ Ioc 0 H) :
    signedRows finiteRows j t = 0 ∧ (I^j.natAbs * signedRows a j t).re < 0 := by
  obtain ⟨k,hk⟩ : ∃ k, j.natAbs = k+2 := ⟨j.natAbs-2, by omega⟩
  unfold signedRows
  rw [← mul_assoc, ← mul_pow, hk]
  simpa [finiteRows] using h.negative k t ht

private theorem realize_sign (m : ℝ) (hH : 0 ≤ H) (h : Rows a step prescription 0 H)
    (cont : ∀ j, ContinuousOn (a j) (Icc 0 H))
    (bound : ∃ C : ℝ, ∀ j, ∀ t ∈ Icc 0 H, |a j t| ≤ C)
    (head : a 0 0 = m/2) (tail : ∀ j, a (j+1) 0 = finiteRows (j+1) 0) :
    ∃ u : ℝ → State, u 0 = signedStart m ∧ Arc u (fun t => (sharedForce t).val) 0 H ∧
      (∀ t ∈ Icc 0 H, Vertical ((u t).val - (wind one_pos (2 * step t)).val)) ∧
      (∀ j, ∀ t ∈ Icc 0 H, rows 1 1 u j t = signedRows a j t) := by
  have high (j : ℕ) (hj : 1 < j) : a j 0 = 0 := by
    obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
    exact tail (k+1)
  rw [step_eq_shear] at h
  rw [← rows_start m head tail, step_eq_shear]
  exact h.realize_forced hH cont bound high sharedForce force_cont.continuousOn
    (fun t _ => force_vertical t) (fun j t _ => sharedForce_row j t)

/-- The sign reversal under the same continuous prescription on actual
arcs. At each positive date the high rows vanish for the first motion
and have strictly negative rotated coefficients for the second. -/
theorem forced_pair (hH : 0 ≤ H) :
    ∃ (u v : ℝ → State) (a : ℕ → ℝ → ℝ),
      u 0 = signedStart 1 ∧ v 0 = signedStart (-1) ∧
      Arc u (fun t => (sharedForce t).val) 0 H ∧ Arc v (fun t => (sharedForce t).val) 0 H ∧
      (∀ t ∈ Icc 0 H, Vertical ((u t).val - (wind one_pos (2 * step t)).val) ∧
        Vertical ((v t).val - (wind one_pos (2 * step t)).val)) ∧
      (∀ j, ∀ t ∈ Icc 0 H, rows 1 1 u j t = signedRows finiteRows j t ∧
        rows 1 1 v j t = signedRows a j t) ∧
      SignChange a H ∧
      ∀ j : ℤ, 2 ≤ j.natAbs → ∀ t ∈ Ioc 0 H,
        rows 1 1 u j t = 0 ∧ (I^j.natAbs * rows 1 1 v j t).re < 0 := by
  obtain ⟨u, ui, hu, uv, ul⟩ := realize_sign 1 hH (finite_law H)
    (fun j => (finite_cont j).continuousOn) (finite_bound H)
    (by norm_num [finiteRows]) (fun _ => rfl)
  obtain ⟨_, _, _, changed⟩ := sign_change_exists hH
  obtain ⟨v, vi, hv, vv, vl⟩ := realize_sign (-1) hH changed.law changed.cont changed.bound
    (by rw [changed.center]; norm_num [finiteRows]) changed.rest
  refine ⟨u, v, _, ui, vi, hu, hv, fun t ht => ⟨uv t ht, vv t ht⟩,
    fun j t ht => ⟨ul j t ht, vl j t ht⟩, changed, ?_⟩
  intro j hj t ht
  rw [ul j t (Ioc_subset_Icc_self ht), vl j t (Ioc_subset_Icc_self ht)]
  exact high_sign changed hj ht

end
end APulso.Agreement
