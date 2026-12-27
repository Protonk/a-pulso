import Water.Surface

/-! Undo the two-mode projection for one more mode. The horizontal face
fluxes of the pool are outside the theorem. -/

namespace Water.Fifth
open APulso Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.Lifetime Real Surface

variable {R : Type}

def decay [Mul R] [Neg R] [OfNat R 25] (exponential : R → R) (t : R) :=
  exponential (-25*t)

def shift [Sub R] [Mul R] [Div R] [OfNat R 2] (pi q e₃ e₅ : R) :=
  2 * q * (e₅ - e₃) / pi

def reflect [Neg R] [Mul R] [Div R] [OfNat R 3] [OfNat R 17] (b : R) :=
  -3 * b / 17

def current [Add R] [Mul R] [OfNat R 8] (v q : R) := v + 8*q
def contrast [Sub R] [Add R] [Mul R] [OfNat R 1] (rootTwo s dm : R) :=
  s - (rootTwo + 1)*dm

noncomputable section

theorem at_top (a b q : ℝ) :
    (velocity (adjusted a b q).val 2 ![0,0,0]).re =
      current (surfaceVelocity π (√2) (Column.moments a b).1 (Column.moments a b).2) q := by
  rw [Surface.read, surface_eq, current]
  simp only [mul_zero, cos_zero]
  ring

/-- A shear with a fifth cosine is still a single attained unforced flow.
In the new two-mode coordinates the third coefficient absorbs the part
that no longer cancels. -/
theorem coast (a b q t : ℝ) (ht : 0 ≤ t) :
    t ∈ (flowPrefix (adjusted a b q)).attained ∧
    PeriodicIVP.flow.value (adjusted a b q) t =
      adjusted (a * exp (-t)) (b * exp (-9*t) + 3*q*(exp (-9*t) - decay exp t))
        (q * decay exp t) := by
  have len : length fifth.k = 5 := by
    rw [← sq_eq_sq₀ (show 0 ≤ length fifth.k from norm_nonneg _) (by norm_num)]
    norm_num [fifth,length,vector,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    rfl
  have u := Column.profileArc a (b + 3*q) t
  have v := Column.line fifth (5*q) (by rw [len]; norm_num) t
  rw [len] at v
  have path : Arc (fun s => addKick
      (Column.profile (a * exp (-s)) ((b + 3*q) * exp (-9*s)))
      (Wave.cosine fifth (5*q * HeatLine.decay 5 s))) (fun _ => 0) 0 t := by
    constructor
    · simp only [hilbert3_addKick]
      exact u.regular.add v.regular
    · intro s hs k
      have d := (u.equation s hs k).add (v.equation s hs k)
      have vertical : Vertical (addKick
          (Column.profile (a * exp (-s)) ((b + 3*q) * exp (-9*s)))
          (Wave.cosine fifth (5*q * HeatLine.decay 5 s))).val :=
        ((Column.vertical Nine.xMode rfl rfl (a * exp (-s))).add
        (Column.vertical Column.third rfl rfl ((b + 3*q) * exp (-9*s)))).add
        (Column.vertical fifth rfl rfl (5*q * HeatLine.decay 5 s))
      rw [vectorField, vertical.bilinear_zero vertical.plane]
      simp only [vectorField, Column.nonlinear, Wave.cosine_bilinear] at d
      simp only [one_smul, addKick, PeriodicStability.laplacian, Pi.add_apply, Pi.zero_apply, add_zero, smul_add] at d ⊢
      exact d
  have eq := path.identify_coast ht (fun _ _ => rfl)
  simp [HeatLine.decay, show (5:ℝ)^2 = 25 by norm_num] at eq
  unfold adjusted decay
  rw [show b * exp (-9*t) + 3*q*(exp (-9*t) - exp (-25*t)) + 3*(q * exp (-25*t))
      = (b + 3*q) * exp (-9*t) by ring, ← mul_assoc (5:ℝ) q]
  simpa using eq

/-- Give the same observed column its equal-energy alternative. -/
theorem equal_initial (a b : ℝ) :
    Column.measure (adjusted a b (reflect b)) = Column.moments a b ∧
    square (adjusted a b (reflect b)) = square (Column.profile a b) := by
  refine ⟨unchanged _ _ _, ?_⟩
  have h := equal_square a (-b/17)
  rwa [show -17 * (-b/17) = b by ring, show 3 * (-b/17) = reflect b by unfold reflect; ring] at h

/-- The mean and contrast corrections to the usual two-mode step. -/
theorem report (a b q t : ℝ) (ht : 0 ≤ t) :
    let old := step t (Column.moments a b)
    let dm := shift π q (fast exp t) (decay exp t)
    Column.measure (PeriodicIVP.flow.value (adjusted a b q) t) =
      (old.1 + dm, contrast (√2) old.2 dm) := by
  dsimp only
  rw [(coast a b q t ht).2, unchanged, (column a b t ht).2.2, Column.moments_eq, Column.moments_eq]
  unfold shift slow fast contrast
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

/-- Every positive coast exposes the initially hidden component in the mean. -/
theorem detected (a b q t : ℝ) (ht : 0 < t) :
    (Column.measure (PeriodicIVP.flow.value (adjusted a b q) t)).1 =
    (Column.measure (PeriodicIVP.flow.value (Column.profile a b) t)).1 ↔ q = 0 := by
  rw [report a b q t ht.le, (Column.coast a b t ht.le).2, (column a b t ht.le).2.2]
  have diff : decay exp t - fast exp t ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (exp_lt_exp.mpr (by linarith)))
  change (Column.moments (a * exp (-t)) (b * exp (-9*t))).1 +
    shift π q (fast exp t) (decay exp t) =
    (Column.moments (a * exp (-t)) (b * exp (-9*t))).1 ↔ _
  simp [shift, diff, Real.pi_ne_zero]

end
end Water.Fifth
