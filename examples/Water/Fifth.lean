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

/-! ### Two columns with the same initial readings (§2.3) -/

def turns : State := Column.profile (1/2) (-1)
def forward : State := adjusted (1/2) (-1) (3/17)

theorem pair_profiles (x : ℝ) :
    (velocity turns.val 2 ![x,0,0]).re = 1/2 * cos x - cos (3*x) ∧
    (velocity forward.val 2 ![x,0,0]).re =
      1/2 * cos x - 8/17 * cos (3*x) + 15/17 * cos (5*x) := by
  unfold turns forward
  rw [Surface.read, Column.read_profile]
  simp [angle, Nine.xMode, Column.third, vector, Fin.sum_univ_three]
  constructor <;> ring

/-- Both the two layer readings and the integrated square agree. -/
theorem pair_initial :
    Column.measure forward = Column.measure turns ∧ square forward = square turns := by
  have h := equal_initial (1/2) (-1)
  rw [show reflect (-1 : ℝ) = 3/17 by unfold reflect; norm_num] at h
  exact h

/-- At launch the two common layer averages are strictly positive. -/
theorem pair_layers :
    let p := Column.measure turns
    p.1 + p.2 = √2 / (3*π) ∧ p.1 - p.2 = (10 - √2) / (3*π) ∧
      0 < p.1 + p.2 ∧ 0 < p.1 - p.2 := by
  rw [show Column.measure turns = Column.moments (1/2) (-1) by rfl, Column.moments_eq]
  dsimp
  have root : √2 < 10 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  field_simp
  constructor
  · ring
  constructor
  · ring
  constructor <;> linarith [sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)]

/-- Read the surface of the isolated column at local time t. -/
def surfaceAt (u : State) (t : ℝ) : ℝ :=
  (velocity (PeriodicIVP.flow.value u t).val 2 ![0,0,0]).re

theorem pair_readings (t : ℝ) (ht : 0 ≤ t) :
    t ∈ (flowPrefix turns).attained ∧ t ∈ (flowPrefix forward).attained ∧
    surfaceAt turns t = 1/2 * exp (-t) - exp (-9*t) ∧
    surfaceAt forward t = 1/2 * exp (-t) - 8/17 * exp (-9*t) + 15/17 * exp (-25*t) := by
  obtain ⟨hu,vu⟩ := Column.coast (1/2) (-1) t ht
  obtain ⟨hv,vv⟩ := coast (1/2) (-1) (3/17) t ht
  refine ⟨hu, hv, ?_, ?_⟩
  · unfold surfaceAt turns
    rw [vu, Column.read_profile]
    simp [angle, Fin.sum_univ_three]
    ring
  · unfold surfaceAt forward
    rw [vv, Surface.read, Column.read_profile]
    simp [angle, Fin.sum_univ_three, decay]
    ring

/-- One surface changes sign exactly once. The other has a positive
lower bound after the decay of the slow mode is removed. -/
theorem pair_signs (t : ℝ) (ht : 0 ≤ t) :
    (surfaceAt turns t < 0 ↔ t < log 2 / 8) ∧
    (surfaceAt turns t = 0 ↔ t = log 2 / 8) ∧
    (0 < surfaceAt turns t ↔ log 2 / 8 < t) ∧
    1/34 ≤ exp t * surfaceAt forward t := by
  obtain ⟨first, second⟩ := (pair_readings t ht).2.2
  have scale : 0 < 2 * exp (9*t) := by positivity
  have compare : 2 * exp (9*t) * surfaceAt turns t = exp (8*t) - exp (log 2) := by
    rw [first, exp_log (by norm_num : (0:ℝ) < 2)]
    have a : exp (9*t) * exp (-t) = exp (8*t) := by rw [← exp_add]; ring_nf
    have b : exp (9*t) * exp (-9*t) = 1 := by
      rw [← exp_add, show 9*t + -9*t = 0 by ring, exp_zero]
    linear_combination a - 2*b
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_lt_mul_iff_right₀ scale, mul_zero, compare, sub_neg, exp_lt_exp,
      lt_div_iff₀ (by norm_num : (0:ℝ) < 8), mul_comm t]
  · have eq : 2 * exp (9*t) * surfaceAt turns t = 0 ↔ surfaceAt turns t = 0 :=
      mul_eq_zero.trans (or_iff_right scale.ne')
    rw [← eq, compare, sub_eq_zero, exp_eq_exp, eq_div_iff (by norm_num : (8:ℝ) ≠ 0),
      mul_comm t]
  · rw [← mul_pos_iff_of_pos_left scale, compare, sub_pos, exp_lt_exp,
      div_lt_iff₀ (by norm_num : (0:ℝ) < 8), mul_comm t]
  · rw [second]
    have first_decay : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have third_decay : exp t * exp (-9*t) ≤ 1 := by rw [← exp_add, exp_le_one_iff]; linarith
    linarith only [first_decay, third_decay, mul_pos (exp_pos t) (exp_pos (-25*t))]

end
end Water.Fifth
