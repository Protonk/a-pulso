import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A strip with one discharging wall

The right-going characteristic carries P = Q + cη. Discharging q at
the right endpoint means Q = q there. The wall sees the present level
(P−q)/c and sends cη−Q back into the strip. We solve the scalar law
at this level and derive P along a regular characteristic for finitely
many depth modes. This gives no existence theorem for the full strip.
-/

namespace Water.Wall

section Arithmetic
variable {R : Type}

def level [Sub R] [Div R] (c P q : R) := (P-q)/c

def reflected [Sub R] [Mul R] [OfNat R 2] (P q : R) := P - 2*q

/-- Critical discharge per unit width for a nonnegative excess depth. -/
def outfall [Div R] [Mul R] [OfNat R 2] [OfNat R 3] (root : R → R) (g head : R) :=
  2/3 * head * root (2*g*head/3)

end Arithmetic

open Set Real Finset
noncomputable section

section Feedback
variable {c P P' q q' : ℝ} {f : ℝ → ℝ}

theorem instantaneous (hc : 0 < c) (η q : ℝ) :
    level c (q + c*η) q = η := by
  rw [level, add_sub_cancel_left, mul_div_cancel_left₀ _ hc.ne']

/-- For fixed arriving data, the residual of a trial discharge bounds
its absolute error, even for a very steep outlet law. -/
theorem residual (hc : 0 < c) (hf : Monotone f) (sol : q = f (level c P q)) (w : ℝ) :
    |w - q| ≤ |w - f (level c P w)| := by
  rcases le_total q w with h | h
  · have sub : f (level c P w) ≤ q :=
      (hf (div_le_div_of_nonneg_right (sub_le_sub_left h P) hc.le)).trans sol.ge
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (sub_le_sub_left sub w).trans (le_abs_self _)
  · have sub : q ≤ f (level c P w) :=
      sol.le.trans (hf (div_le_div_of_nonneg_right (sub_le_sub_left h P) hc.le))
    rw [abs_sub_comm w q, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm w]
    exact (sub_le_sub_right sub w).trans (le_abs_self _)

/-- Both the discharge and the level increase weakly with P.
The change in discharge cannot exceed the change in P. -/
theorem compare (hc : 0 < c) (hf : Monotone f) (sol : q = f (level c P q))
    (sol' : q' = f (level c P' q')) (ord : P ≤ P') :
    q ≤ q' ∧ q' - q ≤ P' - P := by
  have h : P - q ≤ P' - q' := by
    by_contra! bad
    have hq : q' ≤ q := sol'.le.trans ((hf
      (div_le_div_of_nonneg_right bad.le hc.le)).trans sol.ge)
    linarith
  exact ⟨sol.le.trans ((hf (div_le_div_of_nonneg_right h hc.le)).trans sol'.ge),
    by linarith⟩

theorem unique (hc : 0 < c) (hf : Monotone f)
    (sol : q = f (level c P q)) (sol' : q' = f (level c P q')) : q = q' := by
  have err := residual hc hf sol q'
  rw [← sol', sub_self, abs_zero] at err
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp err)).symm

/-- Zero and the discharge at the uncorrected level bracket a solution
in either order. The proof also works for signed continuous laws. -/
theorem solve (hc : 0 < c) (hf : Monotone f) (cont : Continuous f) (P : ℝ) :
    ∃! q, q = f (level c P q) := by
  let F (q : ℝ) := f (level c P q)
  have anti : Antitone F := fun _ _ h =>
    hf (div_le_div_of_nonneg_right (sub_le_sub_left h P) hc.le)
  let R (q : ℝ) := q - F q
  have hR : Continuous R := continuous_id.sub (cont.comp
    ((continuous_const.sub continuous_id).div_const c))
  have root {x y : ℝ} (h : x ≤ y) (hx : x ≤ F x) (hy : F y ≤ y) :
      ∃ q, q = F q := by
    obtain ⟨q, _, eq⟩ := intermediate_value_Icc h hR.continuousOn
      (show (0:ℝ) ∈ Icc (R x) (R y) from ⟨sub_nonpos.mpr hx, sub_nonneg.mpr hy⟩)
    exact ⟨q, sub_eq_zero.mp eq⟩
  have ex : ∃ q, q = F q := by
    rcases le_total 0 (F 0) with h | h
    · exact root h h (anti h)
    · exact root h (anti h) h
  obtain ⟨q, eq⟩ := ex
  exact ⟨q, eq, fun _ other => unique hc hf other eq⟩

/-- The returned characteristic is nonexpansive even if the discharge
takes most of the variation and reverses the sign of the reflection. -/
theorem reflection_bound (hc : 0 < c) (hf : Monotone f)
    (sol : q = f (level c P q)) (sol' : q' = f (level c P' q')) :
    |reflected P q - reflected P' q'| ≤ |P - P'| := by
  unfold reflected
  rcases le_total P P' with h | h
  · obtain ⟨a,b⟩ := compare hc hf sol sol' h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨a,b⟩ := compare hc hf sol' sol h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- For a law at rest at zero, gηq is the power leaving the strip. -/
theorem passive (hc : 0 < c) (hf : Monotone f) (rest : f 0 = 0)
    (sol : q = f (level c P q)) {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ g * level c P q * q ∧
    g * (P^2 - reflected P q ^ 2) = 4*c * (g * level c P q * q) := by
  constructor
  · rw [mul_assoc]
    refine mul_nonneg hg ?_
    rcases le_total 0 (level c P q) with h | h
    · exact mul_nonneg h (rest.ge.trans ((hf h).trans sol.ge))
    · exact mul_nonneg_of_nonpos_of_nonpos h (sol.le.trans ((hf h).trans rest.le))
  · have eq : c * level c P q = P-q := mul_div_cancel₀ _ hc.ne'
    calc
      _ = 4*g*(P-q)*q := by unfold reflected; ring
      _ = _ := by rw [← eq]; ring

end Feedback

section Crest

variable {g h c P q : ℝ}

/-- The crest h is measured above the resting surface.
This is the scalar candidate at a free outlet. -/
def law (g h η : ℝ) := outfall sqrt g (max (η-h) 0)

theorem law_continuous (g h : ℝ) : Continuous (law g h) := by
  unfold law outfall
  fun_prop

theorem law_mono (hg : 0 ≤ g) (h : ℝ) : Monotone (law g h) := by
  intro x y hxy
  have hh := max_le_max (sub_le_sub_right hxy h) (le_refl (0:ℝ))
  have hy : 0 ≤ max (y-h) 0 := le_max_right _ _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2/3))
    (sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ 2*g)) (by norm_num : (0:ℝ) ≤ 3))) (sqrt_nonneg _) (by positivity)

theorem law_dry (g : ℝ) {η : ℝ} (dry : η ≤ h) : law g h η = 0 := by
  simp [law, outfall, max_eq_right (sub_nonpos.mpr dry)]

theorem law_nonneg (g h η : ℝ) : 0 ≤ law g h η :=
  mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (sqrt_nonneg _)

theorem law_pos (hg : 0 < g) {η : ℝ} : 0 < law g h η ↔ h < η := by
  refine ⟨fun pos => lt_of_not_ge fun dry => pos.ne' (law_dry g dry), fun wet => ?_⟩
  have pos := sub_pos.mpr wet
  rw [law, max_eq_left pos.le, outfall]
  positivity

theorem wall_solve (hc : 0 < c) (hg : 0 ≤ g) (h P : ℝ) :
    ∃! q, q = law g h (level c P q) :=
  solve hc (law_mono hg h) (law_continuous g h) P

/-- No discharge at equality. The correction cannot delay opening. -/
theorem opening (hc : 0 < c) (hg : 0 < g) (sol : q = law g h (level c P q)) :
    0 < q ↔ c*h < P := by
  have pos := law_nonneg g h (level c P q)
  rw [← sol] at pos
  have above := law_pos (h := h) (η := level c P q) hg
  rw [← sol, level, lt_div_iff₀ hc] at above
  constructor
  · intro hq
    linarith [above.mp hq]
  · intro hP
    apply lt_of_le_of_ne pos
    intro zero
    have := above.mpr (by linarith)
    linarith

/-- On an open outlet the uncorrected discharge is strictly too large. -/
theorem overestimate (hc : 0 < c) (hg : 0 < g) (sol : q = law g h (level c P q))
    (wet : c*h < P) : q < law g h (P/c) := by
  have pos := (opening hc hg sol).mpr wet
  have wet' : h < level c P q := (law_pos hg).mp (pos.trans_eq sol)
  have smaller : level c P q < P/c :=
    (div_lt_div_iff_of_pos_right hc).mpr (sub_lt_self _ pos)
  have a := sub_pos.mpr wet'
  have b := sub_lt_sub_right smaller h
  have hp := a.trans b
  refine sol.trans_lt ?_
  rw [law, law, max_eq_left a.le, max_eq_left (a.trans b).le, outfall, outfall]
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
    (mul_lt_mul_of_pos_left b (by norm_num : (0:ℝ) < 2/3))
    (sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left b.le (by positivity)) (by norm_num)))
    (by positivity) (by positivity)

end Crest

section Characteristic

variable {ι : Type*} [Fintype ι]

/-- The two coordinates of the fields are time and horizontal position. -/
abbrev Field := ℝ × ℝ → ℝ

def flux (H : ℝ) (b : ι → ℝ) (U : ι → Field) (z : ℝ × ℝ) :=
  H * ∑ i, b i * U i z

def wave (H c : ℝ) (b : ι → ℝ) (η : Field) (U : ι → Field) (z : ℝ × ℝ) :=
  flux H b U z + c * η z

def drag (H : ℝ) (b d : ι → ℝ) (U : ι → Field) (z : ℝ × ℝ) :=
  H * ∑ i, b i * d i * U i z

/-- Only interior points of a ray segment need derivatives. The trace
at either endpoint will be taken by continuity. -/
structure Interior (H g : ℝ) (b d : ι → ℝ) (η : Field) (U : ι → Field)
    (z : ℝ × ℝ) : Prop where
  surface : DifferentiableAt ℝ η z
  velocity : ∀ i, DifferentiableAt ℝ (U i) z
  continuity : fderiv ℝ η z (1,0) = -H * ∑ i, b i * fderiv ℝ (U i) z (0,1)
  momentum : ∀ i, fderiv ℝ (U i) z (1,0) = -2*g*b i * fderiv ℝ η z (0,1) - d i * U i z

variable {H g c W T t : ℝ} {b d : ι → ℝ} {η : Field} {U : ι → Field}

private theorem along (D : (ℝ × ℝ) →L[ℝ] ℝ) :
    D (1,c) = D (1,0) + c * D (0,1) := by
  rw [show ((1,c) : ℝ × ℝ) = (1,0) + c • ((0,1) : ℝ × ℝ) by simp,
    map_add, map_smul, smul_eq_mul]

/-- Chain rule on either family of characteristics. The sign of c
chooses the direction. The pressure and continuity terms cancel. -/
theorem characteristic {γ : ℝ → ℝ × ℝ} (ray : HasDerivAt γ (1,c) t)
    (speed : c^2 = 2*g*H * ∑ i, b i ^ 2) (p : Interior H g b d η U (γ t)) :
    HasDerivAt (fun s => wave H c b η U (γ s)) (-drag H b d U (γ t)) t := by
  have h := (p.surface.hasFDerivAt.comp_hasDerivAt t ray).const_mul c
  have u := (HasDerivAt.fun_sum (u := univ) fun i _ =>
    ((p.velocity i).hasFDerivAt.comp_hasDerivAt t ray).const_mul (b i)).const_mul H
  apply (u.fun_add h).congr_deriv
  simp_rw [along (c := c), p.momentum, p.continuity]
  rw [mul_add c, ← mul_assoc c c, ← sq, speed, ← add_assoc]
  unfold drag
  simp only [mul_sum, sum_mul, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The ray ends at x = W at time T. -/
def segment (c W T s : ℝ) : ℝ × ℝ := (s, W + c*(s-T))

theorem segment_deriv (c W T t : ℝ) : HasDerivAt (segment c W T) (1,c) t := by
  unfold segment
  simpa only [mul_one] using (hasDerivAt_id' t).prodMk
    ((((hasDerivAt_id' t).sub_const T).const_mul c).const_add W)

/-- The incoming value is carried by interior data along the segment.
Unlike the present flux q, the single endpoint value of the integrand
has no effect on the integral. -/
def arrival (H c W T t : ℝ) (b d : ι → ℝ) (η : Field) (U : ι → Field) :=
  wave H c b η U (segment c W T t) - ∫ s in t..T, drag H b d U (segment c W T s)

/-- The interior solves the strip equations on the open segment. Only
continuity of the fields along the closed segment is used at the wall. -/
theorem arrival_eq (ht : t ≤ T) (speed : c^2 = 2*g*H * ∑ i, b i ^ 2)
    (hη : ContinuousOn (fun s => η (segment c W T s)) (Icc t T))
    (hu : ∀ i, ContinuousOn (fun s => U i (segment c W T s)) (Icc t T))
    (p : ∀ s ∈ Ioo t T, Interior H g b d η U (segment c W T s)) :
    arrival H c W T t b d η U = flux H b U (T,W) + c*η (T,W) := by
  have cw : ContinuousOn (fun s => wave H c b η U (segment c W T s)) (Icc t T) :=
    ((continuousOn_finsetSum univ fun i _ => (hu i).const_mul (b i)).const_mul H).fun_add
      (hη.const_mul c)
  have cd : ContinuousOn (fun s => drag H b d U (segment c W T s)) (Icc t T) :=
    (continuousOn_finsetSum univ fun i _ => (hu i).const_mul (b i * d i)).const_mul H
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht cw
    (fun s hs => characteristic (segment_deriv c W T s) speed (p s hs))
    (ContinuousOn.intervalIntegrable_of_Icc ht cd.neg)
  rw [intervalIntegral.integral_neg,
    show segment c W T T = (T,W) by simp [segment]] at ftc
  change _ = wave H c b η U (T,W)
  unfold arrival
  linarith only [ftc]

/-- Given P from a regular interior characteristic, a wall law on the
actual trace is exactly the scalar equation solved by `solve`. -/
theorem trace_iff (hc : 0 < c) {P q : ℝ} (arrives : P = q + c * η (T,W)) (f : ℝ → ℝ) :
    q = f (η (T,W)) ↔ q = f (level c P q) := by
  rw [arrives, instantaneous hc]

/-- The density uses the same normalization as the finite strip. -/
def density (H g : ℝ) (η : Field) (U : ι → Field) (z : ℝ × ℝ) :=
  g * η z ^ 2 / 2 + H * (∑ i, U i z ^ 2) / 4

def heat (H : ℝ) (d : ι → ℝ) (U : ι → Field) (z : ℝ × ℝ) :=
  H / 2 * ∑ i, d i * U i z ^ 2

/-- Local energy balance in the linear interior. This identifies the
flux gηQ used in the wall passivity calculation. -/
theorem power_deriv {x : ℝ} (p : Interior H g b d η U (t,x)) :
    HasDerivAt (fun y => g * η (t,y) * flux H b U (t,y))
      (-(deriv (fun s => density H g η U (s,x)) t + heat H d U (t,x))) x := by
  have dx := (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
  have dt := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have de := (((p.surface.hasFDerivAt.comp_hasDerivAt t dt).fun_pow 2).const_mul g).div_const 2
  have du := ((HasDerivAt.fun_sum (u := univ) fun i _ =>
    ((p.velocity i).hasFDerivAt.comp_hasDerivAt t dt).fun_pow 2).const_mul H).div_const 4
  have dq := (HasDerivAt.fun_sum (u := univ) fun i _ =>
    ((p.velocity i).hasFDerivAt.comp_hasDerivAt x dx).const_mul (b i)).const_mul H
  have dp := (p.surface.hasFDerivAt.comp_hasDerivAt x dx).const_mul g
  apply (dp.fun_mul dq).congr_deriv
  have e := (de.fun_add du).deriv
  simp only [Function.comp_apply, p.continuity, p.momentum] at e
  unfold density heat
  rw [e]
  simp only [Function.comp_apply, div_eq_mul_inv, mul_sum, sum_mul,
    ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- At a fixed time sum the local rates across a strip sealed on the
left. Differentiating a total energy under the integral sign would
require further hypotheses. -/
theorem power_balance (hW : 0 ≤ W)
    (p : ∀ x ∈ Ioo 0 W, Interior H g b d η U (t,x))
    (closed : flux H b U (t,0) = 0)
    (cont : ContinuousOn (fun x => g * η (t,x) * flux H b U (t,x)) (Icc 0 W))
    (integrable : IntervalIntegrable (fun x =>
      deriv (fun s => density H g η U (s,x)) t + heat H d U (t,x)) MeasureTheory.volume 0 W) :
    (∫ x in (0:ℝ)..W, deriv (fun s => density H g η U (s,x)) t + heat H d U (t,x)) =
      -(g * η (t,W) * flux H b U (t,W)) := by
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hW cont
    (fun x hx => power_deriv (p x hx)) integrable.neg
  rw [intervalIntegral.integral_neg, closed, mul_zero, sub_zero] at ftc
  exact neg_eq_iff_eq_neg.mp ftc

/-- Integrate the local surface rates over a strip sealed on the left. -/
theorem volume_balance (hW : 0 ≤ W)
    (p : ∀ x ∈ Ioo 0 W, Interior H g b d η U (t,x))
    (closed : flux H b U (t,0) = 0)
    (cont : ContinuousOn (fun x => flux H b U (t,x)) (Icc 0 W))
    (integrable : IntervalIntegrable (fun x => deriv (fun s => η (s,x)) t)
      MeasureTheory.volume 0 W) :
    (∫ x in (0:ℝ)..W, deriv (fun s => η (s,x)) t) = -flux H b U (t,W) := by
  have diff (x) (hx : x ∈ Ioo 0 W) : HasDerivAt (fun y => flux H b U (t,y))
      (-(deriv (fun s => η (s,x)) t)) x := by
    have dx := (hasDerivAt_const x t).prodMk (hasDerivAt_id' x)
    have dt := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    have dq := (HasDerivAt.fun_sum (u := univ) fun i _ =>
      (((p x hx).velocity i).hasFDerivAt.comp_hasDerivAt x dx).const_mul (b i)).const_mul H
    have de : deriv (fun s => η (s,x)) t = fderiv ℝ η (t,x) (1,0) :=
      ((p x hx).surface.hasFDerivAt.comp_hasDerivAt t dt).deriv
    rw [de, (p x hx).continuity, neg_mul, neg_neg]
    exact dq
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hW cont diff integrable.neg
  rw [intervalIntegral.integral_neg, closed, sub_zero] at ftc
  exact neg_eq_iff_eq_neg.mp ftc

end Characteristic
end
end Water.Wall
