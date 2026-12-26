import APulso.ActionModulus
import APulso.Approximation
import APulso.FiniteFieldCont
import APulso.HalfLife
import Toromi.LifetimeComparisonDensity

/-! Drive a finite Fourier field from rest by a continuous force that
vanishes at both ends. A cubic interpolation matches the unforced
derivative at the switch. Its main term traverses a straight segment
once, and the remaining force stays bounded as the duration shrinks. -/

namespace APulso.Slice
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set
noncomputable section

namespace Preparation

variable {x v : State} {T t : ℝ} {F : ℝ × ℝ → State}

private def rise (r : ℝ) := 3*r^2 - 2*r^3
private def tangent (r : ℝ) := r^3 - r^2
private def slope (r : ℝ) := 3*r^2 - 2*r
private def rate (T t : ℝ) := 6 * (t/T) * (1 - t/T) / T

private theorem rise_deriv (T t : ℝ) :
    HasDerivAt (fun s => rise (s/T)) (rate T t) t := by
  have hr := (hasDerivAt_id' t).div_const T
  apply (((hr.fun_pow 2).const_mul 3).sub ((hr.fun_pow 3).const_mul 2)).congr_deriv
  unfold rate
  push_cast
  ring

private theorem tangent_deriv (pos : 0 < T) (t : ℝ) :
    HasDerivAt (fun s => T * tangent (s/T)) (slope (t/T)) t := by
  have hr := (hasDerivAt_id' t).div_const T
  apply (((hr.fun_pow 3).sub (hr.fun_pow 2)).const_mul T).congr_deriv
  unfold slope
  push_cast
  field_simp

private theorem rate_nonneg (pos : 0 < T) (ht : t ∈ Icc 0 T) : 0 ≤ rate T t := by
  have r := div_nonneg ht.1 pos.le
  have s := sub_nonneg.mpr ((div_le_one pos).mpr ht.2)
  unfold rate
  positivity

private theorem rate_cont (T : ℝ) : Continuous (rate T) := by unfold rate; fun_prop

private theorem rate_integral (pos : 0 < T) : (∫ t in 0..T, rate T t) = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => rise_deriv T t)
    ((rate_cont T).intervalIntegrable _ _)]
  norm_num [rise, div_self pos.ne']

private theorem h5_add (a b : State) :
    hilbert5 (addKick a b) = hilbert5 a + hilbert5 b := by
  apply lp.ext
  funext k
  exact smul_add (length k ^ 5) (a.val k) (b.val k)

private theorem h5_sub (a b : State) :
    hilbert5 (stateDifference a b) = hilbert5 a - hilbert5 b := by
  apply lp.ext
  funext k
  exact smul_sub (length k ^ 5) (a.val k) (b.val k)

private theorem h5_scale (a : State) (r : ℝ) :
    hilbert5 (rescale a r) = r • hilbert5 a := by
  apply lp.ext
  funext k
  exact smul_comm (length k ^ 5) r (a.val k)

/- In the pair p, the first coordinate is the duration and the second
the fraction of that duration already elapsed. -/
private def coeff (p : ℝ × ℝ) := (rise p.2, p.1 * tangent p.2)

private def path (x v : State) (p : ℝ × ℝ) : State :=
  addKick (rescale x (coeff p).1) (rescale v (coeff p).2)

private def remainder (v : State) (F : ℝ × ℝ → State) (p : ℝ × ℝ) : State :=
  stateDifference (rescale v (slope p.2)) (F (coeff p))

private def velocity (x v : State) (T t : ℝ) : State := path x v (T, t/T)

private def force (x v : State) (F : ℝ × ℝ → State) (T t : ℝ) : State :=
  addKick (rescale x (rate T t)) (remainder v F (T, t/T))

private theorem path_cont (x v : State) : Continuous (fun p => hilbert5 (path x v p)) := by
  simp only [path, h5_add, h5_scale, coeff, rise, tangent]
  fun_prop

private theorem remainder_cont (v : State) (cv : Continuous (fun p => hilbert5 (F p))) :
    Continuous (fun p => hilbert5 (remainder v F p)) := by
  simp only [remainder, h5_sub, h5_scale]
  exact Continuous.sub (by unfold slope; fun_prop)
    (cv.comp (show Continuous coeff by unfold coeff rise tangent; fun_prop))

private theorem force_cont (x v : State) (T : ℝ) (cv : Continuous (fun p => hilbert5 (F p))) :
    Continuous (fun t => hilbert5 (force x v F T t)) := by
  simp only [force, h5_add, h5_scale]
  exact ((rate_cont T).smul continuous_const).add
    ((remainder_cont v cv).comp (show Continuous (fun t : ℝ => (T, t/T)) by fun_prop))

private theorem arc (pos : 0 < T)
    (law : ∀ p : ℝ × ℝ, (F p).val = vectorField 1 (p.1 • x.val + p.2 • v.val)) :
    Arc (velocity x v T) (fun t => (force x v F T t).val) 0 T := by
  constructor
  · exact Primitive.continuous3 ((path_cont x v).comp
      (show Continuous (fun t : ℝ => (T, t/T)) by fun_prop)).continuousOn
  · intro t _ k
    apply (((rise_deriv T t).smul_const (x.val k)).add
      ((tangent_deriv pos t).smul_const (v.val k))).hasDerivWithinAt.congr_deriv
    simp only [velocity, path, addKick, force, remainder, stateDifference, rescale, law, coeff,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    abel

private theorem end_values (pos : 0 < T) (hv : v.val = vectorField 1 x.val)
    (law : ∀ p : ℝ × ℝ, (F p).val = vectorField 1 (p.1 • x.val + p.2 • v.val)) :
    velocity x v T 0 = Modes.still ∧ velocity x v T T = x ∧
    force x v F T 0 = Modes.still ∧ force x v F T T = Modes.still := by
  have zero : vectorField 1 0 = 0 := by simpa using Transfer.vectorField_scale x 0
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    norm_num [velocity, path, addKick, rescale, coeff, rise, tangent, div_self pos.ne',
      force, rate, remainder, stateDifference, slope, law, Modes.still_val, zero, hv]

private theorem hidden {k : Lattice} (hx : x.val k = 0) (hv : v.val k = 0) (T t : ℝ) :
    (velocity x v T t).val k = 0 := by
  simp [velocity, path, addKick, rescale, hx, hv]

private theorem h3_cont {y : ℝ × ℝ → State} (cy : Continuous (fun p => hilbert5 (y p))) :
    Continuous (fun p => hilbert3 (y p)) := by
  simpa only [Function.comp_def, Primitive.lower5] using (lowerOperator 2).continuous.comp cy

/- The part of the force other than the straight traversal and the
entire action density have one bound on the closed unit square. -/
private theorem uniform (x v : State) (cv : Continuous (fun p => hilbert5 (F p))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ t ∈ Icc 0 T,
      minusOne (remainder v F (T,t/T)).val ≤ C ∧ wiener (velocity x v T t).val ^ 2 ≤ C := by
  let cost (p : ℝ × ℝ) := 8 * ‖hilbert3 (remainder v F p)‖
  let spend (p : ℝ × ℝ) := (8 * ‖hilbert3 (path x v p)‖)^2
  have c : Continuous cost := (h3_cont (remainder_cont v cv)).norm.const_mul _
  have s : Continuous spend := ((h3_cont (path_cont x v)).norm.const_mul _).pow 2
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := ((0,0) : ℝ × ℝ)) (b := (1,1))).bddAbove_image
    (c.sup s).continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro T pos short t ht
  have mem : (T,t/T) ∈ Icc ((0,0) : ℝ × ℝ) (1,1) :=
    ⟨⟨pos.le, div_nonneg ht.1 pos.le⟩, short, (div_le_one pos).mpr ht.2⟩
  have both := sup_le_iff.mp ((hC (mem_image_of_mem _ mem)).trans (le_max_left _ (0:ℝ)))
  exact ⟨(minusOne_le_wiener _).trans ((wiener_le_hilbert3 _).trans both.1),
    (pow_le_pow_left₀ (tsum_nonneg (fun _ => norm_nonneg _)) (wiener_le_hilbert3 _) 2).trans both.2⟩

private theorem price {C : ℝ} (pos : 0 < T) (x v : State)
    (cv : Continuous (fun p => hilbert5 (F p)))
    (bound : ∀ t ∈ Icc 0 T, minusOne (remainder v F (T,t/T)).val ≤ C) :
    (∫ t in 0..T, minusOne (force x v F T t).val) ≤ minusOne x.val + T*C := by
  let g := force x v F T
  have cg := Primitive.continuous3 (g := g) (H := T) (force_cont x v T cv).continuousOn
  have mass := (path_masses cg (fun t _ => (g t).property.1.1) (fun _ _ _ => rfl)).1
  have cmp (t : ℝ) (ht : t ∈ Icc 0 T) :
      minusOne (g t).val ≤ rate T t * minusOne x.val + C := by
    have main := (NegativeBound.state x).smul (rate T t)
    rw [abs_of_nonneg (rate_nonneg pos ht)] at main
    exact (main.add ((NegativeBound.state _).mono (bound t ht))).total
  have cont := (rate_cont T).mul_const (minusOne x.val)
  calc
    _ ≤ ∫ t in 0..T, rate T t * minusOne x.val + C :=
      intervalIntegral.integral_mono_on pos.le (mass.intervalIntegrable_of_Icc pos.le)
        ((cont.add continuous_const).intervalIntegrable 0 T) cmp
    _ = _ := by
      rw [intervalIntegral.integral_add (cont.intervalIntegrable 0 T) intervalIntegrable_const,
        intervalIntegral.integral_mul_const, rate_integral pos, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero, one_mul]

private theorem action {C : ℝ} (pos : 0 < T) (x v : State)
    (bound : ∀ t ∈ Icc 0 T, wiener (velocity x v T t).val ^ 2 ≤ C) :
    (∫ t in 0..T, wiener (velocity x v T t).val ^ 2) ≤ T*C := by
  let u := velocity x v T
  have cu : ContinuousOn (fun t => hilbert3 (u t)) (Icc 0 T) :=
    ((h3_cont (path_cont x v)).comp (show Continuous (fun t : ℝ => (T, t/T)) by fun_prop)).continuousOn
  have mass := (path_masses cu (fun t _ => (u t).property.1.1) (fun _ _ _ => rfl)).2.1
  calc
    _ ≤ ∫ _ in 0..T, C := intervalIntegral.integral_mono_on pos.le
      ((mass.pow 2).intervalIntegrable_of_Icc pos.le) intervalIntegrable_const bound
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

end Preparation
open Preparation

/-- The vector field is H⁵-valued and continuous on the plane of
the target and its unforced tangent. -/
def Preparable (x : State) : Prop :=
  ∃ v : State, v.val = vectorField 1 x.val ∧ ∃ F : ℝ × ℝ → State,
    (∀ p, (F p).val = vectorField 1 (p.1 • x.val + p.2 • v.val)) ∧
    Continuous (fun p => hilbert5 (F p))

theorem FiniteField.preparable {x : State} (hx : FiniteField x) : Preparable x := by
  obtain ⟨v,hv,h⟩ := hx.field
  exact ⟨v,hv,hx.continuous_field h⟩

/-- Reach a target in arbitrarily little time along its tangent plane. -/
theorem Preparable.prepare {x : State} (hx : Preparable x) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ T < ε ∧ ∃ u g : ℝ → State,
      u 0 = Modes.still ∧ u T = x ∧ g 0 = Modes.still ∧ g T = Modes.still ∧
      ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 T) ∧ Arc u (fun t => (g t).val) 0 T ∧
      (∫ t in 0..T, minusOne (g t).val) ≤ minusOne x.val + ε ∧
      (∫ t in 0..T, wiener (u t).val ^ 2) ≤ ε ∧
      ∀ k, x.val k = 0 → vectorField 1 x.val k = 0 → ∀ t ∈ Icc 0 T, (u t).val k = 0 := by
  obtain ⟨v,hv,F,law,cv⟩ := hx
  obtain ⟨C,nn,control⟩ := uniform x v cv
  obtain ⟨T,pos,small⟩ := exists_between (show 0 < min 1 (ε/(C+1)) by positivity)
  obtain ⟨short,cost⟩ := lt_min_iff.mp small
  have low := (lt_div_iff₀ (by positivity : 0 < C+1)).mp cost
  have spent : T*C ≤ ε := by linarith only [low,pos]
  have cap := control T pos short.le
  obtain ⟨start,finish,on,off⟩ := end_values pos hv law
  refine ⟨T,pos,by linarith only [low,mul_nonneg pos.le nn],velocity x v T,force x v F T,
    start,finish,on,off,(force_cont x v T cv).continuousOn,arc pos law,?_,?_,?_⟩
  · exact (price pos x v cv (fun t ht => (cap t ht).1)).trans (add_le_add le_rfl spent)
  · exact (action pos x v (fun t ht => (cap t ht).2)).trans spent
  · intro k empty flat t _
    exact hidden empty (by rw [hv,flat]) T t

/-- Reach a given trigonometric polynomial from rest in arbitrarily
little time, with a continuous projected force that starts and ends
at zero. The integrated inverse-frequency mass is at most that of
one kick plus the chosen allowance. Every row absent from both the
target and its unforced derivative stays absent throughout. -/
theorem prepare {x : State} (hx : FiniteField x) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ T < ε ∧ ∃ u g : ℝ → State,
      u 0 = Modes.still ∧ u T = x ∧ g 0 = Modes.still ∧ g T = Modes.still ∧
      ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 T) ∧ Arc u (fun t => (g t).val) 0 T ∧
      (∫ t in 0..T, minusOne (g t).val) ≤ minusOne x.val + ε ∧
      (∫ t in 0..T, wiener (u t).val ^ 2) ≤ ε ∧
      ∀ k, x.val k = 0 → vectorField 1 x.val k = 0 → ∀ t ∈ Icc 0 T, (u t).val k = 0 := by
  exact hx.preparable.prepare he

end
end APulso.Slice
