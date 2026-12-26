import Mathlib.Analysis.Complex.ExponentialBounds
import APulso.Intrinsic
import APulso.Interaction

/-! Opposite stationary shears have identical action and switch-off
readings. The same transverse kick generates opposite derivatives in a
new Fourier row of the signed disturbance. -/

namespace APulso.Background
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter
open scoped Topology
noncomputable section

def base : Wave.Mode where
  k := (1, 0, 0)
  nz := by decide
  v := WithLp.toLp 2 ![(0 : ℂ), 1, 0]
  real := by ext i; fin_cases i <;> simp [conjVec]
  div := by simp [freq, PiLp.inner_apply, Fin.sum_univ_three]

def transverse : Wave.Mode where
  k := (0, 1, 0)
  nz := by decide
  v := WithLp.toLp 2 ![(0 : ℂ), 0, 1]
  real := by ext i; fin_cases i <;> simp [conjVec]
  div := by simp [freq, PiLp.inner_apply, Fin.sum_univ_three]

def shear (x _t : ℝ) := Wave.cosine base x
def kick (y : ℝ) := Wave.cosine transverse y

private theorem base_length : length base.k = 1 := by
  simp [base, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]

private theorem base_norm : ‖base.v‖ = 1 := by
  simp [base, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem kick_size (y : ℝ) : minusOne (kick y).val = |y| := by
  rw [kick, Wave.cosine_size]
  simp [transverse, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- Sustaining the shear requires the constant force equal to the shear itself. -/
theorem stationary (x H : ℝ) :
    Arc (shear x) (fun t => (shear x t).val) 0 H where
  regular := by unfold shear; exact continuousOn_const
  equation := by
    intro t _ k
    simp only [shear, Wave.cosine_eigen, base_length, one_pow, Pi.smul_apply,
      neg_smul, one_smul, neg_add_cancel]
    exact hasDerivWithinAt_const _ _ _

theorem action (x s t : ℝ) :
    (∫ r in s..t, wiener (shear x r).val ^ 2) = (t-s) * x^2 := by
  simp [shear, Wave.cosine_wiener, base_norm, sq_abs]

theorem reading (x t : ℝ) : observable (shear x t) = Real.exp (-x^2/2) := by
  have line : HeatLine 1 (shear x t) (fun c => Wave.cosine base (c*x)) |x| := by
    refine ⟨zero_lt_one, fun c => ?_, fun c => ?_, ?_⟩
    · rw [shear, Wave.cosine_scaled base (c*x), Wave.cosine_scaled base x, mul_smul]
    · rw [Wave.cosine_eigen, base_length]
    · rw [shear, Wave.cosine_wiener, base_norm, mul_one, one_mul]
  simpa only [sq_abs] using line.reading

/-- The sum frequency is absent from both inputs. Its polarization is
orthogonal to that frequency, so projection preserves the entire row. -/
theorem mixed (x y : ℝ) :
    Mixed.cross (shear x 0) (kick y) (1,1,0) =
      (-Complex.I * ((x:ℂ)*y/4)) • transverse.v := by
  have h : transverse.k + base.k ≠ 0 := by decide
  have l : transverse.k - base.k ≠ 0 := by decide
  have pol : (Wave.high base transverse h).v = transverse.v := by
    simp [Wave.high, Wave.dot, projection, base, transverse, freq, PiLp.inner_apply,
      Fin.sum_univ_three, EuclideanSpace.norm_eq]
  rw [shear, kick, Mixed.cross, Wave.interaction _ _ h l, Pi.add_apply]
  have off : (1,1,0) ∉ ({(Wave.low base transverse l).k, -(Wave.low base transverse l).k} :
      Finset Lattice) := by decide +revert
  dsimp only [Wave.sine, Wave.harmonic]
  rw [Wave.rows_off _ _ off, add_zero,
    show (1,1,0) = (Wave.high base transverse h).k by rfl, Wave.rows_pos, pol]
  congr 1
  push_cast
  ring

variable {x y H : ℝ} {u v : ℝ → State}

/-- The kick has zero coefficient at (1,1,0). Only the mixed term
can contribute to the initial derivative there. -/
theorem derivative (hH : 0 < H) (hu : Disturbance (shear x) u 0 H) (init : u 0 = kick y) :
    HasDerivWithinAt (fun t => (u t).val (1,1,0))
      ((-Complex.I * ((x:ℂ)*y/4)) • transverse.v) (Ici 0) 0 := by
  have d := hu.equation 0 ⟨le_rfl, hH⟩ (1,1,0)
  have zero : (Wave.cosine transverse y).val (1,1,0) = 0 :=
    Wave.rows_off transverse ((y:ℂ)/2) (k := (1,1,0)) (by decide)
  rw [init, mixed, kick, Wave.cosine_eigen, Pi.smul_apply, zero, smul_zero, zero_add] at d
  exact d

/-- Every sufficiently early positive time distinguishes the two signed
disturbances at a single Fourier row. -/
theorem separate (hH : 0 < H) (hy : 0 < y)
    (hu : Disturbance (shear 1) u 0 H) (iu : u 0 = kick y)
    (hv : Disturbance (shear (-1)) v 0 H) (iv : v 0 = kick y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (u t).val (1,1,0) ≠ (v t).val (1,1,0) := by
  have d := ((derivative hH hu iu).sub (derivative hH hv iv)).mono Ioi_subset_Ici_self
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp d
  have gap := lim.eventually_ne (b₂ := 0) (by
    intro eq
    have same := congrArg (fun w : CVec => (w 2).im) (sub_eq_zero.mp eq)
    simp [transverse] at same
    linarith)
  filter_upwards [gap] with t ht eq
  apply ht
  simp only [slope_def_module, Pi.sub_apply, eq, iu, iv, sub_self, smul_zero]

private theorem realized (hH : 0 < H) (hx : x^2 = 1) (hy : 0 < y)
    (small : 3*y < Real.exp (-H)) :
    ∃ w, Disturbance (shear x) w 0 H ∧ w 0 = kick y := by
  have bound : 3 * minusOne (kick y).val < arcWeight (shear x) 0 H := by
    rwa [arcWeight, action, hx, sub_zero, mul_one, kick_size, abs_of_pos hy]
  have arc := stationary x H
  have cg : ContinuousOn (fun t => hilbert5 (shear x t)) (Icc 0 H) := by
    unfold shear
    exact continuousOn_const
  obtain ⟨w,init,hw,_⟩ := arc.response cg ⟨le_rfl, hH.le⟩ (kick y) bound
  exact ⟨w,hw,init⟩

/-- For any positive horizon and any positive kick inside the certified
radius, the two stationary backgrounds agree on all action increments
and all switch-off readings. The signed disturbances separate. -/
theorem witness (hH : 0 < H) (hy : 0 < y) (small : 3*y < Real.exp (-H)) :
    (∀ s t : ℝ, (∫ r in s..t, wiener (shear 1 r).val ^ 2) =
      ∫ r in s..t, wiener (shear (-1) r).val ^ 2) ∧
    (∀ t, observable (shear 1 t) = observable (shear (-1) t)) ∧
    ∃ u v, Disturbance (shear 1) u 0 H ∧ u 0 = kick y ∧
      Disturbance (shear (-1)) v 0 H ∧ v 0 = kick y ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), (u t).val (1,1,0) ≠ (v t).val (1,1,0) := by
  obtain ⟨u, hu, iu⟩ := realized (x := 1) hH (by norm_num) hy small
  obtain ⟨v, hv, iv⟩ := realized (x := -1) hH (by norm_num) hy small
  exact ⟨by simp [action], by simp [reading], u, v, hu, iu, hv, iv,
    separate hH hy hu iu hv iv⟩

/-- After an arbitrarily long sustained run the raw integrated force
test can fail by a large amount. The last unit of time still admits
every kick of negative Wiener mass at most one ninth. -/
theorem outside_budget (hH : 1 ≤ H) :
    observable (shear 1 0) < 3 * (∫ x in (0:ℝ)..H, minusOne (shear 1 x).val) ∧
    ∀ τ ∈ Icc (H-1) H, ∀ d : State, minusOne d.val ≤ 1/9 →
      ∃ v : ℝ → State, v τ = addKick (shear 1 τ) d ∧ Arc v (fun x => (shear 1 x).val) τ H := by
  constructor
  · have price : (∫ x in (0:ℝ)..H, minusOne (shear 1 x).val) = H := by
      simp [shear,Wave.cosine_size,base_length,base_norm]
    rw [price]
    have upper : observable (shear 1 0) ≤ 1 := G_le_one _
    linarith
  · intro τ ht d hd
    have hτ : τ ∈ Icc 0 H := ⟨(sub_nonneg.mpr hH).trans ht.1,ht.2⟩
    have cg : ContinuousOn (fun x => hilbert5 (shear 1 x)) (Icc 0 H) := by
      unfold shear
      exact continuousOn_const
    apply (stationary 1 H).replay cg hτ d
    rw [arcWeight, action, one_pow, mul_one]
    have e : (1:ℝ)/3 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr Real.exp_one_lt_three
    exact (show 3 * minusOne d.val < Real.exp (-1) by linarith only [e, hd]).trans_le
      (Real.exp_le_exp.mpr (by linarith only [ht.1]))

end
end APulso.Background
