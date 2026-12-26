import APulso.Negative

/-! Approximate a short unforced coast by heat decay in the opening field
and one growing low-frequency correction. The error estimate takes
static Fourier inequalities as input. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set Real
open scoped InnerProductSpace
noncomputable section

def rescale (u : State) (r : ℝ) : State := by
  refine ⟨r • u.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, u.property.1.1, smul_zero]
  · intro k
    rw [Pi.smul_apply, Pi.smul_apply, u.property.1.2.1]
    ext i
    simp [conjVec]
  · intro k
    rw [Pi.smul_apply, ← Complex.coe_smul, inner_smul_right, u.property.1.2.2, mul_zero]
  · apply (u.property.2.mul_left (|r|^2)).congr
    intro k
    simp only [profile, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring

theorem wiener_scale (f : Coeffs) (r : ℝ) : wiener (r • f) = |r| * wiener f := by
  simp only [wiener, Pi.smul_apply, norm_smul, Real.norm_eq_abs, tsum_mul_left]

theorem plusOne_scale (f : Coeffs) (r : ℝ) : plusOne (r • f) = |r| * plusOne f := by
  rw [plusOne, plusOne, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [profile, profile, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_left_comm]

theorem bilinear_scale (f : Coeffs) (r : ℝ) :
    bilinear (r • f) (r • f) = r^2 • bilinear f f := by
  funext k
  have e (p : Lattice) : advectTerm (r • f) (r • f) k p = r^2 • advectTerm f f k p := by
    simp only [advectTerm, Pi.smul_apply, ← Complex.coe_smul, inner_smul_right, smul_smul,
      Complex.ofReal_pow]
    congr 1
    ring
  simp only [bilinear, e, tsum_const_smul'', Pi.smul_apply]
  simp only [projection, ← Complex.coe_smul,
    inner_smul_right, smul_sub, smul_smul, mul_div_assoc]

theorem laplacian_scale (f : Coeffs) (r : ℝ) :
    PeriodicStability.laplacian (r • f) = r • PeriodicStability.laplacian f := by
  funext k
  simp only [PeriodicStability.laplacian, Pi.smul_apply]
  exact smul_comm ..

/-- Data for replacing the high frequency self-interaction by one low
field b. E is the error in that replacement, before integration. -/
structure Transfer (N : ℕ) (a b : State) (E : ℝ) : Prop where
  pos : 0 < N
  high : wiener a.val ≤ N
  low : wiener b.val ≤ 1
  diffuse : plusOne b.val ≤ 1
  heat : NegativeBound (-(N:ℝ)^2 • a.val - PeriodicStability.laplacian a.val) (4*N)
  interaction : NegativeBound (bilinear a.val a.val - (2*(N:ℝ)^2) • b.val) E

namespace Transfer
open HeatRay
variable {N : ℕ} {a b : State} {E : ℝ}

def path (N : ℕ) (a b : State) (t : ℝ) : State :=
  addKick (rescale a (decay N t)) (rescale b (1 - decay N t ^ 2))

theorem start (N : ℕ) (a b : State) : path N a b 0 = a := by
  apply Subtype.ext
  simp [path, rescale, addKick, decay]

def velocity (N : ℕ) (a b : State) (t : ℝ) : Coeffs :=
  (-(N:ℝ)^2 * decay N t) • a.val + (2*(N:ℝ)^2 * decay N t ^ 2) • b.val

theorem decay_bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ decay N t ∧ decay N t ≤ 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht)⟩

theorem vectorField_scale (a : State) (d : ℝ) :
    vectorField 1 (d • a.val) =
      d • PeriodicStability.laplacian a.val + d^2 • bilinear a.val a.val := by
  rw [← laplacian_scale, ← bilinear_scale]
  funext k
  rw [vectorField, one_smul, Pi.add_apply]

variable (c : Transfer N a b E)

include c in
theorem high_error {t : ℝ} (ht : 0 ≤ t) :
    NegativeBound (velocity N a b t - vectorField 1 (decay N t • a.val)) (4*N + E) := by
  obtain ⟨lo,hi⟩ := decay_bounds (N := N) ht
  have first := c.heat.contract ((abs_of_nonneg lo).trans_le hi)
  have sq : decay N t ^ 2 ≤ 1 := by nlinarith
  have second := c.interaction.contract ((abs_of_nonneg (sq_nonneg _)).trans_le sq)
  rw [vectorField_scale, velocity]
  convert first.sub second using 1
  module

include c in
theorem low_error {t : ℝ} (ht : 0 ≤ t) :
    NegativeBound (vectorField 1 (path N a b t).val - vectorField 1 (decay N t • a.val))
      (3*N) := by
  obtain ⟨lo,hi⟩ := decay_bounds (N := N) ht
  have sq : |1 - decay N t ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have diff := field_difference (path N a b t) (rescale a (decay N t))
  have e : (path N a b t).val - (rescale a (decay N t)).val =
      (1 - decay N t^2) • b.val := add_sub_cancel_left _ _
  have err := NegativeBound.of_sum diff.1 diff.2
  rw [e, plusOne_scale, wiener_scale, show (rescale a (decay N t)).val =
    decay N t • a.val from rfl, wiener_scale] at err
  have high := (mul_le_of_le_one_left (show 0 ≤ wiener a.val from
    tsum_nonneg (fun _ => norm_nonneg _)) ((abs_of_nonneg lo).trans_le hi)).trans c.high
  have low0 : 0 ≤ wiener b.val := tsum_nonneg (fun _ => norm_nonneg _)
  have low := (mul_le_of_le_one_left low0 sq).trans c.low
  have plus := (mul_le_of_le_one_left (show 0 ≤ plusOne b.val from
    tsum_nonneg (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))) sq).trans
    c.diffuse
  have hN : (1:ℝ) ≤ N := by exact_mod_cast c.pos
  have mid := mul_le_mul high low (mul_nonneg (abs_nonneg _) low0) (Nat.cast_nonneg _)
  have small := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) low0) low 2
  exact err.mono (by linarith only [mid, plus, small, hN])

def defect (N : ℕ) (a b : State) (t : ℝ) : Coeffs :=
  velocity N a b t - vectorField 1 (path N a b t).val

include c in
theorem bound {t : ℝ} (ht : 0 ≤ t) :
    NegativeBound (defect N a b t) (7*N + E) := by
  have e := (c.high_error ht).sub (c.low_error ht)
  rw [sub_sub_sub_cancel_right] at e
  exact e.mono (by linarith)

theorem continuous (N : ℕ) (a b : State) :
    Continuous (fun t => hilbert3 (path N a b t)) := by
  have eq : (fun t => hilbert3 (path N a b t)) = fun t =>
      decay N t • hilbert3 a + (1 - decay N t ^ 2) • hilbert3 b := by
    funext t
    apply lp.ext
    funext k
    change length k ^ 3 • (decay N t • a.val k + (1 - decay N t ^ 2) • b.val k) =
      decay N t • length k ^ 3 • a.val k + (1 - decay N t ^ 2) • length k ^ 3 • b.val k
    rw [smul_add, smul_comm _ (decay N t), smul_comm _ (1 - decay N t ^ 2)]
  rw [eq]
  unfold decay
  fun_prop

theorem derivative (N : ℕ) (a b : State) (t : ℝ) (k : Lattice) :
    HasDerivAt (fun s => (path N a b s).val k) (velocity N a b t k) t := by
  have d : HasDerivAt (decay N) (-(N:ℝ)^2 * decay N t) t := by
    unfold decay
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-(N:ℝ)^2)).exp
  have e : HasDerivAt (fun s => 1 - decay N s^2) (2*(N:ℝ)^2 * decay N t ^ 2) t := by
    convert! (d.pow 2).const_sub 1 using 1
    norm_num
    ring
  exact (d.smul_const (a.val k)).add (e.smul_const (b.val k))

include c in
theorem forced (H : ℝ) : ForcedOn (path N a b) (defect N a b) (fun _ => 7*N + E) H := by
  refine ⟨(continuous N a b).continuousOn, continuousOn_const, ?_, ?_, fun _ ht => c.bound ht.1⟩
  · intro t ht
    simpa using (c.bound ht.1 ∅)
  · intro t _ k
    rw [defect, Pi.sub_apply, add_sub_cancel]
    exact (derivative N a b t k).hasDerivWithinAt

end Transfer
end
end APulso
