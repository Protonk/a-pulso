import APulso.ThreadLabels
import APulso.CoastReplay
import APulso.PaidMesh

/-! A fixed column uses the first and third cosines on a quarter period.
In Toromi coordinates the first axis measures depth and the third is the
component being evolved. The pair is a single Navier–Stokes solution. -/

namespace APulso.Column
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Toromi.TorusSeries
noncomputable section

def third : Wave.Mode where
  k := (3,0,0)
  nz := by decide
  v := Nine.xMode.v
  real := Nine.xMode.real
  div := by simp [Nine.xMode, freq, PiLp.inner_apply, Fin.sum_univ_three]

theorem vertical (p : Wave.Mode) (hp : p.k.2.2 = 0) (hv : p.v = Nine.xMode.v)
    (a : ℝ) : Vertical (Wave.cosine p a).val := by
  constructor
  · intro k hk
    apply Wave.rows_off
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro e <;> subst k <;> simp [hp] at hk
  all_goals
    intro k
    simp only [Wave.cosine, Wave.harmonic, Wave.rows]
    split_ifs <;> simp [hv, Nine.xMode]

def profile (a b : ℝ) := addKick (Wave.cosine Nine.xMode a) (Wave.cosine third b)

theorem nonlinear (a b : ℝ) :
    bilinear (profile a b).val (profile a b).val = 0 := by
  have h := (vertical Nine.xMode rfl rfl a).add (vertical third rfl rfl b)
  exact h.bilinear_zero h.plane

theorem line (p : Wave.Mode) (a : ℝ) (hp : 0 < length p.k) (H : ℝ) :
    Arc (fun t => Wave.cosine p (a * HeatLine.decay (length p.k) t)) (fun _ => 0) 0 H := by
  have h : HeatLine (length p.k) (Wave.cosine p a) (fun x => Wave.cosine p (a*x))
      (|a| * ‖p.v‖ / length p.k) := by
    refine ⟨hp, fun x => ?_, fun x => Wave.cosine_eigen p (a*x), ?_⟩
    · rw [mul_comm a, Wave.cosine_scaled _ (x*a), Wave.cosine_scaled _ a, mul_smul]
    · rw [Wave.cosine_wiener, mul_div_cancel₀ _ hp.ne']
  exact ⟨h.forced.regular, h.forced.equation⟩

theorem profileArc (a b t : ℝ) :
    Arc (fun s => profile (a * Real.exp (-s)) (b * Real.exp (-9*s))) (fun _ => 0) 0 t := by
  have len : length third.k = 3 := by
    rw [← sq_eq_sq₀ (show 0 ≤ length third.k from norm_nonneg _) (by norm_num)]
    norm_num [third,length,vector,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    rfl
  have u := line Nine.xMode a (by rw [Nine.xLength]; norm_num) t
  have v := line third b (by rw [len]; norm_num) t
  rw [Nine.xLength] at u
  rw [len] at v
  have path : Arc (fun s => profile (a * HeatLine.decay 1 s) (b * HeatLine.decay 3 s))
      (fun _ => 0) 0 t := by
    constructor
    · simp only [profile, hilbert3_addKick]
      exact u.regular.add v.regular
    · intro s hs k
      have d := (u.equation s hs k).add (v.equation s hs k)
      rw [vectorField, nonlinear]
      simp only [profile, addKick, vectorField, Wave.cosine_bilinear, one_smul,
        PeriodicStability.laplacian, Pi.add_apply, Pi.zero_apply, add_zero, smul_add] at d ⊢
      exact d
  simpa [HeatLine.decay, show (3:ℝ)^2 = 9 by norm_num] using path

theorem coast (a b t : ℝ) (ht : 0 ≤ t) :
    t ∈ (flowPrefix (profile a b)).attained ∧
    PeriodicIVP.flow.value (profile a b) t =
      profile (a * Real.exp (-t)) (b * Real.exp (-9*t)) := by
  simpa using (profileArc a b t).identify_coast ht (fun _ _ => rfl)

theorem read_profile (a b : ℝ) (x : Point) :
    (velocity (profile a b).val 2 x).re =
      a * Real.cos (angle Nine.xMode.k x) + b * Real.cos (angle third.k x) := by
  rw [profile, Thread.read_sum, Complex.add_re, Thread.read_cosine, Thread.read_cosine]
  simp [third, Nine.xMode]

open Real

/-- The angle increases from the surface to the bed. Take the mean and
half-difference of the two equal-layer velocity averages. -/
def measure (v : State) : ℝ × ℝ :=
  let u := fun x : ℝ => (velocity v.val 2 ![x,0,0]).re
  let top := (∫ x in 0..π/4, u x) / (π/4)
  let bottom := (∫ x in π/4..π/2, u x) / (π/4)
  ((top + bottom)/2, (top - bottom)/2)

def moments (a b : ℝ) := measure (profile a b)

theorem moments_eq (a b : ℝ) :
    moments a b = (2 / π * a - 2 / (3 * π) * b,
      (√2 - 1) * (2 / π * a) + (√2 + 1) * (2 / (3 * π) * b)) := by
  have avg (l r : ℝ) :
      (∫ x in l..r, (velocity (profile a b).val 2 ![x,0,0]).re) =
        (a * sin r + b/3 * sin (3*r)) - (a * sin l + b/3 * sin (3*l)) := by
    have read (x : ℝ) : (velocity (profile a b).val 2 ![x,0,0]).re =
        a * cos x + b * cos (3*x) := by
      rw [read_profile]
      simp [angle, Nine.xMode, third, vector, Fin.sum_univ_three]
    simp_rw [read]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => a * sin x + b/3 * sin (3*x))
    · intro x _
      convert ((hasDerivAt_sin x).const_mul a).add
        (((hasDerivAt_id' x).const_mul 3).sin.const_mul (b/3)) using 1
      · rfl
      · ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  dsimp only [moments, measure]
  rw [avg, avg, show 3 * (π / 4) = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four,
    show 3 * (π / 2) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two, sin_zero]
  simp only [mul_zero, sin_zero]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

end
end APulso.Column
