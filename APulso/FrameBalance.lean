import APulso.FrameGlobal
import APulso.FrameCovariance

/-! Separate the spatial mean from the mean-free Fourier equations.
The pressure here is only the affine part on the periodic cover.
The projected vector field already accounts for the periodic pressure. -/

namespace APulso.Frame
open Toromi Toromi.Sobolev Toromi.TorusSeries Toromi.GlobalControl
open Toromi.Lifetime Toromi.SuccessorProcedure Toromi.PeriodicStability
open Set Filter MeasureTheory
noncomputable section

/-- The mean has its own momentum balance. The fluctuations feel
transport by that mean as well as their own nonlinear interaction. -/
structure LabMotion (v : ℝ → State) (m : ℝ → Point) (p : ℝ → Point → ℝ)
    (g : ℝ → State) (h : ℝ → Point) : Prop where
  regular : ∀ T : ℝ, 0 ≤ T → ContinuousOn (fun t => hilbert3 (v t)) (Icc 0 T)
  balance : ∀ t : ℝ, 0 ≤ t → ∀ (x : Point) (j : Fin 3),
    HasDerivWithinAt (fun s => m s j)
      (h t j - deriv (fun r => p t (line x j r)) 0) (Ici t) t
  rows : ∀ t : ℝ, 0 ≤ t → ∀ k : Lattice,
    HasDerivWithinAt (fun s => (v s).val k)
      (vectorField 1 (v t).val k + (g t).val k -
        (Complex.I * (rate (m t) k : ℂ)) • (v t).val k) (Ici t) t

def drift (e : Point) (L t : ℝ) : Point := (2*L*t) • e

def affinePressure (e : Point) (L : ℝ) (h : ℝ → Point) (t : ℝ) (x : Point) : ℝ :=
  ∑ j, (h t j - 2*L*e j) * x j

theorem balance (e : Point) (L : ℝ) (h : ℝ → Point) (t : ℝ) (x : Point) (j : Fin 3) :
    HasDerivWithinAt (fun s => drift e L s j)
      (h t j - deriv (fun r => affinePressure e L h t (line x j r)) 0) (Ici t) t := by
  have eq : (fun r => affinePressure e L h t (line x j r)) =
      fun r => affinePressure e L h t x + (h t j - 2*L*e j) * r := by
    funext r
    simp [affinePressure, line, mul_add, Finset.sum_add_distrib, mul_ite]
  rw [eq, (((hasDerivAt_id' (0:ℝ)).const_mul _).const_add _).deriv]
  simpa [drift] using (((hasDerivAt_id' t).const_mul (2*L)).mul_const (e j)).hasDerivWithinAt
    (s := Ici t)

private theorem back_phase (e : Point) (L t : ℝ) (k : Lattice) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (-L * s^2 * rate e k : ℝ)))
      (-(Complex.I * (rate (drift e L t) k : ℂ)) *
        Complex.exp (Complex.I * (-L * t^2 * rate e k : ℝ))) t := by
  apply (((((hasDerivAt_pow 2 t).const_mul (-L)).mul_const (rate e k)).ofReal_comp.const_mul
    Complex.I).cexp).congr_deriv
  have eq : rate (drift e L t) k = 2*L*t * rate e k := by
    simp only [rate, drift, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [eq]
  push_cast
  ring

/-- Return to the original force pattern. The derivative of the inverse
translation is exactly transport by the spatial mean. -/
theorem laboratory (e : Point) (L : ℝ) {g u : ℝ → State}
    (run : GlobalArc u (fun s => (moving e L g s).val)) (h : ℝ → Point) :
    LabMotion (moving e (-L) u) (drift e L) (affinePressure e L h) g h := by
  refine ⟨fun T hT => moving_continuous3 e (-L) (run T hT).regular,
    fun t _ => balance e L h t, ?_⟩
  intro t ht k
  have eq := (run (t+1) (by linarith)).equation t ⟨ht,by linarith⟩ k
  simp_rw [moving_mode] at eq
  simp_rw [moving_field, moving_mode]
  apply ((back_phase e L t k).hasDerivWithinAt.smul eq).congr_deriv
  rw [smul_add, smul_smul, ← Complex.exp_add,
    show Complex.I * ((-L * t^2 * rate e k : ℝ) : ℂ) +
      Complex.I * ((L * t^2 * rate e k : ℝ) : ℂ) = 0 by push_cast; ring,
    Complex.exp_zero, one_smul]
  simp only [neg_mul, neg_smul, mul_smul, sub_eq_add_neg]

/-- The laboratory measurement uses only the fluctuation. -/
theorem moving_weight (e : Point) (L : ℝ) (u : ℝ → State) (s t : ℝ) :
    arcWeight (moving e L u) s t = arcWeight u s t := by
  have same (r : ℝ) : wiener (moving e L u r).val = wiener (u r).val := by
    apply tsum_congr
    intro k
    rw [moving_mode, norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simp only [arcWeight, same]

theorem global_lab (e : Point) (hne : ∀ k : Lattice, k ≠ 0 → rate e k ≠ 0)
    {g : ℝ → State} (cg : ContinuousOn (fun x => hilbert5 (g x)) (Ici 0))
    (fin : IntegrableOn (fun r => minusOne (g r).val) (Ici 0))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ a : State, η ≤ observable a →
      ∃ v : ℝ → State, v 0 = a ∧ drift e L 0 = 0 ∧
        (∀ t : ℝ, 0 ≤ t → η/2 ≤ arcWeight v 0 t) ∧
        ∀ h : ℝ → Point, LabMotion v (drift e L) (affinePressure e L h) g h := by
  filter_upwards [global_above e hne cg fin η hη] with L ok
  intro a high
  obtain ⟨u,init,run,low⟩ := ok a high
  refine ⟨moving e (-L) u, ?_, by simp [drift], ?_, laboratory e L run⟩
  · apply Subtype.ext
    funext k
    simp [moving_mode,init]
  intro t ht
  rw [moving_weight]
  exact (show η/2 ≤ observable a - η/2 by linarith only [high]).trans
    ((low t ht).trans (mul_le_of_le_one_right (arcWeight_pos _ _ _).le (G_le_one _)))

end
end APulso.Frame
