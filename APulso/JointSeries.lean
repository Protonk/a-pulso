import APulso.Rapid
import APulso.ClosedSeries
import Toromi.TorusSeries
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Joint derivatives of the Fourier series on a closed time slab.
After one directional derivative the series has the same form, with
a differentiated amplitude and a linear frequency multiplier. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.TorusSeries Set
open scoped ContDiff
noncomputable section

private abbrev X := ℝ × Point
private abbrev Modes := ℝ → Lattice → ℂ

private def phase (k : Lattice) : X →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp
    ((∑ j, (vector k j) • (ContinuousLinearMap.proj j : Point →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ Point))

private theorem phase_apply (k : Lattice) (x : X) :
    phase k x = Complex.I * (angle k x.2 : ℂ) := by simp [phase, angle]

private theorem phase_bound (k : Lattice) (x : X) :
    ‖phase k x‖ ≤ 3 * ‖x‖ * length k := by
  rw [phase_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, angle]
  have pos : 0 ≤ length k := norm_nonneg _
  calc _ ≤ ∑ j, ‖vector k j * x.2 j‖ := norm_sum_le ..
       _ ≤ ∑ _j : Fin 3, length k * ‖x‖ := by
         apply Finset.sum_le_sum
         intro j _
         rw [norm_mul]
         exact mul_le_mul (PiLp.norm_apply_le (vector k) j)
           ((norm_le_pi_norm x.2 j).trans (norm_snd_le x)) (norm_nonneg _) pos
       _ = _ := by simp; ring

private def timeForm : X →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ Point)

private def mode (a : Modes) (k : Lattice) (x : X) :=
  character k x.2 * a x.1 k

private def changeMode (a b : Modes) (k : Lattice) (x : X) : X →L[ℝ] ℂ :=
  character k x.2 • (b x.1 k • timeForm + a x.1 k • phase k)

variable {s H : ℝ} {a b : Modes}
private abbrev slab (s H : ℝ) := Icc s H ×ˢ (univ : Set Point)

private theorem mode_deriv
    (d : ∀ t ∈ Icc s H, ∀ k, HasDerivWithinAt (fun r => a r k) (b t k) (Icc s H) t)
    (k : Lattice) (x : X) (hx : x ∈ slab s H) :
    HasFDerivWithinAt (mode a k) (changeMode a b k x) (slab s H) x := by
  have dv := (d _ hx.1 k).hasFDerivWithinAt.comp (s := slab s H) x
    (hasFDerivAt_fst.hasFDerivWithinAt) mapsTo_fst_prod
  have de := ((phase k).hasFDerivAt (x := x)).cexp
  have e : (fun y : X => Complex.exp (phase k y)) = (fun y => character k y.2) := by
    ext y
    simp [phase_apply, character]
  rw [e] at de
  apply (de.hasFDerivWithinAt.mul dv).congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  simp [timeForm, changeMode, Complex.real_smul, character, phase_apply]
  ring

private theorem mode_bound (ha : Rapid (Icc s H) a) :
    ∃ m : Lattice → ℝ, Summable m ∧ ∀ k, ∀ x ∈ slab s H, ‖mode a k x‖ ≤ m k := by
  obtain ⟨m,sm,le⟩ := ha.majorant 0
  refine ⟨m, sm, fun k x hx => ?_⟩
  simpa [mode, norm_mul, TorusSeries.unit] using le _ hx.1 k

private theorem change_bound (ha : Rapid (Icc s H) a) (hb : Rapid (Icc s H) b) :
    ∃ m : Lattice → ℝ, Summable m ∧ ∀ k, ∀ x ∈ slab s H, ‖changeMode a b k x‖ ≤ m k := by
  obtain ⟨A,sa,ba⟩ := ha.majorant 1
  obtain ⟨B,sb,bb⟩ := hb.majorant 0
  refine ⟨_, sb.add (sa.mul_left 3), fun k x hx => ?_⟩
  have ea : length k * ‖a x.1 k‖ ≤ A k := by simpa using ba _ hx.1 k
  have eb : ‖b x.1 k‖ ≤ B k := by simpa using bb _ hx.1 k
  have na := (mul_nonneg (show 0 ≤ length k from norm_nonneg _) (norm_nonneg _)).trans ea
  have nb := (norm_nonneg _).trans eb
  apply ContinuousLinearMap.opNorm_le_bound _ (by exact add_nonneg nb (by positivity))
  intro y
  simp only [changeMode, smul_apply, add_apply,
    norm_smul, TorusSeries.unit, one_mul]
  apply (norm_add_le ..).trans
  rw [add_mul, norm_smul, norm_smul]
  apply add_le_add
  · simpa [timeForm] using mul_le_mul eb (norm_fst_le y) (norm_nonneg _) nb
  refine (mul_le_mul_of_nonneg_left (phase_bound k y) (norm_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ea (by norm_num : (0:ℝ) ≤ 3)) (norm_nonneg y))
  exact le_of_eq (by ring)

private def direction (a b : Modes) (y : X) : Modes :=
  fun t k => timeForm y * b t k + phase k y * a t k

private theorem direction_rows {n : ℕ} (ha : Rows (Icc s H) n a)
    (hb : Rows (Icc s H) n b) (y : X) : Rows (Icc s H) n (direction a b y) := by
  have dt := hb.map (fun _ => timeForm y • ContinuousLinearMap.id ℝ ℂ)
    0 ‖timeForm y‖ (norm_nonneg _) (by
      intro k z
      simp)
  have dx := ha.map (fun k => phase k y • ContinuousLinearMap.id ℝ ℂ)
    1 (3 * ‖y‖) (by positivity) (by
      intro k z
      change ‖phase k y * z‖ ≤ _
      rw [norm_mul, pow_one, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (phase_bound k y) (norm_nonneg _))
  exact dt.add dx

private theorem series_deriv (ha : Rapid (Icc s H) a) (hb : Rapid (Icc s H) b)
    (d : ∀ t ∈ Icc s H, ∀ k, HasDerivWithinAt (fun r => a r k) (b t k) (Icc s H) t)
    {x : X} (hx : x ∈ slab s H) :
    ∃ L : X →L[ℝ] ℂ, HasFDerivWithinAt (fun z : X => series (a z.1) z.2) L (slab s H) x ∧
      ∀ y, L y = series (direction a b y x.1) x.2 := by
  obtain ⟨m,sm,hm⟩ := mode_bound ha
  obtain ⟨B,sb,bd⟩ := change_bound ha hb
  refine ⟨_, closed_hasFDeriv_tsum ((convex_Icc s H).prod (convex_univ : Convex ℝ (univ : Set Point)))
    sb (mode_deriv d) bd (fun y hy => .of_norm_bounded sm (fun k => hm k y hy)) hx, ?_⟩
  intro y
  have summ : Summable (fun k => changeMode a b k x) :=
    .of_norm_bounded sb (fun k => bd k x hx)
  refine ((ContinuousLinearMap.apply ℝ ℂ y).map_tsum summ).trans (tsum_congr fun k => ?_)
  change changeMode a b k x y = character k x.2 * direction a b y x.1 k
  simp [changeMode, direction, mul_comm, mul_add]

/-- The derivatives are joint in time and all three space coordinates,
relative to the closed slab. Each directional derivative of the sum
is itself the sum for a family with one fewer time order available. -/
theorem Rows.joint {n : ℕ} {u : ℝ → Lattice → ℂ}
    (h : Rows (Icc s H) n u) (st : s < H) :
    ContDiffOn ℝ n (fun x : ℝ × Point => series (u x.1) x.2) (Icc s H ×ˢ univ) := by
  induction n generalizing u with
  | zero =>
    obtain ⟨m,sm,hm⟩ := mode_bound h.rapid
    rw [Nat.cast_zero, contDiffOn_zero]
    apply continuousOn_tsum (f := mode u) _ sm hm
    intro k
    have c : Continuous (fun x : X => character k x.2) := by
      simpa only [phase_apply, character] using (phase k).continuous.cexp
    exact c.continuousOn.mul ((h.cont k).comp continuousOn_fst mapsTo_fst_prod)
  | succ n ih =>
    have lower := h.lower
    obtain ⟨ru,v,hv,d⟩ := h
    have deriv := fun x (hx : x ∈ slab s H) => series_deriv ru hv.rapid d hx
    rw [Nat.cast_succ]
    apply contDiffOn_succ_of_fderiv_apply
    · intro x hx
      obtain ⟨_,D,_⟩ := deriv x hx
      exact D.differentiableWithinAt
    · simp
    intro y
    apply (ih (direction_rows lower hv y)).congr
    intro x hx
    obtain ⟨L,D,E⟩ := deriv x hx
    rw [D.fderivWithin (((uniqueDiffOn_Icc st).prod uniqueDiffOn_univ) x hx)]
    exact E y

end
end APulso
