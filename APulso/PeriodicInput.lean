import APulso.PeriodicSynthesis
import APulso.PhysicalRows
import Toromi.TorusCalculus

/-! Encode one physical time slice. Smooth periodic components supply
summable Fourier coefficients at every spatial order. Reality enforces
conjugate symmetry. The divergence constraint and the mean constraint
are separate, so the unprojected force can also use this encoding. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.TorusSeries Toromi.PeriodicStability
open Toromi.SuccessorProcedure Set
open scoped ContDiff InnerProductSpace

theorem Rows.profile_summable {I : Set ℝ} {n : ℕ} {a : ℝ → Coeffs} {t : ℝ}
    (h : Rows I n a) (ht : t ∈ I) (m : ℕ) : Summable (profile m (a t)) := by
  obtain ⟨b,sb,cap⟩ := h.rapid.majorant m
  exact Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) (cap t ht) sb

theorem regular_of_profile {a : Coeffs} {m : ℕ} (summ : Summable (profile m a)) :
    regular m a := by
  have nn (k : Lattice) : 0 ≤ profile m a k :=
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  have h := (summ.mul_of_nonneg summ nn nn).comp_injective
    (i := fun p => (p,p)) (fun _ _ e => congrArg Prod.fst e)
  simpa only [regular,sq,Function.comp_def] using h

theorem Rows.regular {I : Set ℝ} {n : ℕ} {a : ℝ → Coeffs} {t : ℝ}
    (h : Rows I n a) (ht : t ∈ I) (m : ℕ) : regular m (a t) :=
  regular_of_profile (h.profile_summable ht m)

/-- A real-valued absolutely convergent series fixes its coefficient
at each opposite key by conjugation. -/
theorem conjugate_of_real_series {a : Lattice → ℂ} (summ : Summable (fun k => ‖a k‖))
    (real : ∀ x, (series a x).im = 0) (k : Lattice) : a (-k) = star (a k) := by
  let b (l : Lattice) := star (a (-l))
  have sb : Summable (fun l => ‖b l‖) := by
    simpa only [b,norm_star,Function.comp_def,Equiv.neg_apply] using
      (Equiv.neg Lattice).summable_iff.mpr summ
  have eq : series b = series a := by
    funext x
    have re : star (series a x) = series a x := by
      apply Complex.ext
      · rfl
      change -(series a x).im = (series a x).im
      rw [real x,neg_zero]
    refine Eq.trans ?_ re
    rw [series,series,tsum_star,← (Equiv.neg Lattice).tsum_eq]
    apply tsum_congr
    intro p
    simp [b,character_neg,star_mul,mul_comm]
  have read := TorusExtraction.extract b sb (-k)
  rw [eq,TorusExtraction.extract a summ] at read
  simpa only [b,neg_neg] using read

/-- Synthesize a raw real vector field before imposing the state constraints. -/
theorem periodic_coefficients {F : Fin 3 → Point → ℂ}
    (smooth : ∀ j, ContDiff ℝ ∞ (F j))
    (period : ∀ j x i, F j (line x i (2 * Real.pi)) = F j x)
    (real : ∀ j x, (F j x).im = 0) :
    ∃ a : Coeffs, velocity a = F ∧ (∀ k, a (-k) = conjVec (a k)) ∧
      ∀ m, Summable (profile m a) := by
  choose c summ synth using fun j => periodic_synthesis (smooth j) (period j)
  let a : Coeffs := fun k => WithLp.toLp 2 (fun j => c j k)
  refine ⟨a,funext synth,?_,?_⟩
  · intro k
    ext j
    exact conjugate_of_real_series (summ j) (by rw [synth j]; exact real j) k
  have rows : Rows (Icc 0 1) 0 (fun _ => a) := by
    apply Rows.of_components
    intro j
    apply smooth_coefficients zero_lt_one (fun _ _ => summ j) _ 0
    rw [synth j]
    exact ((smooth j).comp contDiff_snd).contDiffOn
  exact rows.profile_summable (left_mem_Icc.mpr zero_le_one)

/-- Divergence fixes transversality, including when the mean is nonzero. -/
theorem solenoidal_of_divergence {a : Coeffs} (summ : ∀ m, Summable (profile m a))
    (div : ∀ x, ∑ i, dx i (velocity a i) x = 0) (k : Lattice) :
    inner ℂ (freq k) (a k) = 0 := by
  let d (i : Fin 3) (l : Lattice) := symbol i l * a l i
  have sd (i) : Summable (fun l => ‖d i l‖) := first a i i (summ 1)
  have full : Summable (fun l => ‖∑ i, d i l‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
      (summable_sum fun i _ => sd i)
  have eq (x : Point) : series (fun l => ∑ i, d i l) x = 0 := by
    rw [TorusCalculus.series_sum d sd]
    simpa only [velocity_partial a _ _ (summ 0) (summ 1),d] using div x
  have zero : ∑ i, d i k = 0 := by
    rw [← TorusExtraction.extract _ full k]
    simp [eq,Interpretation.fourierCoeff,Interpretation.mean1]
  have id : ∑ i, d i k = Complex.I * inner ℂ (freq k) (a k) := by
    simp [d,symbol,freq,vector,Fin.sum_univ_three,PiLp.inner_apply,RCLike.inner_apply]
    ring
  exact (mul_eq_zero.mp (id.symm.trans zero)).resolve_left Complex.I_ne_zero

/-- Encode a physical velocity using the normalized mean on the period cube. -/
theorem periodic_state {F : Fin 3 → Point → ℂ}
    (smooth : ∀ j, ContDiff ℝ ∞ (F j))
    (period : ∀ j x i, F j (line x i (2 * Real.pi)) = F j x)
    (real : ∀ j x, (F j x).im = 0)
    (mean : ∀ j, Interpretation.fourierCoeff (fun x y z => F j (TorusExtraction.point x y z))
      (EndpointConversion.wave 0) = 0)
    (div : ∀ x, ∑ i, dx i (F i) x = 0) :
    ∃ v : State, velocity v.val = F := by
  obtain ⟨a,eq,conj,summ⟩ := periodic_coefficients smooth period real
  have zero : a 0 = 0 := by
    ext j
    rw [← TorusExtraction.extract_velocity a (summ 0),eq]
    exact mean j
  have sol := solenoidal_of_divergence summ (by rw [eq]; exact div)
  exact ⟨⟨a,⟨zero,conj,sol⟩,regular_of_profile (summ 5)⟩,eq⟩

end APulso
