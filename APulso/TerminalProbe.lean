import APulso.Arc

/-! Limits of Fourier coefficients and of the squared norm give the
limit of every squared distance in the unweighted Hilbert space.
This step uses no equation of motion. -/

namespace APulso.TerminalMass
open Toromi Toromi.Sobolev Toromi.PeriodicStability Filter
open scoped InnerProductSpace Topology
noncomputable section

def mass (a : Coeffs) : ℝ := ∑' k, ‖a k‖ ^ 2

def tail (a : Coeffs) (F : Finset Lattice) : ℝ := ∑' k : {k // k ∉ F}, ‖a k‖ ^ 2

theorem squares (v : Hilbert) : HasSum (fun k => ‖v k‖ ^ 2) (‖v‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) v

theorem tail_eq (v : Hilbert) (F : Finset Lattice) :
    tail v F = ‖v‖ ^ 2 - ∑ k ∈ F, ‖v k‖ ^ 2 := by
  rw [eq_sub_iff_add_eq, add_comm, ← (squares v).tsum_eq]
  exact (squares v).summable.sum_add_tsum_subtype_compl F

variable {α : Type*} {l : Filter α} {x : α → Hilbert} {a : Coeffs} {E : ℝ}

theorem finite_limit (rows : ∀ k, Tendsto (fun t => x t k) l (𝓝 (a k)))
    (F : Finset Lattice) :
    Tendsto (fun t => ∑ k ∈ F, ‖x t k‖ ^ 2) l (𝓝 (∑ k ∈ F, ‖a k‖ ^ 2)) :=
  tendsto_finsetSum F fun k _ => (rows k).norm.pow 2

theorem finite_le [l.NeBot] (rows : ∀ k, Tendsto (fun t => x t k) l (𝓝 (a k)))
    (total : Tendsto (fun t => ‖x t‖ ^ 2) l (𝓝 E)) (F : Finset Lattice) :
    ∑ k ∈ F, ‖a k‖ ^ 2 ≤ E := by
  apply le_of_tendsto_of_tendsto' (finite_limit rows F) total
  intro t
  rw [← (squares (x t)).tsum_eq]
  exact (squares (x t)).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem mem [l.NeBot] (rows : ∀ k, Tendsto (fun t => x t k) l (𝓝 (a k)))
    (total : Tendsto (fun t => ‖x t‖ ^ 2) l (𝓝 E)) : Memℓp a 2 := by
  apply memℓp_gen' (C := E)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using finite_le rows total

theorem mass_le [l.NeBot] (rows : ∀ k, Tendsto (fun t => x t k) l (𝓝 (a k)))
    (total : Tendsto (fun t => ‖x t‖ ^ 2) l (𝓝 E)) : mass a ≤ E :=
  Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (finite_le rows total)

theorem outside (rows : ∀ k, Tendsto (fun t => x t k) l (𝓝 (a k)))
    (total : Tendsto (fun t => ‖x t‖ ^ 2) l (𝓝 E)) (F : Finset Lattice) :
    Tendsto (fun t => tail (x t) F) l (𝓝 (E - ∑ k ∈ F, ‖a k‖ ^ 2)) := by
  simp_rw [tail_eq]
  exact total.sub (finite_limit rows F)

variable {v : Hilbert}

/-- Approximate the fixed test by a finite sum of rows. Boundedness
of the moving vector controls the discarded part of the test. -/
theorem weak_of_rows (rows : ∀ k, Tendsto (fun t => x t k) l (𝓝 (v k)))
    (bound : ∃ C, ∀ᶠ t in l, ‖x t‖ ≤ C) (w : Hilbert) :
    Tendsto (fun t => inner ℂ (x t) w) l (𝓝 (inner ℂ v w)) := by
  obtain ⟨C,hC⟩ := bound
  let z (F : Finset Lattice) : Hilbert := ∑ k ∈ F, lp.single 2 k (w k)
  have hz : Tendsto z atTop (𝓝 w) := lp.hasSum_single ENNReal.ofNat_ne_top w
  have small : Tendsto (fun F => (C + ‖v‖) * ‖w - z F‖) atTop (𝓝 0) := by
    simpa using ((hz.const_sub w).norm.const_mul (C + ‖v‖))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨F,hF⟩ := (small.eventually (gt_mem_nhds (half_pos hε))).exists
  have hzF : Tendsto (fun t => inner ℂ (x t) (z F)) l (𝓝 (inner ℂ v (z F))) := by
    simp only [z, inner_sum, lp.inner_single_right]
    exact tendsto_finsetSum F (fun k _ => (rows k).inner tendsto_const_nhds)
  filter_upwards [hC, Metric.tendsto_nhds.mp hzF _ (half_pos hε)] with t ht h
  rw [dist_eq_norm, ← inner_sub_left] at h ⊢
  have d := (norm_sub_le (x t) v).trans (add_le_add_left ht ‖v‖)
  have err := (norm_inner_le_norm (𝕜 := ℂ) (x t - v) (w - z F)).trans_lt
    ((mul_le_mul_of_nonneg_right d (norm_nonneg _)).trans_lt hF)
  rw [inner_sub_right] at err
  exact (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add err h).trans_eq (add_halves ε))

/-- The discrepancy in the squared norm is the same for every fixed
test vector, including the vector of settled coefficients. -/
theorem distance_of_rows (rows : ∀ k, Tendsto (fun t => x t k) l (𝓝 (v k)))
    (total : Tendsto (fun t => ‖x t‖ ^ 2) l (𝓝 E)) (w : Hilbert) :
    Tendsto (fun t => ‖x t - w‖ ^ 2) l (𝓝 (E - ‖v‖ ^ 2 + ‖v - w‖ ^ 2)) := by
  have ht : Tendsto (fun t => ‖x t‖) l (𝓝 (Real.sqrt E)) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using total.sqrt
  have weak := weak_of_rows rows ht.isBoundedUnder_le w
  have re := Complex.continuous_re.continuousAt.tendsto.comp weak
  simp only [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
  rw [show E - ‖v‖ ^ 2 + (‖v‖ ^ 2 - 2 * (inner ℂ v w).re + ‖w‖ ^ 2) =
    E - 2 * (inner ℂ v w).re + ‖w‖ ^ 2 by ring]
  exact (total.sub (re.const_mul 2)).add_const _

end
end APulso.TerminalMass
