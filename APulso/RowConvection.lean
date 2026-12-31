import APulso.ArcOrders
import APulso.Rapid
import APulso.ClosedSeries
import Toromi.TorusPressure

/-! Differentiate the full convection sum on a closed interval. Each polynomial
weight on the output can be charged to one input. The first input supplies the
summable bound in the key of summation, the second pays for the gradient. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Set
open scoped InnerProductSpace
noncomputable section

private theorem term_size (a b : Coeffs) (k p : Lattice) :
    ‖advectTerm a b k p‖ ≤ ‖a p‖ * (length (k-p) * ‖b (k-p)‖) := by
  have fq (q : Lattice) : ‖freq q‖ = length q := by
    simp [length, EuclideanSpace.norm_eq, vector, freq, Fin.sum_univ_three,
      Complex.norm_intCast]
  have h := norm_inner_le_norm (𝕜 := ℂ) (freq (k-p)) (a p)
  rw [fq] at h
  simp only [advectTerm, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring)

variable {I : Set ℝ} {u v : ℝ → Coeffs}

theorem Rapid.advect_majorant (h : Rapid I u) (g : Rapid I v) (n : ℕ) :
    ∃ b : Lattice → ℝ, Summable b ∧
      ∀ t ∈ I, ∀ k p, length k ^ n * ‖advectTerm (u t) (v t) k p‖ ≤ b p := by
  obtain ⟨a,sa,ha⟩ := h.majorant n
  obtain ⟨b,sb,hb⟩ := h.majorant 0
  obtain ⟨C,hC⟩ := g 1
  obtain ⟨D,hD⟩ := g (n+1)
  simp only [pow_zero, one_mul] at hb
  simp only [pow_one] at hC
  refine ⟨_, ((sa.mul_right C).add (sb.mul_right D)).mul_left (2 ^ n), ?_⟩
  intro t ht k p
  have hp : 0 ≤ length p := norm_nonneg _
  have hq : 0 ≤ length (k-p) := norm_nonneg _
  calc
    _ ≤ (2 ^ n * (length p ^ n + length (k-p) ^ n)) *
          (‖u t p‖ * (length (k-p) * ‖v t (k-p)‖)) :=
      mul_le_mul (split_power n k p) (term_size _ _ _ _) (norm_nonneg _) (by positivity)
    _ = 2 ^ n * ((length p ^ n * ‖u t p‖) * (length (k-p) * ‖v t (k-p)‖)
          + ‖u t p‖ * (length (k-p) ^ (n+1) * ‖v t (k-p)‖)) := by rw [pow_succ]; ring
    _ ≤ 2 ^ n * (a p * C + b p * D) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add
        (mul_le_mul (ha t ht p) (hC t ht _) (by positivity) ((by positivity : 0 ≤
          length p ^ n * ‖u t p‖).trans (ha t ht p)))
        (mul_le_mul (hb t ht p) (hD t ht _) (by positivity) ((norm_nonneg _).trans (hb t ht p)))

private theorem unweighted (h : Rapid I u) (g : Rapid I v) :
    ∃ b : Lattice → ℝ, Summable b ∧
      ∀ t ∈ I, ∀ k p, ‖advectTerm (u t) (v t) k p‖ ≤ b p := by
  simpa only [pow_zero, one_mul] using h.advect_majorant g 0

private theorem absolute (h : Rapid I u) (g : Rapid I v) {t : ℝ} (ht : t ∈ I) (k : Lattice) :
    Summable (fun p => ‖advectTerm (u t) (v t) k p‖) := by
  obtain ⟨_,sb,hb⟩ := unweighted h g
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb t ht k) sb

theorem Rapid.raw (h : Rapid I u) (g : Rapid I v) :
    Rapid I (fun t k => ∑' p, advectTerm (u t) (v t) k p) := by
  intro n
  obtain ⟨b,sb,hb⟩ := h.advect_majorant g n
  refine ⟨∑' p, b p, fun t ht k => ?_⟩
  have sm := absolute h g ht k
  calc
    _ ≤ length k ^ n * (∑' p, ‖advectTerm (u t) (v t) k p‖) :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm sm) (pow_nonneg (norm_nonneg _) n)
    _ ≤ ∑' p, b p := by
      rw [← tsum_mul_left]
      exact (sm.mul_left _).tsum_le_tsum (hb t ht k) sb

private def transport (q : Lattice) : CVec →L[ℝ] CVec →L[ℝ] CVec :=
  ((-Complex.I • innerSL ℂ (freq q)).restrictScalars ℝ).smulRight
    ((ContinuousLinearMap.id ℂ CVec).restrictScalars ℝ)

/-- The convolution before projection preserves every available time derivative
with rapid decay uniform through both endpoints. -/
theorem Rows.raw {s H : ℝ} {n : ℕ}
    (h : Rows (Icc s H) n u) (g : Rows (Icc s H) n v) :
    Rows (Icc s H) n (fun t k => ∑' p, advectTerm (u t) (v t) k p) := by
  induction n generalizing u v with
  | zero =>
    refine ⟨h.rapid.raw g.rapid, fun k => ?_⟩
    obtain ⟨b,sb,hb⟩ := unweighted h.rapid g.rapid
    apply continuousOn_tsum (f := fun p t => advectTerm (u t) (v t) k p) _ sb
      (fun p t ht => hb t ht k p)
    intro p
    exact ((transport (k-p)).continuous.comp_continuousOn (h.cont p)).clm_apply (g.cont (k-p))
  | succ n ih =>
    have hu := h.lower
    have gv := g.lower
    obtain ⟨ru,x,hx,dx⟩ := h
    obtain ⟨rv,y,hy,dy⟩ := g
    refine ⟨ru.raw rv, _, (ih hu hy).add (ih hx gv), fun t ht k => ?_⟩
    obtain ⟨a,sa,ha⟩ := unweighted ru hy.rapid
    obtain ⟨b,sb,hb⟩ := unweighted hx.rapid rv
    change HasDerivWithinAt _
      ((∑' p, advectTerm (u t) (y t) k p) + (∑' p, advectTerm (x t) (v t) k p)) _ _
    rw [← (absolute ru hy.rapid ht k).of_norm.tsum_add (absolute hx.rapid rv ht k).of_norm]
    refine closed_hasDeriv_tsum
      (f := fun p r => advectTerm (u r) (v r) k p)
      (g := fun p r => advectTerm (u r) (y r) k p + advectTerm (x r) (v r) k p)
      (sa.add sb) ?_ ?_ (fun r hr => (absolute ru rv hr k).of_norm) ht
    · intro p r hr
      exact (transport (k-p)).hasDerivWithinAt_of_bilinear (dx r hr p) (dy r hr (k-p))
    · intro p r hr
      exact (norm_add_le _ _).trans (add_le_add (ha r hr k p) (hb r hr k p))

end
end APulso
