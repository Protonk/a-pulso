import APulso.ComplexCoast
import APulso.ContactSeries
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Extend the real effect of the left neighbour. Reflection across
the real time axis gives the conjugate trace without sacrificing
complex differentiability. A second reflection takes the real part. -/

namespace APulso.Interference.Cosine.ComplexCoast
open APulso.Slice Complex Set
open scoped ComplexConjugate
noncomputable section

private def reflect (f : ℂ → ℂ) (s : ℂ) := conj (f (conj s))

private theorem reflect_holo {f : ℂ → ℂ} (h : DiffContOnCl ℂ f {s | 0 < s.re}) :
    DiffContOnCl ℂ (reflect f) {s | 0 < s.re} := by
  constructor
  · intro s hs
    have d := h.differentiableOn.differentiableAt
      ((isOpen_lt continuous_const continuous_re).mem_nhds
        (show conj s ∈ {z : ℂ | 0 < z.re} from hs))
    have e : DifferentiableAt ℂ (reflect f) (conj (conj s)) := d.conj_conj
    rw [conj_conj] at e
    exact e.differentiableWithinAt
  · have c := h.continuousOn
    rw [closure_setOfPred_lt_re] at c ⊢
    exact continuous_conj.comp_continuousOn (c.comp continuous_conj.continuousOn
      (fun _ h => h))

private def product (c : ℤ → ℂ) (s : ℂ) :=
  reflect (row c 0) s * (gust s * row c (-1) s)

def signal (c : ℤ → ℂ) (s : ℂ) := (product c s + reflect (product c) s) / 2

theorem signal_real (c : ℤ → ℂ) (t : ℝ) :
    signal c t = (Contact.order (fun j (r : ℝ) => row c j r) 0 t : ℂ) := by
  rw [signal,reflect,conj_ofReal,← re_eq_add_conj]
  simp only [product,reflect,conj_ofReal,gust,Contact.order,Contact.terms,Contact.layer,Chain.layer,
    zero_mul,Real.exp_zero,ofReal_one,one_mul,neg_one_mul,ofReal_exp,ofReal_neg,star_def,
    map_mul,← exp_conj,map_neg]
  ring_nf

variable {c : ℤ → ℂ} {M : ℝ} (cap : ∀ j, ‖c j‖ ≤ M)
include cap

theorem signal_holo : DiffContOnCl ℂ (signal c) {s | 0 < s.re} := by
  have a := reflect_holo (holo cap 0)
  have b := holo cap (-1)
  have p : DiffContOnCl ℂ (product c) {s | 0 < s.re} := by
    have g : Differentiable ℂ gust := by unfold gust; fun_prop
    exact ⟨a.differentiableOn.mul (g.differentiableOn.mul b.differentiableOn),
      a.continuousOn.mul (g.continuous.continuousOn.mul b.continuousOn)⟩
  have h := p.add (reflect_holo p)
  exact ⟨h.differentiableOn.div_const _,h.continuousOn.div_const _⟩

theorem signal_bound {s : ℂ} (hs : 0 ≤ s.re) :
    ‖signal c s‖ ≤ (M * Real.exp (2*‖s‖))^2 := by
  have p (z : ℂ) (hz : 0 ≤ z.re) : ‖product c z‖ ≤ (M * Real.exp (2*‖z‖))^2 := by
    have a := bound cap 0 (s := conj z) hz
    rw [norm_conj] at a
    have g : ‖gust z‖ ≤ 1 := by simpa [gust,norm_mul,norm_exp] using hz
    rw [product,reflect,norm_mul,norm_mul,norm_conj,sq]
    exact mul_le_mul a ((mul_le_of_le_one_left (norm_nonneg _) g).trans (bound cap _ hz))
      (by positivity) ((norm_nonneg _).trans a)
  have b := p (conj s) hs
  rw [norm_conj] at b
  rw [signal,norm_div,norm_ofNat,div_le_iff₀ (by norm_num),mul_two]
  apply (norm_add_le ..).trans
  rw [reflect,norm_conj]
  exact add_le_add (p s hs) b

end
end APulso.Interference.Cosine.ComplexCoast
