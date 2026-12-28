import APulso.CentreProfile
import APulso.StillWake

/-! The effect of the left neighbour is the real part of a product.
Put the time factor of the wind on the central row. The two indices
record how many derivatives have already landed on either factor. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure APulso.Slice APulso.Brocot
open Set Filter Topology
noncomputable section

variable (p : Profile)

abbrev layer (n : ℕ) (μ : ℝ) (j : ℤ) := Chain.layer p.z 1 1 2 n μ j

def terms : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, i, j => fun t => (star (p.layer i (-1) 0 t) *
      (-Complex.I * p.layer j 0 (-1) t)).re
  | n+1, i, j => fun t => terms n (i+1) j t + terms n i (j+1) t

def order (n : ℕ) := p.terms n 0 0

theorem terms_rate (n i j : ℕ) (t : ℝ) (ht : t ∈ Ico 0 1) :
    HasDerivWithinAt (p.terms n i j) (p.terms (n+1) i j t) (Ici t) t := by
  induction n generalizing i j with
  | zero =>
    have a := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t
      (p.chain.layer_rate i (-1) 0 t ht)
    have b := (p.chain.layer_rate j 0 (-1) t ht).const_mul (-Complex.I)
    have d := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (a.mul b)
    apply d.congr_deriv
    simp only [terms,Complex.reCLM_apply,Complex.add_re,Function.comp_apply,layer]
    rfl
  | succ n ih => exact (ih (i+1) j).add (ih i (j+1))

theorem order_rate (n : ℕ) (t : ℝ) (ht : t ∈ Ico 0 1) :
    HasDerivWithinAt (p.order n) (p.order (n+1) t) (Ici t) t := p.terms_rate n 0 0 t ht

theorem order_cont (n : ℕ) : ContinuousOn (p.order n) (Ico 0 1) := by
  have c (m i j : ℕ) : ContinuousOn (p.terms m i j) (Icc 0 1) := by
    induction m generalizing i j with
    | zero =>
      exact Complex.continuous_re.comp_continuousOn
        ((Complex.conjCLE.continuous.comp_continuousOn (p.chain.layer_cont i (-1) 0)).mul
          ((p.chain.layer_cont j 0 (-1)).const_mul (-Complex.I)))
    | succ m ih => exact (ih (i+1) j).add (ih i (j+1))
  exact (c n 0 0).mono Ico_subset_Icc_self

theorem order_zero (t : ℝ) : p.order 0 t = contact (p.coast t) t (-1) := by
  simp only [order,terms,layer,Chain.layer,z,trace_eq,contact,coast,Slice.factor]
  simp only [neg_one_mul,one_pow,one_mul,zero_mul,Real.exp_zero,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_ofNat,star_mul',Complex.star_def,Complex.conj_ofReal]
  ring_nf

theorem reads_effect {t : ℝ} (ht : 0 ≤ t) :
    p.order 0 t = effect (p.coast t) (V (-1)) (p.coast t).val (V 0) :=
  (p.order_zero t).trans (p.wind ht).left.symm

theorem positive {n : ℕ} (quiet : ∀ l < n, p.order l 0 = 0) (hit : 0 < p.order n 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < contact (p.coast t) t (-1) := by
  filter_upwards [positive_ladder one_pos p.order_cont
    (fun l t ht => (p.order_rate l t ht).Ioi_of_Ici) quiet hit] with t ht
  rw [← p.order_zero]
  exact ht 0 (Nat.zero_le _)

theorem negative {n : ℕ} (quiet : ∀ l < n, p.order l 0 = 0) (hit : p.order n 0 < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), contact (p.coast t) t (-1) < 0 := by
  let f := fun l t => -p.order l t
  have h := positive_ladder (g := f) one_pos (fun l => (p.order_cont l).neg)
    (fun l t ht => (p.order_rate l t ht).neg.Ioi_of_Ici)
    (fun l hl => neg_eq_zero.mpr (quiet l hl)) (neg_pos.mpr hit)
  filter_upwards [h] with t ht
  rw [← p.order_zero]
  exact neg_pos.mp (ht 0 (Nat.zero_le _))

end
end APulso.Interference.Cosine.Profile
