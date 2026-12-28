import APulso.CentreTrace
import APulso.StillWake

/-! The effect of the left neighbour is the real part of a product.
Put the time factor of the wind on the central row. The two indices
record how many derivatives have already landed on either factor. -/

namespace APulso.Interference.Cosine.Contact
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure APulso.Slice APulso.Brocot
open Set Filter Topology
noncomputable section

variable (z : ℤ → ℝ → ℂ)

abbrev layer (n : ℕ) (μ : ℝ) (j : ℤ) := Chain.layer z 1 1 2 n μ j

def terms : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, i, j => fun t => (star (layer z i (-1) 0 t) *
      (-Complex.I * layer z j 0 (-1) t)).re
  | n+1, i, j => fun t => terms n (i+1) j t + terms n i (j+1) t

def order (n : ℕ) := terms z n 0 0

theorem layer_zero (μ : ℝ) (j : ℤ) : layer z 0 μ j 0 = z j 0 := by
  simp [layer,Chain.layer]

theorem layer_step (n : ℕ) (μ : ℝ) (j : ℤ) :
    layer z (n+1) μ j 0 =
      ((μ - (1+(j:ℝ)^2) : ℝ) : ℂ) * layer z n μ j 0 +
      -Complex.I * (layer z n (μ-1) (j-1) 0 + layer z n (μ-1) (j+1) 0) := by
  have speed : factor 1 1 2 0 = -Complex.I := by norm_num [factor]; ring
  simp only [layer,Chain.layer,speed,one_pow,mul_one]

def reading (n : ℕ) (c : ℤ → ℂ) := order (fun j _ => c j) n 0

theorem at_launch (n : ℕ) : order z n 0 = reading n (fun j => z j 0) := by
  let y := fun j (_ : ℝ) => z j 0
  have eq (m : ℕ) (μ : ℝ) (k : ℤ) : layer z m μ k 0 = layer y m μ k 0 := by
    induction m generalizing μ k with
    | zero => rw [layer_zero,layer_zero]
    | succ m ih => rw [layer_step,layer_step,ih μ k,ih _ (k-1),ih _ (k+1)]
  have sub (m i j : ℕ) : terms z m i j 0 = terms y m i j 0 := by
    induction m generalizing i j with
    | zero => simp only [terms,eq]
    | succ m ih => simp only [terms,ih]
  exact sub n 0 0

theorem continuous_reading (n : ℕ) : Continuous (reading n) := by
  let f := fun (c : ℤ → ℂ) j (_ : ℝ) => c j
  have l (m : ℕ) (μ : ℝ) (j : ℤ) : Continuous (fun c => layer (f c) m μ j 0) := by
    induction m generalizing μ j with
    | zero => simp only [layer_zero]; exact continuous_apply _
    | succ m ih =>
      simp only [layer_step]
      exact (continuous_const.mul (ih μ j)).add (continuous_const.mul ((ih _ _).add (ih _ _)))
  have a (m i j : ℕ) : Continuous (fun c => terms (f c) m i j 0) := by
    induction m generalizing i j with
    | zero =>
      exact Complex.continuous_re.comp ((Complex.conjCLE.continuous.comp (l i (-1) 0)).mul
        (continuous_const.mul (l j 0 (-1))))
    | succ m ih => exact (ih (i+1) j).add (ih i (j+1))
  exact a n 0 0

variable {z} {T : ℝ} (h : Chain z 1 1 2 T)
include h

theorem terms_rate (n i j : ℕ) (t : ℝ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (terms z n i j) (terms z (n+1) i j t) (Ici t) t := by
  induction n generalizing i j with
  | zero =>
    have a := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t
      (h.layer_rate i (-1) 0 t ht)
    have b := (h.layer_rate j 0 (-1) t ht).const_mul (-Complex.I)
    have d := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (a.mul b)
    apply d.congr_deriv
    simp only [terms,Complex.reCLM_apply,Complex.add_re,Function.comp_apply,layer]
    rfl
  | succ n ih => exact (ih (i+1) j).add (ih i (j+1))

theorem order_rate (n : ℕ) (t : ℝ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (order z n) (order z (n+1) t) (Ici t) t := terms_rate h n 0 0 t ht

theorem order_cont (n : ℕ) : ContinuousOn (order z n) (Ico 0 T) := by
  have c (m i j : ℕ) : ContinuousOn (terms z m i j) (Icc 0 T) := by
    induction m generalizing i j with
    | zero =>
      exact Complex.continuous_re.comp_continuousOn
        ((Complex.conjCLE.continuous.comp_continuousOn (h.layer_cont i (-1) 0)).mul
          ((h.layer_cont j 0 (-1)).const_mul (-Complex.I)))
    | succ m ih => exact (ih (i+1) j).add (ih i (j+1))
  exact (c n 0 0).mono Ico_subset_Icc_self

theorem positive (live : 0 < T) {n : ℕ} (quiet : ∀ l < n, order z l 0 = 0) (hit : 0 < order z n 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < order z 0 t := by
  filter_upwards [positive_ladder live (order_cont h)
    (fun l t ht => (order_rate h l t ht).Ioi_of_Ici) quiet hit] with t ht
  exact ht 0 (Nat.zero_le _)

theorem negative (live : 0 < T) {n : ℕ} (quiet : ∀ l < n, order z l 0 = 0) (hit : order z n 0 < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), order z 0 t < 0 := by
  let f := fun l t => -order z l t
  have h := positive_ladder (g := f) live (fun l => ((order_cont h) l).neg)
    (fun l t ht => (order_rate h l t ht).neg.Ioi_of_Ici)
    (fun l hl => neg_eq_zero.mpr (quiet l hl)) (neg_pos.mpr hit)
  filter_upwards [h] with t ht
  exact neg_pos.mp (ht 0 (Nat.zero_le _))

omit h in
theorem zero (u : State) (t : ℝ) : order (trace u) 0 t = contact (PeriodicIVP.flow.value u t) t (-1) := by
  simp only [order,terms,layer,Chain.layer,trace_eq,contact,Slice.factor]
  simp only [neg_one_mul,one_pow,one_mul,zero_mul,Real.exp_zero,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_ofNat,star_mul',Complex.star_def,Complex.conj_ofReal]
  ring_nf

end
end APulso.Interference.Cosine.Contact
