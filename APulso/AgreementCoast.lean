import APulso.AgreementCone
import APulso.ThreadStrip

/-! An unforced motion and its half turn. A common vertical cosine at the
start produces a nonzero difference on every odd level at every later date. -/

namespace APulso.Agreement
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.GlobalControl
open Toromi.PeriodicStability Nine OddPair Set Complex
noncomputable section

def start (b σ : ℝ) : State := addKick (ux (fun _ => b) 0) (kick (σ/2))

variable {b σ H : ℝ} {u : ℝ → State}

private theorem zero_input : (fun t => (ux (fun _ => 0) t).val) = fun _ => 0 := by
  funext t
  rw [ux, Wave.cosine_scaled, zero_smul]

theorem exists_coast (b σ : ℝ) (hH : 0 ≤ H) :
    ∃ u : ℝ → State, u 0 = start b σ ∧ Arc u (fun _ => 0) 0 H := by
  let f := fun t : ℝ => b * Real.exp (-t)
  have df : ∀ t, HasDerivAt f (-f t) t := by
    intro t
    apply (((hasDerivAt_id' t).neg.exp).const_mul b).congr_deriv
    simp [f]
  obtain ⟨v,hv,_⟩ := transverse_all f (-f) df (by fun_prop) hH (σ/2)
  rw [neg_add_cancel] at hv
  refine ⟨v,hv.jump.trans ?_,?_⟩
  · simp [start, ux, f]
  · exact zero_input ▸ hv.path

def rotated (σ : ℝ) (u : ℝ → State) (j : ℕ) (t : ℝ) :=
  (((σ:ℂ) * I)^j * row (u t) j).re

private theorem chain (hu : Arc u (fun _ => 0) 0 H) (hi : u 0 = start b σ) :
    Slice.Chain (fun j t => row (u t) j) 1 1 (σ/2) H := by
  have gap : Vertical ((u 0).val - (Slice.wind (N := 1) one_pos (σ/2)).val) := by
    change Vertical ((u 0).val - (kick (σ/2)).val)
    rw [hi, start, addKick]
    simpa only [add_sub_cancel_right] using x_vertical (fun _ => b) 0
  have eq : Slice.rows 1 1 u = fun j t => row (u t) j := by
    funext j t
    simp [Slice.rows, Slice.key, row, key]
  simpa only [eq, Nat.cast_one] using Slice.chain 1 one_pos hu gap

private theorem mirror (hu : Arc u (fun _ => 0) 0 H) (hi : u 0 = start b σ)
    {t : ℝ} (ht : t ∈ Icc 0 H) : row (u t) 1 = row (u t) (-1) := by
  have tr : Transverse (fun _ => b) (fun _ => 0) 0 t (σ/2) u :=
    ⟨by rw [zero_input]; exact hu.restrict le_rfl ht.2, hi⟩
  exact (Thread.shape tr ht.1).even 1

private theorem coupling (σ t : ℝ) :
    Slice.factor 1 1 (σ/2) t = -((σ:ℂ)*I) * (step t : ℂ) := by
  simp [Slice.factor, OddPair.step]
  ring

private theorem phase_sq (hs : σ = 1 ∨ σ = -1) : ((σ:ℂ)*I)^2 = -1 := by
  rcases hs with rfl | rfl <;> simp

theorem rotated_law (hs : σ = 1 ∨ σ = -1)
    (hu : Arc u (fun _ => 0) 0 H) (hi : u 0 = start b σ)
    (j : ℕ) (t : ℝ) (ht : t ∈ Ico 0 H) :
    HasDerivWithinAt (rotated σ u (j+1))
      (-rate (j+1) * rotated σ u (j+1) t +
      step t * (rotated σ u j t - rotated σ u (j+2) t)) (Ici t) t := by
  have h := ((chain hu hi).law (↑j+1) t ht).const_mul (((σ:ℂ)*I)^(j+1))
  have v := reCLM.hasFDerivAt.comp_hasDerivWithinAt t h
  have mul : ∀ l m r : ℂ,
      ((σ:ℂ)*I)^(j+1) *
        (-(rate (j+1) : ℂ) * m + Slice.factor 1 1 (σ/2) t * (l+r)) =
        -(rate (j+1) : ℂ) * (((σ:ℂ)*I)^(j+1)*m) +
          (step t : ℂ) * (((σ:ℂ)*I)^j*l - ((σ:ℂ)*I)^(j+2)*r) := by
    intro l m r
    rw [coupling, pow_add _ j 2, phase_sq hs, pow_succ]
    linear_combination -(((σ:ℂ)*I)^j * (step t : ℂ) * (l+r)) * phase_sq hs
  simp only [Function.comp_def, reCLM_apply, Int.cast_add, Int.cast_natCast, Int.cast_one,
    one_pow, mul_one, add_sub_cancel_right, Complex.real_smul, ofReal_neg] at v
  unfold rotated
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, show (2:ℤ) = 1+1 by norm_num,
    ← add_assoc]
  apply v.congr_deriv
  rw [show (1:ℝ)+((j:ℝ)+1)^2 = rate (j+1) by simp [rate], mul]
  simp

theorem center_law (hu : Arc u (fun _ => 0) 0 H) (hi : u 0 = start b σ)
    (t : ℝ) (ht : t ∈ Ico 0 H) :
    HasDerivWithinAt (rotated σ u 0)
      (-rotated σ u 0 t - 2 * step t * rotated σ u 1 t) (Ici t) t := by
  have v := reCLM.hasFDerivAt.comp_hasDerivWithinAt t ((chain hu hi).law 0 t ht)
  simp only [Function.comp_def, reCLM_apply] at v
  unfold rotated
  simp only [Nat.cast_zero, pow_zero, one_mul, Nat.cast_one, pow_one]
  apply v.congr_deriv
  have hr := mirror hu hi (t := t) ⟨ht.1,ht.2.le⟩
  simp [coupling, ← hr]
  ring

theorem initial (hi : u 0 = start b σ) (j : ℕ) :
    rotated σ u j 0 = if j = 0 then b/2 else 0 := by
  have z : row (u 0) j = if (j:ℤ) = 0 then (b:ℂ)/2 else 0 := by
    rw [hi, start, ← x_row (fun _ => b) 0]
    simp [addKick, row, kick_flat]
  unfold rotated
  by_cases hj : j = 0
  · subst j
    norm_num at z
    simp [z]
  · simp [z,hj]

theorem rotated_cont (hu : Arc u (fun _ => 0) 0 H) (hi : u 0 = start b σ) :
    ∀ j, ContinuousOn (rotated σ u j) (Icc 0 H) := by
  intro j
  exact continuous_re.comp_continuousOn (continuousOn_const.mul ((chain hu hi).cont _))

theorem rotated_bound (hs : σ = 1 ∨ σ = -1)
    (hu : Arc u (fun _ => 0) 0 H) (hi : u 0 = start b σ) :
    ∃ C : ℝ, ∀ j, ∀ t ∈ Icc 0 H, |rotated σ u j t| ≤ C := by
  obtain ⟨M,_,cap⟩ := hu.mass_bound
  refine ⟨M,fun j t ht => ?_⟩
  have sm := (summable_masses (u t).property.1.1
    (lower_order (u t).property.1.1 (by decide : 3 ≤ 5) (u t).property.2)).2.1
  have mag : ‖(σ:ℂ) * I‖ = 1 := by rcases hs with rfl | rfl <;> simp
  apply (abs_re_le_norm _).trans
  rw [norm_mul, norm_pow, mag, one_pow, one_mul]
  exact (PiLp.norm_apply_le ((u t).val (key j)) 2).trans
    ((sm.le_tsum _ (fun _ _ => norm_nonneg _)).trans (cap t ht))

/-- Strict on the full attained interval after launch, including H. -/
theorem coast_positive (hs : σ = 1 ∨ σ = -1) (hb : 0 < b)
    (hu : Arc u (fun _ => 0) 0 H) (hi : u 0 = start b σ) :
    ∀ j, ∀ t ∈ Ioc 0 H, 0 < rotated σ u j t := by
  refine all_positive le_rfl (rotated_cont hu hi) (rotated_bound hs hu hi)
    (center_law hu hi) (rotated_law hs hu hi) ?_ ?_
  · simpa only [initial hi, if_true] using half_pos hb
  · intro j
    simp [initial hi]

/-- Adding the same cosine to both starts leaves the entire signed
difference fixed. -/
theorem start_difference (b : ℝ) :
    (start b 1).val - (start b (-1)).val =
      (start 0 1).val - (start 0 (-1)).val := by
  simp [start, addKick]

theorem bare (σ H : ℝ) :
    ∃ u : ℝ → State, u 0 = start 0 σ ∧ Arc u (fun _ => 0) 0 H ∧
      ∀ t j, row (u t) j = 0 := by
  refine ⟨Slice.breeze (N := 1) one_pos (σ/2), ?_, Slice.coast one_pos _ _, ?_⟩
  · rw [Slice.breeze_zero]
    apply Subtype.ext
    have zero := congrFun zero_input 0
    change (kick (σ/2)).val = (ux (fun _ => 0) 0).val + (kick (σ/2)).val
    rw [show (ux (fun _ => 0) 0).val = 0 from zero, zero_add]
  · exact fun _ _ => Slice.wind_flat _ _ _

/-- With a positive common cosine, every odd vertical row separates.
There is no exclusion of individual positive dates. -/
theorem all_odd (hb : 0 < b) (hH : 0 ≤ H) :
    ∃ u v : ℝ → State, u 0 = start b 1 ∧ v 0 = start b (-1) ∧
      Arc u (fun _ => 0) 0 H ∧ Arc v (fun _ => 0) 0 H ∧
      ∀ k : ℕ, ∀ t ∈ Ioc 0 H, row (u t) (2*k+1) ≠ row (v t) (2*k+1) := by
  obtain ⟨u,hi,hu⟩ := exists_coast b 1 hH
  obtain ⟨v,hj,hv⟩ := exists_coast b (-1) hH
  refine ⟨u,v,hi,hj,hu,hv,fun k t ht eq => ?_⟩
  have plus := coast_positive (.inl rfl) hb hu hi (2*k+1) t ht
  have minus := coast_positive (.inr rfl) hb hv hj (2*k+1) t ht
  have neg : (-I)^(2*k+1) = -I^(2*k+1) := by
    rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq, mul_neg]
  simp only [rotated, ofReal_neg, ofReal_one, one_mul, neg_mul, neg, neg_re,
    Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, eq] at plus minus
  exact (not_lt_of_ge plus.le) (neg_pos.mp minus)

end
end APulso.Agreement
