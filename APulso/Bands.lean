import APulso.Separate
import APulso.SliceSupport

/-! Embed a real shear and a vertical cosine with an arbitrary smooth
transverse profile into Toromi's state space. -/

namespace APulso.Slice
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open scoped ComplexConjugate InnerProductSpace
noncomputable section

structure Band (f : ℤ → ℂ) : Prop where
  rapid : Rapid f
  zero : f 0 = 0
  real : ∀ j, f (-j) = conj (f j)

namespace Band
variable {f g : ℤ → ℂ}

theorem gradient (hf : Rapid f) (re : ∀ p, f (-p) = conj (f p)) : Band (grad f) := by
  refine ⟨hf.grad,by simp [grad],fun p => ?_⟩
  simp [grad,re,Complex.conj_I]

theorem scale (hf : Band f) (r : ℝ) : Band (fun p => (r:ℂ) * f p) :=
  ⟨hf.rapid.scale _,by simp [hf.zero],fun p => by simp [hf.real]⟩

def line (k : ℤ) (i : Fin 3) (f : ℤ → ℂ) : Coeffs := fun p =>
  if p.1 = k ∧ p.2.2 = 0 then PiLp.single 2 i (f p.2.1) else 0

theorem line_sq (k j : ℤ) : length (k,j,0)^2 = (k:ℝ)^2 + (j:ℝ)^2 := by
  simp [length,vector,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]

theorem inj (k : ℤ) : Function.Injective (fun j : ℤ => ((k,j,0) : Lattice)) :=
  fun _ _ eq => congrArg (fun p => p.2.1) eq

private theorem single_line (hf : Band f) (k : ℤ) (hk : |k| ≤ 1) (i : Fin 3) (n : ℕ) :
    Summable (profile n (line k i f)) := by
  apply ((inj k).summable_iff _).mp
  · refine Summable.of_norm_bounded (hf.rapid n) ?_
    intro j
    simp only [Function.comp_apply,profile,line,and_self,↓reduceIte,PiLp.norm_single]
    rw [Real.norm_of_nonneg (by unfold length; positivity),mul_comm]
    have le : length (k,j,0) ≤ 1+|(j:ℝ)| := by
      have b : |(k:ℝ)| ≤ 1 := by exact_mod_cast hk
      apply le_of_sq_le_sq _ (by positivity)
      rw [line_sq]
      nlinarith [sq_abs (k:ℝ),sq_abs (j:ℝ),abs_nonneg (k:ℝ),abs_nonneg (j:ℝ)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) le _) (norm_nonneg _)
  · intro p hp
    have off : ¬(p.1 = k ∧ p.2.2 = 0) := fun h => hp ⟨p.2.1,by ext <;> simp [h.1,h.2]⟩
    simp [profile,line,off]

private theorem reg {u : Coeffs} {n : ℕ} (h : Summable (profile n u)) : regular n u := by
  have nn (k) : 0 ≤ profile n u k := by unfold profile length; positivity
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (h.mul_right (∑' k, profile n u k))
  intro k
  rw [sq]
  exact mul_le_mul_of_nonneg_left (h.le_tsum _ (fun j _ => nn j)) (nn _)

private theorem plus {u v : Coeffs} {n : ℕ} (h : Summable (profile n u))
    (g : Summable (profile n v)) : Summable (profile n (u+v)) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold profile length; positivity) _ (h.add g)
  intro k
  simp only [profile,Pi.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (norm_nonneg _) _)

def shear (hf : Band f) : State := by
  refine ⟨line 0 0 f,⟨?_,?_,?_⟩,reg (single_line hf 0 (by norm_num) 0 5)⟩
  · simp [line,hf.zero]
  · intro k
    ext i
    simp [line,conjVec,hf.real]
    split_ifs <;> simp [PiLp.single_apply,apply_ite (conj)]
  intro k
  by_cases h : k.1 = 0 ∧ k.2.2 = 0
  · simp [line,h,freq,PiLp.inner_apply,PiLp.single_apply]
  simp [line,h]

def cargo (hg : Band g) : State := by
  refine ⟨line 1 2 g + line (-1) 2 g,⟨?_,?_,?_⟩,reg
    (plus (single_line hg 1 (by norm_num) 2 5) (single_line hg (-1) (by norm_num) 2 5))⟩
  · simp [line]
  · intro k
    ext i
    simp only [Pi.add_apply,PiLp.add_apply,line,Prod.fst_neg,Prod.snd_neg,
      neg_eq_iff_eq_neg,neg_neg,neg_zero,hg.real,conjVec]
    split_ifs <;> simp [PiLp.single_apply,add_comm,apply_ite (conj)]
  intro k
  by_cases h : k.2.2 = 0
  · simp only [Pi.add_apply,line]
    split_ifs <;> simp [freq,PiLp.inner_apply,Fin.sum_univ_three,h,PiLp.single_apply]
  simp [line,h]

theorem vertical (hg : Band g) : Vertical (cargo hg).val := by
  refine ⟨fun k hk => by simp [cargo,line,hk],fun k => ?_,fun k => ?_⟩ <;>
    simp only [cargo,line,Pi.add_apply,PiLp.add_apply] <;>
    split_ifs <;> simp

theorem cargo_row (hg : Band g) (k : ℕ) (j : ℤ) :
    (cargo hg).val (key k 1 j) 2 = if k = 1 then g j else 0 := by
  have neg : (k:ℤ) ≠ -1 := by omega
  simp [cargo,key,line,neg]
  split_ifs <;> simp

theorem shear_row (hf : Band f) (p : ℤ) :
    (shear hf).val (0,p,0) = PiLp.single 2 0 (f p) := by simp [shear,line]

theorem flat (hf : Band f) (k : Lattice) : (shear hf).val k 2 = 0 := by
  simp only [shear,line]; split_ifs <;> simp

end Band
end
end APulso.Slice
