import APulso.WatchWater
import APulso.SlowMode

/-! Hold both the sum and the sum of squares fixed while moving
around part of a circle. Q = 8N³ and d is the timed watch's unit.
The four numbers here are row lengths per sign in units of d. -/

namespace APulso.WatchWater
open Toromi Toromi.Lifetime Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Set Real
noncomputable section

def tilt (Q x : ℝ) := 1 + 77*x/(16*Q - 38)
def denom (v : ℝ) := 16*v^2 + 16*v + 12
def move (Q x : ℝ) := 77*(1-x) / denom (tilt Q x)
def levels (Q x : ℝ) : Amplitudes :=
  fun i => if i = 0 then 2*Q + 1/16 + tilt Q x * move Q x
    else if i = 1 then Q + 39/16 - (1 + tilt Q x)*move Q x else move Q x/2

def packet (d Q x : ℝ) : Amplitudes := fun i => 2*d*levels Q x i
abbrev scene (d Q x : ℝ) := water (packet d Q x)

private theorem positive (v : ℝ) : 0 < denom v := by
  unfold denom
  nlinarith [sq_nonneg (4*v + 2)]

variable {d Q x : ℝ}

theorem tilt_bounds (hq : 8 ≤ Q) (hx : x ∈ Icc (0:ℝ) 1) :
    tilt Q x ∈ Icc (1:ℝ) 2 ∧ move Q x ∈ Icc (0:ℝ) (7/4) := by
  have v : tilt Q x ∈ Icc (1:ℝ) 2 := by
    unfold tilt
    have k : 0 < 16*Q-38 := by linarith
    exact ⟨le_add_of_nonneg_right (div_nonneg (by linarith [hx.1]) k.le),
      by linarith [(div_le_iff₀ k).2 (show 77*x ≤ 1*(16*Q-38) by linarith [hx.2])]⟩
  refine ⟨v, div_nonneg (by linarith [hx.2]) (positive _).le,
    (div_le_iff₀ (positive _)).2 ?_⟩
  unfold denom
  nlinarith [v.1, hx.1]

theorem level_nn (hq : 8 ≤ Q) (hx : x ∈ Icc (0:ℝ) 1) (i : Fin 4) :
    0 ≤ levels Q x i := by
  obtain ⟨⟨a,b⟩,c,e⟩ := tilt_bounds hq hx
  unfold levels
  split_ifs <;> nlinarith

theorem sum_levels (Q x : ℝ) : ∑ i, levels Q x i = 3*Q+5/2 := by
  simp [Fin.sum_univ_four, levels]
  ring

theorem sum_squares (hq : 8 ≤ Q) (x : ℝ) :
    ∑ i, (levels Q x i)^2 = (2*Q+1/16)^2 + (Q+39/16)^2 := by
  have ev : (tilt Q x-1)*(16*Q-38) = 77*x := by
    unfold tilt
    have ne : 16*Q-38 ≠ 0 := by linarith
    rw [add_sub_cancel_left, div_mul_cancel₀ _ ne]
  have er : move Q x * denom (tilt Q x) = 77*(1-x) :=
    div_mul_cancel₀ _ (positive _).ne'
  unfold denom at er
  simp [Fin.sum_univ_four, levels]
  linear_combination move Q x / 8 * er + move Q x / 8 * ev

theorem mass_fixed (hd : 0 < d) (hq : 8 ≤ Q) (hx : x ∈ Icc (0:ℝ) 1) :
    wiener (scene d Q x).val = d * (6*Q+5) := by
  rw [scene, mass]
  simp only [packet, abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 2*d) (level_nn hq hx _))]
  rw [← Finset.mul_sum, sum_levels]
  ring

theorem amplitude (hd : 0 < d) (hq : 8 ≤ Q) (hx : x ∈ Icc (0:ℝ) 1) (p : Fin 4 × Bool) :
    ‖(scene d Q x).val (signed p)‖ = d * levels Q x p.1 := by
  rw [scene, pair_norm, packet, abs_of_nonneg (mul_nonneg (by positivity) (level_nn hq hx _))]
  ring


theorem energy_fixed (hd : 0 < d) (hq : 8 ≤ Q) (hx : x ∈ Icc (0:ℝ) 1) :
    energy (scene d Q x) = 2*d^2*((2*Q+1/16)^2 + (Q+39/16)^2) := by
  rw [SlowMode.l2, tsum_eq_sum (s := Finset.univ.image signed)]
  · rw [Finset.sum_image distinct.injOn, Fintype.sum_prod_type, ← sum_squares hq x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, amplitude hd hq hx]
    ring
  · intro k hk
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
    simp [scene, off_key _ _ hk]

theorem packet_smooth (d Q : ℝ) (i : Fin 4) :
    ContDiff ℝ 1 (fun x => packet d Q x i) := by
  have tv : ContDiff ℝ 1 (tilt Q) := by unfold tilt; fun_prop
  have mv : ContDiff ℝ 1 (move Q) := by
    apply ContDiff.div (by fun_prop) (show ContDiff ℝ 1 (fun x => denom (tilt Q x)) by
      unfold denom; fun_prop) (fun _ => (positive _).ne')
  unfold packet levels
  by_cases h : i = 0
  · simp only [h, ↓reduceIte]; fun_prop
  by_cases h' : i = 1 <;> simp only [h, h', show (1:Fin 4) ≠ 0 by decide, ↓reduceIte] <;> fun_prop

/-- Every continuously differentiable path of amplitudes has
this continuous drive. The coefficient 5 is the heat rate. -/
def forcing (a : ℝ → Amplitudes) (t : ℝ) :=
  water (fun i => deriv (fun u => a u i) t + 5*a t i)

theorem driven (a : ℝ → Amplitudes) (ha : ∀ i, ContDiff ℝ 1 (fun t => a t i)) (s T : ℝ) :
    Arc (fun t => water (a t)) (fun t => (forcing a t).val) s T ∧
    Continuous (fun t => hilbert5 (forcing a t)) := by
  refine ⟨arc a (fun t i => deriv (fun u => a u i) t)
    (fun i t => ((ha i).differentiable one_ne_zero t).hasDerivAt) s T, ?_⟩
  apply h5
  exact fun i => ((ha i).continuous_deriv le_rfl).add ((ha i).continuous.const_mul 5)

end
end APulso.WatchWater
