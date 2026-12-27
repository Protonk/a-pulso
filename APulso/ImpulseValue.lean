import APulso.ImpulseDiscount
import Toromi.LifetimeComparisonDensity

/-! Compare the discounted endpoint with its initial value using only
the size of the accumulated input and the length of the interval. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set
noncomputable section

variable {v P : ℝ → State} {f : ℝ → Coeffs} {H δ : ℝ}

theorem Arc.impulse_value (hv : Arc v f 0 H) {F : ℝ} (data : Input f P H F)
    (hH : 0 ≤ H) (hd : 0 ≤ δ) (hd2 : δ ≤ 2) (origin : (P 0).val = 0)
    (small : ∀ x ∈ Icc 0 H, plusOne (P x).val ≤ δ ∧ wiener (P x).val ≤ δ) :
    |arcWeight v 0 H * observable (v H) - observable (v 0)| ≤
      4 * (δ * ((2 + δ/2)*H + 1)) + 3*δ := by
  let y := corrected v P
  let m := fun x => wiener (y x).val
  let M := fun x => wiener (v x).val
  have cy : ContinuousOn (fun x => hilbert3 (y x)) (Icc 0 H) :=
    difference_cont hv.regular data.regular
  have cm : ContinuousOn m (Icc 0 H) :=
    (path_masses cy (fun x _ => (y x).property.1.1) (fun _ _ _ => rfl)).2.1
  have cM : ContinuousOn M (Icc 0 H) :=
    (path_masses hv.regular (fun x _ => (v x).property.1.1) (fun _ _ _ => rfl)).2.1
  have diff (x) : (v x).val - (y x).val = (P x).val := sub_sub_cancel _ _
  have gap (x) (hx : x ∈ Icc 0 H) : |M x - m x| ≤ δ := by
    have g := wiener_gap (v x) (y x)
    rw [diff] at g
    exact g.trans (small x hx).2
  have disc := impulse_discount hH hd hd2 cm cM (fun _ => tsum_nonneg fun _ => norm_nonneg _)
    (fun _ => tsum_nonneg fun _ => norm_nonneg _) gap
  have phys := (observable_lipschitz (v H) (y H)).trans
    (mul_le_mul_of_nonneg_left (minusOne_le_wiener (stateDifference (v H) (y H))) (by norm_num))
  change _ ≤ 3 * wiener ((v H).val - (y H).val) at phys
  rw [diff] at phys
  have low := pathWeight_antitone cm (left_mem_Icc.mpr hH) (right_mem_Icc.mpr hH) hH
  rw [pathWeight_zero] at low
  have first := mul_le_mul_of_nonneg_left (phys.trans
    (mul_le_mul_of_nonneg_left (small H (right_mem_Icc.mpr hH)).2 (by norm_num)))
    (pathWeight_pos m H).le
  have second := mul_le_mul_of_nonneg_right disc (show 0 ≤ observable (v H) from G_nonneg _)
  have third := hv.impulse data hH hd origin small
  change |pathWeight m H * observable (y H) - observable (v 0)| ≤ _ at third
  change |pathWeight M H * observable (v H) - observable (v 0)| ≤ _
  rw [← abs_of_nonneg (show 0 ≤ observable (v H) from G_nonneg _) ] at second
  rw [← abs_mul] at second
  rw [← abs_of_pos (pathWeight_pos m H), ← abs_mul] at first
  have a := second.trans (mul_le_of_le_one_right (by positivity)
    (by rw [abs_of_nonneg (show 0 ≤ observable (v H) from G_nonneg _)]; exact G_le_one _))
  have b := first.trans (mul_le_of_le_one_left (by positivity)
    (by rw [abs_of_pos (pathWeight_pos m H)]; exact low))
  rw [abs_le] at a b third ⊢
  constructor <;> linarith
