import APulso.ImpulseDiscount
import Toromi.LifetimeComparisonDensity

/-! Compare a discounted endpoint test with the coast value using the
size of the accumulated input and the length of the interval. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set
noncomputable section

variable {v P : ℝ → State} {f : ℝ → Coeffs} {H δ : ℝ}

theorem Arc.impulse_test_value (hv : Arc v f 0 H) {F : ℝ} (data : Input f P H F)
    (hH : 0 ≤ H) (hd : 0 ≤ δ) (hd2 : δ ≤ 2) (origin : (P 0).val = 0)
    (small : ∀ x ∈ Icc 0 H, plusOne (P x).val ≤ δ ∧ wiener (P x).val ≤ δ)
    {φ : State → ℝ} (test : StableTest φ) :
    |arcWeight v 0 H * φ (v H) - coastValue H φ (v 0)| ≤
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
  have phys := (test.lip (v H) (y H)).trans
    (mul_le_mul_of_nonneg_left (minusOne_le_wiener (stateDifference (v H) (y H))) (by norm_num))
  change _ ≤ 3 * wiener ((v H).val - (y H).val) at phys
  rw [diff] at phys
  have low := pathWeight_antitone cm (left_mem_Icc.mpr hH) (right_mem_Icc.mpr hH) hH
  rw [pathWeight_zero] at low
  have first := mul_le_mul_of_nonneg_left (phys.trans
    (mul_le_mul_of_nonneg_left (small H (right_mem_Icc.mpr hH)).2 (by norm_num)))
    (pathWeight_pos m H).le
  have second := mul_le_mul_of_nonneg_right disc
    (show 0 ≤ φ (v H) from (test.range (v H)).1)
  have third := hv.impulse_test data hH hd origin small test
  change |pathWeight m H * φ (y H) - coastValue H φ (v 0)| ≤ _ at third
  change |pathWeight M H * φ (v H) - coastValue H φ (v 0)| ≤ _
  have a := second.trans (mul_le_of_le_one_right (by positivity)
    (test.range (v H)).2)
  have b := first.trans (mul_le_of_le_one_left (by positivity) low)
  rw [← abs_of_nonneg (test.range (v H)).1, ← abs_mul] at a
  rw [← abs_of_nonneg (pathWeight_pos m H).le, ← abs_mul] at b
  rw [abs_le] at a b third ⊢
  constructor <;> linarith

theorem Arc.impulse_value (hv : Arc v f 0 H) {F : ℝ} (data : Input f P H F)
    (hH : 0 ≤ H) (hd : 0 ≤ δ) (hd2 : δ ≤ 2) (origin : (P 0).val = 0)
    (small : ∀ x ∈ Icc 0 H, plusOne (P x).val ≤ δ ∧ wiener (P x).val ≤ δ)
    : |arcWeight v 0 H * observable (v H) - observable (v 0)| ≤
      4 * (δ * ((2 + δ/2)*H + 1)) + 3*δ := by
  simpa only [coastValue_observable _ hH] using
    hv.impulse_test_value data hH hd hd2 origin small stable_observable

end
end APulso
