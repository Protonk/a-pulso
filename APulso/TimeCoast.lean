import Toromi.GlobalControlFlow
import Toromi.LifetimeFlow
import Toromi.OpeningWeightFlow
import Toromi.LifetimeLatticeBound

namespace APulso.TimeContinuation
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
noncomputable section

private theorem heat_mass {t x : ℝ} (hx : 0 < x) :
    (∫ s in (0:ℝ)..t, Real.exp (-(t-s)*x)) ≤ 1 / x := by
  rw [intervalIntegral.integral_comp_sub_left (fun s => Real.exp (-s*x)) t]
  simp only [sub_self,sub_zero,neg_mul]
  simp_rw [show ∀ s : ℝ, -(s*x) = s * (-x) by intro s; ring]
  rw [intervalIntegral.integral_comp_mul_right Real.exp (neg_ne_zero.mpr hx.ne')]
  simp only [zero_mul,integral_exp,Real.exp_zero,smul_eq_mul]
  field_simp
  linarith [Real.exp_pos (-(x*t))]

private theorem response {b : ℝ → CVec} {t N l : ℝ} (ht : 0 ≤ t) (hl : 0 < l)
    (cb : ContinuousOn b (Icc 0 t))
    (bound : ∀ s ∈ Icc 0 t, l^2 * ‖b s‖ ≤ N) :
    ‖∫ s in (0:ℝ)..t, Real.exp (-(t-s)*l^2) • b s‖ ≤ (1/l^4) * N := by
  let e := fun s : ℝ => Real.exp (-(t-s)*l^2)
  have ce : Continuous e := by unfold e; fun_prop
  have pos : 0 ≤ N := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans
    (bound 0 ⟨le_rfl,ht⟩)
  apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
  apply (intervalIntegral.integral_mono_on ht
    ((ce.continuousOn.smul cb).norm.intervalIntegrable_of_Icc ht)
    ((ce.mul continuous_const).intervalIntegrable 0 t)
    (show ∀ s ∈ Icc (0:ℝ) t, ‖e s • b s‖ ≤ e s * (N/l^2) from ?_)).trans
  · simp only [Pi.mul_apply,intervalIntegral.integral_mul_const]
    apply (mul_le_mul_of_nonneg_right (heat_mass (sq_pos_of_ne_zero hl.ne'))
      (div_nonneg pos (sq_nonneg l))).trans_eq
    field_simp
  intro s hs
  rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ e s from (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (sq_pos_of_ne_zero hl.ne')).mpr (bound s hs))
    (Real.exp_pos _).le

theorem coast_inputs {a : State} {T : ℝ} (live : T ∈ (flowPrefix a).attained) :
    ∃ A : Lattice → ℝ, Summable A ∧ (∀ p, 0 ≤ A p) ∧
      ∀ t ∈ Icc 0 T, ∀ p, ‖(PeriodicIVP.flow.value a t).val p‖ ≤ A p := by
  have path := sobolev_path PeriodicIVP.flow a (n := 3) le_rfl live.1 live.2
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image path
  let N := 64 * B * B
  have nn : 0 ≤ N := by unfold N; nlinarith [sq_nonneg B]
  let A := fun k => ‖a.val k‖ + (1/length k^4) * N
  have ha := (summable_masses a.property.1.1
    (lower_order a.property.1.1 (by decide : 3 ≤ 5) a.property.2)).2.1
  refine ⟨A,ha.add (LatticeBound.summable_inverse_fourth.mul_right N),
    fun k => add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) nn),?_⟩
  intro t ht k
  by_cases hk : k = 0
  · simp [A,hk,a.property.1.1,(PeriodicIVP.flow.value a t).property.1.1]
    exact mul_nonneg (by positivity) nn
  have ht' : before (PeriodicIVP.flow.limit a) t := fun m h => ht.2.trans_lt (live.2 m h)
  rw [OpeningWeight.duhamel PeriodicIVP.flow a k ht.1 ht']
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by simpa using ht.1) (sq_nonneg _)))
  apply response ht.1 (zero_lt_one.trans_le (frequency_gap hk))
    (OpeningWeight.force_continuous PeriodicIVP.flow a k ht.1 ht')
  intro s hs
  let v := PeriodicIVP.flow.value a s
  have r := lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2
  have b := LocalH3.bilinear_h2 v.property.1.1 v.property.1.1 v.property.1.2.2 r r
  have mode := b.1.le_tsum k (fun _ _ => sq_nonneg _)
  have key : profile 2 (bilinear v.val v.val) k ≤ sizeAt 2 (bilinear v.val v.val) := by
    apply Real.le_sqrt_of_sq_le
    exact mode
  have h : sizeAt 3 v.val ≤ B := hB (mem_image_of_mem _ ⟨hs.1,hs.2.trans ht.2⟩)
  have p : 0 ≤ sizeAt 3 v.val := Real.sqrt_nonneg _
  exact (key.trans b.2).trans (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) h p
    (by have := p.trans h; positivity))

end
end APulso.TimeContinuation
