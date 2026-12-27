import APulso.RowColumns

/-! A uniform choice of size for three closed drives. The vertical
profile and its sustaining force can be made small together. -/

namespace APulso.Nine
open Toromi Toromi.SuccessorProcedure Toromi.GlobalControl Set
noncomputable section

variable {a b d : ℝ → ℝ}

theorem ClosedDrive.force (ha : ClosedDrive a) (hb : ClosedDrive b) (p q : ℝ) :
    deriv (mix p q a b) + mix p q a b = mix p q (deriv a + a) (deriv b + b) := by
  funext t
  have eq : deriv (mix p q a b) t = p * deriv a t + q * deriv b t :=
    (((ha.diff t).const_mul p).add ((hb.diff t).const_mul q)).deriv
  rw [Pi.add_apply, eq]
  simp only [mix,Pi.add_apply]
  ring

theorem ClosedDrive.combine (ha : ClosedDrive a) (hb : ClosedDrive b) (p q : ℝ) :
    ClosedDrive (mix p q a b) := by
  refine ⟨(contDiff_const.mul ha.smooth).add (contDiff_const.mul hb.smooth),?_,?_,?_,?_⟩
  · intro t ht
    rw [ha.force hb]
    simp [mix,(ha.before t ht).1,(ha.before t ht).2,(hb.before t ht).1,(hb.before t ht).2,
      -Pi.add_apply]
  · intro t ht
    rw [ha.force hb]
    simp [mix,(ha.at_rest t ht).1,(ha.at_rest t ht).2,(hb.at_rest t ht).1,(hb.at_rest t ht).2,
      -Pi.add_apply]
  · have ca := ha.cont.add ha.smooth.continuous
    have cb := hb.cont.add hb.smooth.continuous
    rw [ha.force hb]
    unfold mix
    rw [intervalIntegral.integral_add ((ca.const_mul p).intervalIntegrable _ _)
      ((cb.const_mul q).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,ha.impulse,hb.impulse]
    ring
  · intro t ht
    rw [response_mix ha.smooth.continuous hb.smooth.continuous,ha.heat_off t ht,hb.heat_off t ht]
    ring

private theorem triple_size (ca : Continuous a) (cb : Continuous b) (cd : Continuous d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q r : ℝ, |p| ≤ δ → |q| ≤ δ → |r| ≤ δ →
      ∀ ρ : ℝ, 0 < ρ → ∀ t ∈ Icc (0:ℝ) 1,
        |mix 1 (ρ*r) (mix (ρ*p) (ρ*q) a b) d t| ≤ ρ := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image
    ((ca.abs.add cb.abs).add cd.abs).continuousOn
  let δ := (|M|+1)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,fun p q r hp hq hr ρ hρ t ht => ?_⟩
  have cap : |a t| + |b t| + |d t| ≤ |M|+1 :=
    (show |a t| + |b t| + |d t| ≤ M from hM (mem_image_of_mem _ ht)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have aux (x y : ℝ) (hx : |x| ≤ δ) : |x*y| ≤ δ * |y| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have small : |p*a t + q*b t + r*d t| ≤ 1 := by
    apply (abs_add_le _ _).trans
    apply (add_le_add ((abs_add_le _ _).trans
      (add_le_add (aux p _ hp) (aux q _ hq))) (aux r _ hr)).trans
    rw [← mul_add, ← mul_add]
    exact (mul_le_mul_of_nonneg_left cap hδ.le).trans_eq (inv_mul_cancel₀ (by positivity))
  rw [show mix 1 (ρ*r) (mix (ρ*p) (ρ*q) a b) d t =
    ρ * (p*a t + q*b t + r*d t) by unfold mix; ring, abs_mul, abs_of_pos hρ]
  exact mul_le_of_le_one_right hρ.le small

/-- One coefficient cube controls the velocity and the force. The profile
is chosen from this cube after the kick is known. -/
theorem drive_size (ha : ClosedDrive a) (hb : ClosedDrive b) (hd : ClosedDrive d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q r : ℝ, |p| ≤ δ → |q| ≤ δ → |r| ≤ δ →
      ∀ ρ : ℝ, 0 < ρ →
        let u := mix 1 (ρ*r) (mix (ρ*p) (ρ*q) a b) d
        ClosedDrive u ∧ (∫ t in (0:ℝ)..1, |(deriv u + u) t|) ≤ ρ ∧
        (∫ t in (1/2:ℝ)..1, wiener (ux u t).val ^ 2) ≤ ρ^2 := by
  obtain ⟨δ,hδ,bound⟩ := triple_size ha.smooth.continuous hb.smooth.continuous hd.smooth.continuous
  obtain ⟨η,hη,force⟩ := triple_size (ha.cont.add ha.smooth.continuous)
    (hb.cont.add hb.smooth.continuous) (hd.cont.add hd.smooth.continuous)
  refine ⟨min δ η, lt_min hδ hη,?_⟩
  intro p q r hp hq hr ρ hρ u
  have H : ClosedDrive u := (ha.combine hb (ρ*p) (ρ*q)).combine hd 1 (ρ*r)
  refine ⟨H,?_,?_⟩
  · have F : ∀ t ∈ Icc (0:ℝ) 1, |(deriv u + u) t| ≤ ρ := by
      unfold u
      rw [(ha.combine hb (ρ*p) (ρ*q)).force hd,ha.force hb]
      exact force p q r (le_min_iff.mp hp).2 (le_min_iff.mp hq).2 (le_min_iff.mp hr).2 ρ hρ
    apply le_trans (intervalIntegral.integral_mono_on zero_le_one
      ((H.cont.add H.smooth.continuous).abs.intervalIntegrable _ _) intervalIntegrable_const F)
    simp
  · have B := bound p q r (le_min_iff.mp hp).1 (le_min_iff.mp hq).1 (le_min_iff.mp hr).1 ρ hρ
    simp only [ux,Wave.cosine_wiener,xNorm,mul_one,sq_abs]
    apply le_trans (b := ∫ _ in (1/2:ℝ)..1, ρ^2)
    · apply intervalIntegral.integral_mono_on (by norm_num)
        ((H.smooth.continuous.pow 2).intervalIntegrable _ _) intervalIntegrable_const
      intro t ht
      exact sq_le_sq.mpr ((B t ⟨by linarith [ht.1],ht.2⟩).trans (le_abs_self _))
    rw [intervalIntegral.integral_const, smul_eq_mul]
    nlinarith [sq_nonneg ρ]

end
end APulso.Nine
