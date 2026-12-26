import APulso.AllQuiet

/-! Small-amplitude response for a fixed observation time. There is
a factor of two between a real cosine and its positive Fourier row. -/

namespace APulso.Slice.Band
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Set Filter
open scoped Topology
noncomputable section

variable {a b : ℤ → ℂ} {t : ℝ}

/-- The complex first interaction, including both quadratures. The
family starts with ε times the shear and 2ε times the vertical cosine. -/
theorem overlap_limit (fa : Band (grad a)) (fb : Band (grad b))
    (ha : Rapid a) (hb : Rapid b) (sep : Apart a b) (ht : 0 ≤ t) :
    Tendsto (fun r : ℝ =>
        meanRow 1 (pair (fa.scale r) (fb.scale r)) t / ((r^2 : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (Complex.I / 2 * damp 1 t * overlap a b t)) := by
  let A := Current.mass (grad a)
  let B := 2 * A^2 * Current.mass (grad b) * Real.exp (-t)
  have low : ∀ᶠ r : ℝ in 𝓝 0, r*A < 1/2 :=
    (show Continuous (fun r => r*A) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have lim : Tendsto (fun r => r * B) (𝓝[>] 0) (𝓝 0) := by
    have h := (show Continuous (fun r => r * B) by fun_prop).tendsto (0:ℝ)
    rw [zero_mul] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds low,
    price_small fa fb (show 0 < 5 * (1/64:ℝ) by norm_num)] with r hr sm size
  have rp : 0 < r := hr
  have live := (price_ceiling (r := 1/64) le_rfl size).1
  have hz := response (ha := fa) (hb := fb) live
  let x := pair (fa.scale r) (fb.scale r)
  have e := Overlap.uniform_error hz (fun j => by rw [init,if_pos rfl]) rp.le ha hb sep ht sm.le
  change ‖meanRow 1 x t / _ - _‖ ≤ _
  have eq : meanRow 1 x t / ((r^2 : ℝ):ℂ) - Complex.I / 2 * damp 1 t * overlap a b t =
      (meanRow 1 x t - Overlap.lead r a b t) / ((r^2 : ℝ):ℂ) := by
    have ne : (r:ℂ) ≠ 0 := by exact_mod_cast rp.ne'
    unfold Overlap.lead
    push_cast
    field_simp
  rw [eq,norm_div,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  apply (div_le_iff₀ (sq_pos_of_pos rp)).mpr
  exact e.trans_eq (by unfold B A; ring)

private def half (b : ℤ → ℂ) (j : ℤ) := (1/2:ℂ) * b j

private theorem half_eq (fb : Band (grad b)) : Band (grad (half b)) := by
  have eq : grad (half b) = fun p => (((1/2:ℝ)):ℂ) * grad b p := by
    funext p; simp [grad,half]; ring
  rw [eq]
  exact fb.scale _

/-- In the normalization ε(eₓ φ' + e_z cos x ψ') the vertical positive
row is ε ψ'/2. Project onto sin x after coasting for t. -/
theorem sine_limit (fa : Band (grad a)) (fb : Band (grad b))
    (ha : Rapid a) (hb : Rapid b) (sep : Apart a b) (ht : 0 ≤ t) :
    Tendsto (fun r : ℝ =>
      -(meanRow 1 (pair (fa.scale r) ((fb.scale (1/2)).scale r)) t).im / r^2) (𝓝[>] 0)
      (𝓝 (-(1/4:ℝ) * Real.exp (-t) * (overlap a b t).re)) := by
  have sep' : Apart a (half b) := by
    unfold half
    simpa only [one_mul] using sep.scale 1 (1/2)
  have l := overlap_limit fa (half_eq fb) ha (hb.scale _) sep' ht
  have half_pair (r : ℝ) : pair (fa.scale r) ((half_eq fb).scale r) =
      pair (fa.scale r) ((fb.scale (1/2)).scale r) := by
    apply Subtype.ext
    have eq : (fun p => (r:ℂ) * grad (half b) p) = fun p => (r:ℂ) * (((1/2:ℝ)):ℂ) * grad b p := by
      funext p; simp [grad,half]; ring
    simp only [pair,addKick,cargo,eq,mul_assoc]
  have ho : overlap a (half b) t = (1/2:ℂ) * overlap a b t := by
    rw [overlap,overlap,← tsum_mul_left]
    apply tsum_congr
    intro p; unfold half; ring
  have e := (Complex.continuous_im.continuousAt.tendsto.comp l).neg
  simp only [Function.comp_def,half_pair,Complex.div_ofReal_im,neg_div,ho] at e ⊢
  have eq : -(Complex.I / 2 * damp 1 t * (1/2 * overlap a b t)).im =
      -(1/4:ℝ) * Real.exp (-t) * (overlap a b t).re := by
    simp only [damp,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,
      Complex.one_im,neg_mul,one_mul]
    ring
  rw [eq] at e
  exact e

end
end APulso.Slice.Band
