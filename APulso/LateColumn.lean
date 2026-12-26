import APulso.WhichWay

/-! For the actual coast, the difference between the limiting amplitude
and the current rescaled sine reading measures the remaining heat overlap
to second order. The estimate holds uniformly over the entire coast. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Filter Real
open scoped Topology
noncomputable section

variable {a b : ℤ → ℂ} {r t : ℝ}

private theorem center_error (fa : Band (grad a)) (fb : Band (grad b))
    (ha : Rapid a) (hb : Rapid b) (hr : 0 ≤ r) (small : r * Current.mass (grad a) ≤ 1/2)
    (live : 0 < observable (Band.pair (fa.scale r) (fb.scale r))) (ht : 0 ≤ t) :
    let x := Band.pair (fa.scale r) (fb.scale r)
    |r^2 * (((overlap a b 0).re - (overlap a b t).re) / 2) - sineMode.center x t| ≤
      r^3 * (2 * Current.mass (grad a)^2 * Current.mass (grad b)) := by
  intro x
  have hz := Band.response (ha := fa) (hb := fb) live
  have e := Overlap.uniform_error_from_start hz (fun j => by rw [Band.init,if_pos rfl])
    hr ha hb ht small
  let diff := meanRow 1 x t - (Overlap.lead r a b t - damp 1 t * Overlap.lead r a b 0)
  have eq : r^2 * (((overlap a b 0).re - (overlap a b t).re) / 2) - sineMode.center x t =
      exp t * diff.im := by
    simp only [diff,SlowMode.center,sineMode_signal,Complex.sub_im,Overlap.lead_im,
      damp,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,add_zero,neg_mul,one_mul,neg_zero,exp_zero,exp_neg]
    field_simp
    ring
  rw [eq,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm diff).trans e) (exp_pos t).le).trans_eq ?_
  rw [mul_left_comm,exp_neg,mul_inv_cancel₀ (exp_pos _).ne',mul_one]

/-- The initial overlap cancels between the two readings. The constant
modes contribute equally at time t and at infinity, so they drop out too. -/
theorem column_error (fa : Band (grad a)) (fb : Band (grad b))
    (ha : Rapid a) (hb : Rapid b) (hr : 0 ≤ r) (small : r * Current.mass (grad a) ≤ 1/2)
    (live : 0 < observable (Band.pair (fa.scale r) (fb.scale r))) (ht : 0 ≤ t) :
    let x := Band.pair (fa.scale r) (fb.scale r)
    |(sineMode.amplitude x - sineMode.center x t) -
        r^2 * (((overlap a b t).re - (a 0 * b 0).re) / 2)| ≤
      r^3 * (4 * Current.mass (grad a)^2 * Current.mass (grad b)) := by
  intro x
  let C := r^3 * (2 * Current.mass (grad a)^2 * Current.mass (grad b))
  have err {s : ℝ} (hs : 0 ≤ s) := center_error fa fb ha hb hr small live hs
  have lim := Complex.continuous_re.continuousAt.tendsto.comp (Overlap.limit ha hb)
  have h := ((((lim.const_sub (overlap a b 0).re).div_const 2).const_mul (r^2)).sub
    (sineMode.center_limit ((exactWeight x).global_of_pos live))).abs
  have tail : |r^2 * (((overlap a b 0).re - (a 0 * b 0).re) / 2) - sineMode.amplitude x| ≤ C :=
    le_of_tendsto h (eventually_atTop.mpr ⟨0,fun _ hs => err hs⟩)
  have eq : (sineMode.amplitude x - sineMode.center x t) -
      r^2 * (((overlap a b t).re - (a 0 * b 0).re) / 2) =
      (r^2 * (((overlap a b 0).re - (overlap a b t).re) / 2) - sineMode.center x t) -
      (r^2 * (((overlap a b 0).re - (a 0 * b 0).re) / 2) - sineMode.amplitude x) := by ring
  rw [eq]
  exact (abs_sub _ _).trans ((add_le_add (err ht) tail).trans_eq (by unfold C; ring))

/-- One column of the finite experiment matrix, including the amplitude
itself when t = 0. The wind and the vertical cargo both scale with r. -/
theorem column_limit (fa : Band (grad a)) (fb : Band (grad b))
    (ha : Rapid a) (hb : Rapid b) (ht : 0 ≤ t) :
    Tendsto (fun r : ℝ =>
      let x := Band.pair (fa.scale r) (fb.scale r)
      (sineMode.amplitude x - sineMode.center x t) / r^2) (𝓝[>] 0)
      (𝓝 (((overlap a b t).re - (a 0 * b 0).re) / 2)) := by
  let A := Current.mass (grad a)
  let B := 4 * A^2 * Current.mass (grad b)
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
    Band.price_small fa fb (show 0 < 5 * (1/64:ℝ) by norm_num)] with r hr sm size
  have rp : 0 < r := hr
  have live := (price_ceiling (r := 1/64) le_rfl size).1
  have e := column_error fa fb ha hb rp.le sm.le live ht
  rw [Real.norm_eq_abs,div_sub' (sq_pos_of_pos rp).ne',abs_div,abs_of_pos (sq_pos_of_pos rp)]
  apply (div_le_iff₀ (sq_pos_of_pos rp)).mpr
  exact e.trans_eq (by unfold B A; ring)

end
end APulso.Slice.Late
