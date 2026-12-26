import APulso.Overlap
import APulso.CurrentBound

/-! The first interaction is an overlap of heat evolutions. The full
transport equation differs by at most a cubic error on fixed intervals. -/

namespace APulso.Slice.Overlap
open Current Set Filter
open scoped Topology
noncomputable section

variable {a b : ℤ → ℂ} {r t T : ℝ} {z : ℤ → ℝ → ℂ}

def wind (r : ℝ) (a : ℤ → ℂ) (p : ℤ) := -Complex.I * r * grad a p
def free (r : ℝ) (b : ℤ → ℂ) (t : ℝ) (p : ℤ) :=
  damp (1+(p:ℝ)^2) t * (r * grad b p)
def lead (r : ℝ) (a b : ℤ → ℂ) (t : ℝ) :=
  Complex.I * (r:ℂ)^2 / 2 * damp 1 t * overlap a b t

theorem cost (hr : 0 ≤ r) (a : ℤ → ℂ) :
    Current.mass (wind r a) = r * Current.mass (grad a) := by
  unfold wind
  rw [scale_mass,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hr]

theorem free_cap (hr : 0 ≤ r) (hb : Rapid b) (ht : 0 ≤ t) (p : ℤ) :
    ‖free r b t p‖ ≤ r * Current.mass (grad b) := by
  rw [free,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
  exact (mul_le_of_le_one_left (by positivity) (damp_norm (by positivity) ht)).trans
    (mul_le_mul_of_nonneg_left (one_le_mass hb.grad _) hr)

private theorem first (r t : ℝ) (a b : ℤ → ℂ) :
    mix (wind r a) (free r b t) 0 t =
      -Complex.I * (r:ℂ)^2 * damp 1 t * overlap (grad a) (grad b) t := by
  rw [mix,overlap,← tsum_mul_left]
  apply tsum_congr
  intro p
  simp only [wind,free,zero_sub,Int.cast_neg,neg_sq]
  rw [show 2*(p:ℝ)^2 = (p:ℝ)^2 + (p:ℝ)^2 by ring,damp_add,damp_add]
  ring

theorem lead_rate (ha : Rapid a) (hb : Rapid b) (r : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (lead r a b)
      (-lead r a b t + mix (wind r a) (free r b t) 0 t) (Ici t) t := by
  apply (((damp_deriv 1 t).hasDerivWithinAt.const_mul (Complex.I * (r:ℂ)^2 / 2)).mul
    (rate ha hb ht)).congr_deriv
  rw [first,lead,Complex.ofReal_one]
  ring

/-- A uniform bound on the entire vertical field, row by row, suffices
to control the feedback into the measured mean. -/
private theorem remainder (hz : Current z (wind r a) 1)
    (init : ∀ j, z j 0 = r * grad b j) (hr : 0 ≤ r) (hb : Rapid b)
    (small : r * Current.mass (grad a) * T ≤ 1/2) (ht : t ∈ Icc 0 T) :
    ‖mix (wind r a) (fun j => z j t) 0 t - mix (wind r a) (free r b t) 0 t‖ ≤
      (r * Current.mass (grad a)) *
        (r * Current.mass (grad a) * (2*(r * Current.mass (grad b))) * T) := by
  let A := r * Current.mass (grad a)
  let B := r * Current.mass (grad b)
  have an : 0 ≤ A := mul_nonneg hr (mass_nn _)
  have bn : 0 ≤ B := mul_nonneg hr (mass_nn _)
  have cap (i : ℤ) (s : ℝ) (hs : s ∈ Icc 0 T) : ‖z i s‖ ≤ 2*B := by
    apply hz.cap_small zero_le_one (by rw [cost hr]; exact small) _ i hs
    intro j
    rw [init,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (one_le_mass hb.grad _) hr
  have gap (i : ℤ) : ‖z i t - free r b t i‖ ≤ A * (2*B) * T := by
    have e := hz.heat_error zero_le_one ht cap i
    rw [init,cost hr] at e
    exact e.trans (mul_le_mul_of_nonneg_left ht.2 (by change 0 ≤ A * (2*B); positivity))
  have e := (mix_bound hz.rapid ht.1 gap 0).2
  rw [cost hr] at e
  apply le_trans _ e
  have w := (mix_bound hz.rapid ht.1 (fun j => cap j t ht) 0).1
  have v := (mix_bound hz.rapid ht.1 (free_cap hr hb ht.1) 0).1
  unfold mix
  rw [← w.tsum_sub v]
  simp only [mul_sub,le_refl]

/-- The leading term captures the actual mean with an explicit error
of order r³, at every frequency scale in the two profiles. -/
theorem error (hz : Current z (wind r a) 1)
    (init : ∀ j, z j 0 = r * grad b j) (hr : 0 ≤ r) (ha : Rapid a) (hb : Rapid b)
    (sep : Apart a b) (ht : 0 ≤ t) (small : r * Current.mass (grad a) * t ≤ 1/2) :
    ‖z 0 t - lead r a b t‖ ≤
      r^3 * (2 * Current.mass (grad a)^2 * Current.mass (grad b) * t^2) := by
  let v s := z 0 s - lead r a b s
  let d s := mix (wind r a) (fun j => z j s) 0 s - mix (wind r a) (free r b s) 0 s
  have law (s : ℝ) (hs : s ∈ Ico 0 t) :
      HasDerivWithinAt v (-((1:ℝ):ℂ) * v s + d s) (Ici s) s := by
    apply ((hz.law 0 s hs.1).sub (lead_rate ha hb r hs.1)).congr_deriv
    simp only [v,d,mix,Int.cast_zero,Complex.ofReal_one]
    ring
  have c : ContinuousOn v (Icc 0 t) :=
    ((hz.cont 0).mono Icc_subset_Ici_self).sub
      ((show Continuous (fun t => Complex.I * (r:ℂ)^2 / 2 * damp 1 t) by
        unfold damp; fun_prop).continuousOn.mul ((cont ha hb).mono Icc_subset_Ici_self))
  have e := damped zero_le_one ht c law
    (fun s hs => remainder hz init hr hb small (show s ∈ Icc 0 t from ⟨hs.1,hs.2.le⟩))
  have start0 : v 0 = 0 := by simp [v,lead,init,grad,start sep]
  rw [start0,mul_zero,sub_zero] at e
  exact e.trans_eq (by ring)


/-- Once the heat overlap is positive, its sign survives every higher
transport order for sufficiently small amplitude. -/
theorem visible (ha : Rapid a) (hb : Rapid b) (sep : Apart a b)
    (ht : 0 ≤ t) (pos : 0 < (overlap a b t).re) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z, Current z (wind r a) 1 →
      (∀ j, z j 0 = r * grad b j) → 0 < (z 0 t).im := by
  let A := Current.mass (grad a)
  let B := 2 * A^2 * Current.mass (grad b) * t^2
  let L := Real.exp (-t) * (overlap a b t).re / 2
  have lp : 0 < L := by unfold L; positivity
  have low : ∀ᶠ r : ℝ in 𝓝 0, r*A*t < 1/2 :=
    (show Continuous (fun r => r*A*t) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have high : ∀ᶠ r : ℝ in 𝓝 0, r*B < L :=
    (show Continuous (fun r => r*B) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using lp))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds low,
    mem_nhdsWithin_of_mem_nhds high] with r hr h1 h2 z hz init
  have rp : 0 < r := hr
  have e : ‖z 0 t - lead r a b t‖ ≤ r^3 * B := error hz init rp.le ha hb sep ht h1.le
  have gap := (abs_le.mp ((Complex.abs_im_le_norm _).trans e)).1
  rw [Complex.sub_im] at gap
  have eq : (lead r a b t).im = r^2 * L := by
    unfold lead damp L
    rw [div_eq_mul_inv,show ((2:ℂ))⁻¹ = (((2:ℝ)⁻¹:ℝ):ℂ) by norm_num,
      ← Complex.ofReal_pow]
    simp only [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_mul,one_mul]
    ring
  rw [eq] at gap
  nlinarith only [gap,mul_lt_mul_of_pos_left h2 (sq_pos_of_pos rp)]

theorem late (ha : Rapid a) (hb : Rapid b) (positive : 0 < (a 0 * b 0).re) :
    ∀ᶠ t : ℝ in atTop, 0 < (overlap a b t).re :=
  (Complex.continuous_re.continuousAt.tendsto.comp (limit ha hb)).eventually (lt_mem_nhds positive)

end
end APulso.Slice.Overlap
