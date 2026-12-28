import APulso.AfterCore

/-! For a fixed central film, the marked neighbour must eventually
oppose the central row. The bound uses the initial size alone, even
when the other rows are infinite in number. -/

namespace APulso.Interference.Cosine.Contact
open APulso.Slice Set Real Filter
open Complex (I)
noncomputable section

variable {z : ℤ → ℝ → ℂ} {t T M B : ℝ}

private def neighbour (z : ℤ → ℝ → ℂ) (t : ℝ) := -I * layer z 0 2 (-1) t

private theorem neighbour_cont (h : Chain z 1 1 2 T) :
    ContinuousOn (neighbour z) (Icc 0 T) := (h.layer_cont 0 2 (-1)).const_mul _

private theorem neighbour_rate (h : Chain z 1 1 2 T) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (neighbour z)
      (-(scaled z (-2) t + scaled z 0 t)) (Ici t) t := by
  apply ((h.layer_rate 0 2 (-1) t ht).const_mul (-I)).congr_deriv
  rw [Chain.layer]
  norm_num [factor,scaled,layer]
  linear_combination (Chain.layer z 1 1 2 0 1 (-2) t + Chain.layer z 1 1 2 0 1 0 t) *
    Complex.I_sq

private theorem neighbour_bound (h : Chain z 1 1 2 T)
    (bound : ∀ j, ∀ t ∈ Icc 0 T, ‖scaled z j t‖ ≤ M)
    (ht : t ∈ Icc 0 T) : ‖neighbour z t‖ ≤ M + 2*M*t := by
  have start := bound (-1) 0 (left_mem_Icc.mpr (ht.1.trans ht.2))
  rw [scaled,layer_zero] at start
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (neighbour_cont h) (fun _ ht => neighbour_rate h ht)
    (B := fun s => M + 2*M*s) (B' := fun _ => 2*M) _ _ _ ht
  · simpa [neighbour,layer_zero] using start
  · intro s
    simpa using (((hasDerivAt_id' s).const_mul (2*M)).const_add M)
  intro s hs
  have mem : s ∈ Icc 0 T := ⟨hs.1,hs.2.le⟩
  rw [norm_neg,two_mul]
  exact (norm_add_le ..).trans (add_le_add (bound _ _ mem) (bound _ _ mem))

private theorem outer_bound (h : Chain z 1 1 2 T)
    (bound : ∀ j, ∀ t ∈ Icc 0 T, ‖scaled z j t‖ ≤ M)
    (ht : t ∈ Icc 0 T) : ‖scaled z (-2) t‖ ≤ exp (-t) * M := by
  let a := ((-2:ℤ):ℝ)^2
  have eq : a = 4 := by norm_num [a]
  have c : ContinuousOn (fun s => (exp (a*s) : ℂ) * scaled z (-2) s) (Icc 0 T) :=
    ContinuousOn.mul (by fun_prop) (scaled_cont h _)
  have g (s : ℝ) : HasDerivAt (fun u => exp (3*u) * M) (exp (3*s) * (3*M)) s := by
    apply ((((hasDerivAt_id' s).const_mul 3).exp).mul_const M).congr_deriv
    ring
  have start : ‖(exp (a*0) : ℂ) * scaled z (-2) 0‖ ≤ exp (3*0) * M := by
    simpa using bound (-2) 0 (left_mem_Icc.mpr (ht.1.trans ht.2))
  have cmp : ‖(exp (a*t) : ℂ) * scaled z (-2) t‖ ≤ exp (3*t) * M := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary c
      (fun _ ht => lifted_rate h (-2) ht) start g _ ht
    intro s hs
    have mem : s ∈ Icc 0 T := ⟨hs.1,hs.2.le⟩
    have nn := (norm_nonneg _).trans (bound 0 s mem)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left
      (scaled_source (bound _ _ mem) (bound _ _ mem) s) (exp_pos _).le).trans
    change exp (a*s) * _ ≤ _
    rw [← mul_assoc,← exp_add,eq,show 4*s + -s = 3*s by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [nn]) (exp_pos _).le
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le] at cmp
  apply le_of_mul_le_mul_left _ (exp_pos (a*t))
  rw [← mul_assoc,← exp_add,show a*t + -t = 3*t by rw [eq]; ring]
  exact cmp

private def test (z : ℤ → ℝ → ℂ) (t : ℝ) :=
  (star (scaled z 0 t) * neighbour z t).re

private theorem test_eq (z : ℤ → ℝ → ℂ) (t : ℝ) :
    test z t = exp (4*t) * order z 0 t := by
  simp only [test,scaled,neighbour,order,terms,layer,Chain.layer,
    one_mul,neg_one_mul,zero_mul,exp_zero,Complex.ofReal_one]
  rw [show 4*t=t+(t+(t+t)) by ring,show 2*t=t+t by ring]
  simp only [exp_add,exp_neg,← Complex.re_ofReal_mul,star_mul',Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_mul,Complex.ofReal_inv,map_inv₀]
  congr 1
  field_simp

private def centralRate (z : ℤ → ℝ → ℂ) (t : ℝ) :=
  -I * (exp (-t) : ℂ) * (scaled z (-1) t + scaled z 1 t)

private def drift (z : ℤ → ℝ → ℂ) (t : ℝ) :=
  (star (centralRate z t) * neighbour z t).re +
  (star (scaled z 0 t) * -scaled z (-2) t).re - ‖scaled z 0 t‖^2

private theorem test_rate (h : Chain z 1 1 2 T) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (test z) (drift z t) (Ici t) t := by
  have d : HasDerivWithinAt (scaled z 0) (centralRate z t) (Ici t) t := by
    simpa [centralRate] using scaled_rate h 0 ht
  have dc := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t d
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
    (dc.mul (neighbour_rate h ht))).congr_deriv
  change (star (centralRate z t) * neighbour z t +
    star (scaled z 0 t) * -(scaled z (-2) t + scaled z 0 t)).re = _
  simp [drift,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
  ring

private theorem product_le {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    (star a * b).re ≤ A * B := by
  apply ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
  rw [norm_mul,norm_star]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

private theorem drift_bound (h : Chain z 1 1 2 T)
    (bound : ∀ j, ∀ t ∈ Icc 0 T, ‖scaled z j t‖ ≤ M)
    (ht : t ∈ Icc 0 T) :
    drift z t ≤ (3+4*t) * exp (-t) * M^2 - ‖scaled z 0 t‖^2 := by
  have d : ‖centralRate z t‖ ≤ exp (-t) * (2*M) :=
    scaled_source (bound _ _ ht) (bound _ _ ht) t
  have outer : ‖-scaled z (-2) t‖ ≤ exp (-t) * M := by
    rw [norm_neg]; exact outer_bound h bound ht
  unfold drift
  apply sub_le_sub_right
  apply (add_le_add (product_le d (neighbour_bound h bound ht))
    (product_le (bound 0 _ ht) outer)).trans_eq
  ring

/-- Charge an exponentially decreasing error to the central row. -/
theorem contact_allowance (h : Chain z 1 1 2 T) (ht : 0 ≤ T)
    (bound : ∀ j, ∀ t ∈ Icc 0 T, ‖scaled z j t‖ ≤ M)
    {δ A : ℝ} (ha : 0 ≤ A) (lower : ∀ t ∈ Icc 0 T, δ ≤ ‖scaled z 0 t‖^2 + A*exp (-t)) :
    exp (4*T) * order z 0 T ≤ 8*M^2 + A - δ*T := by
  let p := fun s => 8*M^2 + A - δ*s - ((7+4*s)*M^2+A)*exp (-s)
  have dp (s : ℝ) : HasDerivAt p ((3+4*s)*exp (-s)*M^2 + A*exp (-s) - δ) s := by
    have ds := hasDerivAt_id' s
    apply (((ds.const_mul δ).const_sub (8*M^2 + A)).sub
      (((((ds.const_mul 4).const_add 7).mul_const (M^2)).add_const A).mul (ds.neg.exp))).congr_deriv
    simp only [Pi.neg_apply]
    ring
  have ct : ContinuousOn (test z) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn
      ((Complex.conjCLE.continuous.comp_continuousOn (scaled_cont h 0)).mul (neighbour_cont h))
  have start : test z 0 ≤ p 0 := by
    have zero := left_mem_Icc.mpr ht
    apply (product_le (bound 0 0 zero) (neighbour_bound h bound zero)).trans_eq
    simp [p]
    ring
  have cmp (s) (hs : s ∈ Ico 0 T) : drift z s ≤ (3+4*s)*exp (-s)*M^2 + A*exp (-s) - δ := by
    have mem : s ∈ Icc 0 T := ⟨hs.1,hs.2.le⟩
    exact (drift_bound h bound mem).trans (by linarith only [lower s mem])
  rw [← test_eq]
  have endpt := image_le_of_deriv_right_le_deriv_boundary ct
    (fun _ hs => test_rate h hs) start (by unfold p; fun_prop)
    (fun s _ => (dp s).hasDerivWithinAt) cmp (right_mem_Icc.mpr ht)
  exact endpt.trans (sub_le_self _ (by positivity))

/-- A persistent lower bound on the rescaled central power forces a
linear decrease up to a bounded error. No other row is prescribed. -/
theorem contact_bound (h : Chain z 1 1 2 T) (ht : 0 ≤ T)
    (bound : ∀ j, ∀ t ∈ Icc 0 T, ‖scaled z j t‖ ≤ M)
    {δ : ℝ} (lower : ∀ t ∈ Icc 0 T, δ ≤ ‖scaled z 0 t‖^2) :
    exp (4*T) * order z 0 T ≤ 8*M^2 - δ*T := by
  simpa using contact_allowance h ht bound (δ := δ) (A := 0) le_rfl
    (fun s hs => by simpa using lower s hs)

/-- A common deadline for all chains with an initial size bound and a
floor on the magnitude of the central row. Its phase need not be known. -/
theorem late_contact_of_floor (h : Chain z 1 1 2 T)
    (cap : ∃ C, ∀ j, ∀ t ∈ Icc 0 T, ‖z j t‖ ≤ C)
    (initial : ∀ j, ‖z j 0‖ ≤ B)
    (floor : ∀ t ∈ Icc 0 T, 3/4 ≤ ‖scaled z 0 t‖)
    (late : 128 * (exp 4 * (2*B))^2 / 9 < T) : order z 0 T < 0 := by
  have ht : 0 ≤ T := le_trans (by positivity) late.le
  have low (s) (hs : s ∈ Icc 0 T) : 9/16 ≤ ‖scaled z 0 s‖^2 :=
    (show (9:ℝ)/16 = (3/4:ℝ)^2 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) (floor s hs) 2)
  have b := contact_bound h ht (fun j _ => scaled_bound h cap initial j) low
  exact neg_of_mul_neg_right (b.trans_lt (by linarith only [late])) (exp_pos _).le

theorem late_contact_uniform (h : Chain z 1 1 2 T)
    (cap : ∃ C, ∀ j, ∀ t ∈ Icc 0 T, ‖z j t‖ ≤ C)
    (initial : ∀ j, ‖z j 0‖ ≤ B)
    (film : ∀ t ∈ Icc 0 T, z 0 t = (Profile.core 1).z 0 t)
    (late : 128 * (exp 4 * (2*B))^2 / 9 < T) : order z 0 T < 0 := by
  apply late_contact_of_floor h cap initial _ late
  intro s hs
  rw [scaled_eq,film _ hs,← scaled_eq]
  exact (Core.lower hs.1).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem late_contact (law : ∀ T, 0 ≤ T → Chain z 1 1 2 T)
    (cap : ∀ T, 0 ≤ T → ∃ B, ∀ j, ∀ t ∈ Icc 0 T, ‖z j t‖ ≤ B)
    (film : ∀ t, 0 ≤ t → z 0 t = (Profile.core 1).z 0 t) :
    ∀ᶠ t in atTop, order z 0 t < 0 := by
  obtain ⟨B,b⟩ := cap 0 le_rfl
  filter_upwards [eventually_gt_atTop (128 * (exp 4 * (2*B))^2 / 9),eventually_ge_atTop 0]
    with t late ht
  exact late_contact_uniform (law t ht) (cap t ht)
    (fun j => b j 0 ⟨le_rfl,le_rfl⟩) (fun s hs => film s hs.1) late

end
end APulso.Interference.Cosine.Contact
