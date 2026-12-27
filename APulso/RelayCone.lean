import APulso.Relay

/-! To keep each row and its difference from the next nonnegative,
bound the possible negative parts of both families at once. -/

namespace APulso.Relay
open Set Filter Topology
noncomputable section

private theorem improve {f r : ℝ → ℝ} {a R ε : ℝ}
    (hc : ContinuousOn f (Icc 0 ε)) (hz : f 0 = 0) (hr : 0 < R)
    (hd : ∀ t ∈ Ico (0:ℝ) ε, HasDerivWithinAt f (r t) (Ici t) t)
    (hs : ∀ t ∈ Ico (0:ℝ) ε, -(a+8)*(R/2)*Real.exp (8*t) < r t + a*f t) :
    ∀ t ∈ Icc (0:ℝ) ε, -(R/2)*Real.exp (8*t) ≤ f t := by
  have hb (x : ℝ) : HasDerivAt (fun t : ℝ => R/2 * Real.exp (8*t))
      (R/2 * (Real.exp (8*x)*8)) x := by
    simpa using (((hasDerivAt_id' x).const_mul (8:ℝ)).exp.const_mul (R/2))
  have h := image_le_of_deriv_right_lt_deriv_boundary (f' := fun t => -r t)
    hc.neg (fun t ht => (hd t ht).neg) (by simp [hz]; positivity) hb (by
      intro t ht he
      simp only [Pi.neg_apply] at he
      linarith [hs t ht, congrArg (fun y : ℝ => a*y) he])
  intro t ht
  simpa only [neg_mul, neg_le, Pi.neg_apply] using h ht

private theorem source_bound {x E R y z w : ℝ} (hx : 0 ≤ x) (he : 0 ≤ E)
    (he1 : E ≤ 1) (hr : 0 < R) (hy : -R ≤ y) (hz : -R ≤ z) (hw : -R ≤ w) :
    -(1+x^2+8)*(R/2) < E*y + (2*x+1-E)*z + E*w := by
  have h := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*x+1-E by linarith)
  have h' := mul_le_mul_of_nonneg_left hy he
  have h'' := mul_le_mul_of_nonneg_left hw he
  nlinarith [mul_nonneg (sq_nonneg (x-2)) hr.le, mul_le_mul_of_nonneg_right he1 hr.le]

private theorem cone_aux (b : ℕ → ℝ → ℝ)
    (ho : ∀ j, b (j+1) 0 = 0)
    (hc : ∀ j, ContinuousOn (b j) (Icc 0 1))
    (hd : ∀ j : ℕ, ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt (b (j+1))
      (-(1+((j:ℝ)+1)^2)*b (j+1) t + Real.exp (-t)*(b j t - b (j+1+1) t)) (Ici t) t)
    {ε : ℝ} (he : ε ≤ 1) (h0 : ∀ t ∈ Icc (0:ℝ) ε, 0 < b 0 t - b 1 t)
    {R : ℝ} (hr : 0 < R)
    (bound : ∀ j : ℕ, ∀ t ∈ Icc (0:ℝ) ε, -(R)*Real.exp (8*t) ≤ b (j+1) t ∧
      -(R)*Real.exp (8*t) ≤ b j t - b (j+1) t) :
    ∀ j : ℕ, ∀ t ∈ Icc (0:ℝ) ε, -(R/2)*Real.exp (8*t) ≤ b (j+1) t ∧
      -(R/2)*Real.exp (8*t) ≤ b j t - b (j+1) t := by
  have sub : Icc (0:ℝ) ε ⊆ Icc 0 1 := Icc_subset_Icc_right he
  have sub' : Ico (0:ℝ) ε ⊆ Ico 0 1 := fun _ h => ⟨h.1,h.2.trans_le he⟩
  intro j
  have hb := improve (a := 1+((j:ℝ)+1)^2) ((hc (j+1)).mono sub) (ho j) hr
    (fun t ht => hd j t (sub' ht)) (by
      intro t ht
      have ht' : t ∈ Icc (0:ℝ) ε := ⟨ht.1,ht.2.le⟩
      have l := add_le_add (bound j t ht').2 (bound (j+1) t ht').2
      have r := mul_le_mul_of_nonneg_left l (Real.exp_pos (-t)).le
      have v := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
      have p : 0 < R * Real.exp (8*t) := by positivity
      nlinarith only [r, mul_le_mul_of_nonneg_right v p.le, p,
        mul_nonneg (sq_nonneg ((j:ℝ)+1)) p.le])
  intro t ht
  refine ⟨hb t ht, ?_⟩
  cases j with
  | zero => exact le_trans (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)) (h0 t ht).le
  | succ j =>
    apply improve (a := 1+((j:ℝ)+1)^2) (((hc (j+1)).sub (hc (j+1+1))).mono sub)
      (by simp [ho]) hr (fun x hx => (hd j x (sub' hx)).sub (hd (j+1) x (sub' hx))) _ t ht
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) ε := ⟨hx.1,hx.2.le⟩
    have v := source_bound (x := (j:ℝ)+1) (by positivity) (Real.exp_pos (-x)).le
      (y := b j x - b (j+1) x) (z := b (j+1+1) x) (w := b (j+1+1+1) x)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1))
      (mul_pos hr (Real.exp_pos (8*x)))
      (by rw [← neg_mul]; exact (bound j x hx').2)
      (by rw [← neg_mul]; exact (bound (j+1) x hx').1)
      (by rw [← neg_mul]; exact (bound (j+2) x hx').1)
    simp only [Nat.cast_add,Nat.cast_one, Pi.sub_apply]
    linarith only [v]

private theorem strict_row {f r : ℝ → ℝ} {ε t : ℝ}
    (hc : ContinuousOn f (Icc 0 ε)) (hr : ContinuousOn r (Icc 0 ε))
    (hn : ∀ s ∈ Icc (0:ℝ) ε, 0 ≤ f s)
    (hd : ∀ s ∈ Ico (0:ℝ) ε, HasDerivWithinAt f (r s) (Ici s) s)
    (ht : t ∈ Ioo (0:ℝ) ε) (hp : f t = 0 → 0 < r t) : 0 < f t := by
  by_contra! h
  have hz := le_antisymm h (hn t ⟨ht.1.le,ht.2.le⟩)
  have ct := hr.continuousAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨a,ha,ha'⟩ := exists_between (hp hz)
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (ct.eventually (lt_mem_nhds ha'))
  let s := max 0 (t-δ/2)
  have hs : 0 ≤ s := le_max_left ..
  have st : s < t := max_lt ht.1 (by linarith)
  have sub : Icc s t ⊆ Icc 0 ε := Icc_subset_Icc hs ht.2.le
  have db (x : ℝ) : HasDerivAt (fun y : ℝ => -a*(y-s)) (-a) x := by
    simpa using (((hasDerivAt_id' x).sub_const s).const_mul (-a))
  have hf := image_le_of_deriv_right_lt_deriv_boundary (f' := fun x => -r x)
    (hc.mono sub).neg (fun x hx => (hd x ⟨hs.trans hx.1,hx.2.trans ht.2⟩).neg)
    (by simpa using hn s (sub ⟨le_rfl,st.le⟩)) db (by
      intro x hx _
      apply neg_lt_neg
      apply hb
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [hx.1,hx.2,show t-δ/2 ≤ s from le_max_right ..])
  have z := hf (show t ∈ Icc s t from ⟨st.le,le_rfl⟩)
  rw [Pi.neg_apply,hz,neg_zero] at z
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (sub_pos.mpr st)).not_ge z

/-- A short interval shared by the entire infinite chain. -/
theorem relay_cone (b : ℕ → ℝ → ℝ)
    (b_zero : b 0 0 = 1/2)
    (b_opening : ∀ j, b (j+1) 0 = 0)
    (b_cont : ∀ j, ContinuousOn (b j) (Icc 0 1))
    (b_bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ j : ℕ, ∀ t ∈ Icc (0:ℝ) 1, |b j t| ≤ L)
    (b_rate : ∀ j : ℕ, ∀ {t : ℝ}, t ∈ Ico (0:ℝ) 1 → HasDerivWithinAt (b (j+1))
      (-(1+((j:ℝ)+1)^2)*b (j+1) t + Real.exp (-t)*(b j t - b (j+1+1) t)) (Ici t) t) :
    ∃ ε ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioo 0 ε, ∀ j : ℕ, 0 < b j t := by
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp
    (((b_cont 0).sub (b_cont 1)).continuousWithinAt (show (0:ℝ) ∈ Icc 0 1 by simp)) (1/2) (by norm_num)
  let ε := min 1 (δ/2)
  have ep : 0 < ε := by unfold ε; positivity
  have he : ε ≤ 1 := min_le_left ..
  have sub : Icc (0:ℝ) ε ⊆ Icc 0 1 := Icc_subset_Icc_right he
  have h0 : ∀ t ∈ Icc (0:ℝ) ε, 0 < b 0 t - b 1 t := by
    intro t ht
    have h := hc (sub ht) (by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_right 1 (δ/2)).trans_lt (by linarith)))
    rw [Real.dist_eq,abs_lt,Pi.sub_apply,Pi.sub_apply,b_zero,b_opening] at h
    linarith [h.1]
  obtain ⟨L,hL,hl⟩ := b_bound
  let R (n : ℕ) := (2*L+1)*(1/2:ℝ)^n
  have hp (n : ℕ) : 0 < R n := by unfold R; positivity
  have lo (n : ℕ) : ∀ j : ℕ, ∀ t ∈ Icc (0:ℝ) ε, -(R n)*Real.exp (8*t) ≤ b (j+1) t ∧
      -(R n)*Real.exp (8*t) ≤ b j t - b (j+1) t := by
    induction n with
    | zero =>
      intro j t ht
      have h := abs_le.mp (hl j t (sub ht))
      have g := abs_le.mp (hl (j+1) t (sub ht))
      have w := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr
        (show 0 ≤ 8*t by linarith [ht.1])) (hp 0).le
      simp only [R,pow_zero,mul_one] at w ⊢
      constructor <;> linarith
    | succ n ih =>
      rw [show R (n+1) = R n / 2 by unfold R; rw [pow_succ]; ring]
      exact cone_aux b b_opening b_cont (fun j t ht => b_rate j ht) he h0 (hp n) ih
  have lim : Tendsto R atTop (𝓝 0) := by
    simpa [R] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul (2*L+1)
  have nn (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) ε) :
      0 ≤ b (j+1) t ∧ 0 ≤ b j t - b (j+1) t := by
    have h : Tendsto (fun n => -(R n)*Real.exp (8*t)) atTop (𝓝 0) := by
      simpa using lim.neg.mul_const (Real.exp (8*t))
    exact ⟨le_of_tendsto h (Eventually.of_forall fun n => (lo n j t ht).1),
      le_of_tendsto h (Eventually.of_forall fun n => (lo n j t ht).2)⟩
  refine ⟨ε,⟨ep,he⟩,?_⟩
  intro t ht j
  have ht' : t ∈ Icc (0:ℝ) ε := ⟨ht.1.le,ht.2.le⟩
  induction j with
  | zero => linarith [(nn 0 t ht').1,h0 t ht']
  | succ j =>
    apply strict_row ((b_cont (j+1)).mono sub) _ (fun s hs => (nn j s hs).1)
      (fun s hs => b_rate j ⟨hs.1,hs.2.trans_le he⟩) ht
    · intro hz
      rw [hz,mul_zero,zero_add]
      exact mul_pos (Real.exp_pos _) (by linarith [(nn (j+1) t ht').2])
    · have c := fun i => (b_cont i).mono sub
      exact ((c _).const_mul _).add ((show ContinuousOn (fun s : ℝ => Real.exp (-s))
        (Icc 0 ε) by fun_prop).mul ((c _).sub (c _)))

end
end APulso.Relay
