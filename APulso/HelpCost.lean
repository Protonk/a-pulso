import APulso.HelpChoice

/-! A fixed change in the next derivative has an exact price.
A prescribed sign alone can be realized with an arbitrarily small
vertical profile, leaving the horizontal wind alone. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open APulso.Brocot Set Filter Topology
noncomputable section

variable (p : Profile) (n : ℕ)

theorem edit_bound (w : ℂ) :
    |(p.edit (n+1) w).order n 0 - p.order n 0| ≤ ‖p.c 0‖ * ‖w‖ := by
  rw [next_order,add_sub_cancel_left]
  simpa [norm_mul,norm_pow] using
    Complex.abs_re_le_norm (star (p.c 0) * ((-Complex.I)^(n+1) * w))

theorem price (δ : ℝ) : ‖p.correction n δ‖ = |δ| / ‖p.c 0‖ := by
  simp [correction,norm_pow]

/-- With only the five initial rows, the second derivative is negative.
The next pair can move it through zero at fixed magnitude. -/
theorem core_second (a : ℝ) : (core a).order 2 0 = -9*a^2 := by
  norm_num [order,terms_zero,terms_succ,layer_step,layer_zero,core,Complex.mul_re,Complex.mul_im]
  ring

theorem outer_pair (a : ℝ) (z : ℂ) :
    ((core a).edit 3 (a*z)).order 2 0 = a^2 * (-9 - z.im) := by
  rw [next_order _ 2,core_second]
  norm_num [core,Complex.mul_re,Complex.mul_im,show (-Complex.I)^3 = Complex.I by
    rw [pow_succ,neg_sq,Complex.I_sq]; ring]
  ring

def scale (s : ℝ) : Profile where
  c j := s * p.c j
  width := p.width
  off j h := by rw [p.off j h,mul_zero]

variable (s : ℝ)

theorem scale_edit (m : ℕ) (w : ℂ) :
    (p.edit m w).scale s = (p.scale s).edit m (s*w) := by
  unfold edit scale
  congr 1
  funext j
  simp only [mul_add,mul_sub,mul_ite,mul_zero]

theorem scale_core (h : p.Agrees 1) : (p.scale s).Agrees s := by
  intro j hj
  simp [scale,h j hj,core]

private theorem scale_layer (μ : ℝ) (j : ℤ) :
    (p.scale s).layer n μ j 0 = s * p.layer n μ j 0 := by
  induction n generalizing μ j with
  | zero => rw [layer_zero,layer_zero]; rfl
  | succ n ih =>
    rw [layer_step,layer_step,ih μ j,ih _ (j-1),ih _ (j+1)]
    ring

theorem scale_order : (p.scale s).order n 0 = s^2 * p.order n 0 := by
  have eq (m i j : ℕ) : (p.scale s).terms m i j 0 = s^2 * p.terms m i j 0 := by
    induction m generalizing i j with
    | zero =>
      simp only [terms_zero,scale_layer,star_mul',Complex.star_def,Complex.conj_ofReal]
      simp [Complex.mul_re,Complex.mul_im]
      ring
    | succ m ih =>
      simp only [terms_succ,ih,mul_add]
  exact eq n 0 0

/-- Any fixed nonnegative row weights can be used. Count one of each
conjugate pair and omit the unchanged horizontal shear. -/
def size (W : ℤ → ℝ) :=
  ∑ j ∈ Finset.Icc (-(p.width:ℤ)) p.width, W j * ‖p.c j‖

theorem scale_size (W : ℤ → ℝ) (hs : 0 < s) :
    (p.scale s).size W = s * p.size W := by
  simp only [size,scale,Finset.mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hs]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem vary_size (hw : p.width ≤ n) (W : ℤ → ℝ) {r : ℝ} (hr : |r| ≤ 1) :
    (p.vary n r).size W = (p.vary n 0).size W := by
  apply Finset.sum_congr rfl
  intro j _
  have h := p.vary_norm n hw hr (s := 0) (by simp) (V j)
  rw [state,state,Launch.row,Launch.row] at h
  have eq := congrArg (· ^ 2) h
  rw [Z_norm,Z_norm] at eq
  exact congrArg (W j * ·) ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq)

/-- The scale may depend on the number of derivatives, the weights
and the budget. It is chosen before the sign. -/
theorem small (hn : 2 ≤ n) (W : ℤ → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (b : Profile) (s : ℝ), b.width ≤ n ∧ 0 < s ∧ s < ε ∧
      ∀ r : ℝ, |r| ≤ 1 → let u := (b.vary n r).scale s
        u.Agrees s ∧ u.size W < ε ∧
        (∀ k, ‖u.state.val k‖ = ‖((b.vary n 0).scale s).state.val k‖) ∧
        (∀ t, 0 ≤ t → (u.coast t).val (V 0) = ((b.scale s).coast t).val (V 0)) ∧
        (∀ l < n, u.order l 0 = 0) ∧ u.order n 0 = s^2*r ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < gain (u.coast t) (V 0) ∧
          rowWork (u.coast t) (V (-1)) < 0 ∧
          (0 < r → u.HasDonor t) ∧ (r < 0 → ¬u.HasDonor t) := by
  obtain ⟨b,w,all⟩ := fixed_centre n one_pos hn
  let M := (b.vary n 0).size W
  let s := ε / (|M|+2)
  have hs : 0 < s := by unfold s; positivity
  have eq : s * (|M|+2) = ε := div_mul_cancel₀ _ (by positivity)
  have lt : s < ε := by nlinarith [abs_nonneg M]
  have cost : s * M < ε :=
    (mul_lt_mul_of_pos_left (by linarith [le_abs_self M] : M < |M|+2) hs).trans_eq eq
  refine ⟨b,s,w,hs,lt,?_⟩
  intro r hr
  obtain ⟨h,_,early,next,_⟩ := all r
  have five := (b.vary n r).scale_core s h
  have start (l) (hl : l < n) : ((b.vary n r).scale s).order l 0 = 0 := by
    rw [scale_order,early l hl,mul_zero]
  have hit : ((b.vary n r).scale s).order n 0 = s^2*r := by rw [scale_order,next]
  refine ⟨five,?_,?_,?_,start,hit,?_⟩
  · rw [scale_size _ _ _ hs,b.vary_size n w W hr]
    exact cost
  · intro k
    rw [vary,vary,scale_edit,scale_edit]
    apply edit_norm _ (by change b.width < n+1; omega) _ k
    rw [norm_mul,norm_mul,b.arc_norm n hr,b.arc_norm n (by simp)]
  · intro t ht
    rw [vary,scale_edit]
    exact edit_film _ _ _ _ ht
  · filter_upwards [decision n hs five start hit] with t o
    exact ⟨o.1,o.2.1,fun pos => o.2.2.1 (by positivity),
      fun neg => o.2.2.2 (mul_neg_of_pos_of_neg (by positivity) neg)⟩

end
end APulso.Interference.Cosine.Profile
