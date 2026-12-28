import APulso.HelpSigns

/-! Prepare the pairs from the inside out. Leave each one at a point
of its circle where a small turn can give either sign. Later we use
the pairs in reverse order. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open APulso.Brocot Set Filter Topology
noncomputable section

variable {p : Profile} {m n : ℕ}

def pivot (m : ℕ) := (-Complex.I)^(m+1)

theorem pivot_norm (m : ℕ) : ‖pivot m‖ = 1 := by simp [pivot,norm_pow]
theorem pivot_ne (m : ℕ) : pivot m ≠ 0 := by simp [pivot]

def point (p : Profile) (m : ℕ) := pivot m * p.c (-((m+1:ℕ):ℤ))

structure Ready (p : Profile) (n : ℕ) : Prop where
  core : p.Agrees 1
  quiet : ∀ m < n, p.order m 0 = 0
  free : ∀ m, 2 ≤ m → m < n →
    p.c (m+1:ℕ) = -p.c (-((m+1:ℕ):ℤ)) ∧ 0 < (p.point m).im

theorem Ready.keep (h : p.Ready n) (hm : 2 ≤ m) (mn : m ≤ n) (w : ℂ) :
    (p.edit (m+1) w).Ready m := by
  refine ⟨h.core.edit (by omega) w,fun l hl =>
    (p.lower_orders _ _ _ hl).trans (h.quiet l (by omega)),?_⟩
  intro l lo hi
  unfold point
  rw [p.unchanged _ (by omega),p.unchanged _ (by omega)]
  exact h.free l lo (by omega)

theorem prepare (hn : 2 ≤ n) :
    ∃ p : Profile, p.width ≤ n ∧ p.Ready n ∧
      ∀ t, 0 ≤ t → (p.coast t).val (V 0) = ((core 1).coast t).val (V 0) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : (core 1).Agrees 1 := fun _ _ => rfl
    refine ⟨core 1,le_rfl,⟨h,?_,by intros; omega⟩,fun _ _ => rfl⟩
    intro i hi
    interval_cases i
    · exact h.quiet.1
    · exact h.quiet.2
  | succ n hn ih =>
    obtain ⟨p,width,h,film⟩ := ih
    let z := p.arc n 0
    have keep := h.keep hn le_rfl z
    have center : p.c 0 = 1 := by simp [h.core.occupied]
    refine ⟨p.vary n 0,max_le (by omega) le_rfl,⟨keep.core,?_,?_⟩,
      fun t ht => (p.edit_film _ _ t ht).trans (film t ht)⟩
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact keep.quiet i lt
      exact p.vary_order _ (by simp [center]) 0
    intro i lo hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact keep.free i lo lt
    have l : (p.vary i 0).c (-((i+1:ℕ):ℤ)) = p.arc i 0 := by
      rw [vary,edit]
      simp only [p.off (-((i+1:ℕ):ℤ)) (by omega),if_true,
        if_neg (show -((i+1:ℕ):ℤ) ≠ ((i+1:ℕ):ℤ) by omega)]
      ring
    have r : (p.vary i 0).c (i+1:ℕ) = -p.arc i 0 := by
      rw [vary,edit]
      simp only [p.off (i+1:ℕ) (by omega),if_true,
        if_neg (show ((i+1:ℕ):ℤ) ≠ -((i+1:ℕ):ℤ) by omega)]
      ring
    rw [point,l,r]
    simp only [true_and]
    unfold arc
    simp only [center,star_one,one_mul,zero_sub,pivot,
      mul_div_cancel₀ _ (show (-Complex.I)^(i+1) ≠ 0 from pivot_ne i),
      Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_I_im,Complex.ofReal_re]
    apply Real.sqrt_pos_of_pos
    nlinarith [sq_abs (p.order i 0),abs_nonneg (p.order i 0)]

/-- Move the real projection by s along the upper semicircle. -/
def turn (z : ℂ) (s : ℝ) :=
  ((s : ℂ) + ((Real.sqrt (z.im^2 - s^2 - 2*z.re*s) - z.im : ℝ) : ℂ) * Complex.I)

theorem turn_cont (z : ℂ) (hz : 0 < z.im) : Tendsto (turn z) (𝓝 0) (𝓝 0) := by
  have h : Continuous (turn z) := by unfold turn; fun_prop
  have e : turn z 0 = 0 := by simp [turn,Real.sqrt_sq hz.le]
  exact e ▸ h.tendsto 0

theorem turn_length (z : ℂ) (hz : 0 < z.im) :
    ∀ᶠ s in 𝓝 (0:ℝ), ‖z + turn z s‖ = ‖z‖ := by
  have c : Continuous (fun s : ℝ => z.im^2 - s^2 - 2*z.re*s) := by fun_prop
  filter_upwards [c.continuousAt (x := 0) |>.eventually
    (lt_mem_nhds (show 0 < z.im^2 - (0:ℝ)^2 - 2*z.re*0 by simpa using sq_pos_of_pos hz))]
    with s hs
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,turn,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im]
  nlinarith [Real.sq_sqrt hs.le]

end
end APulso.Interference.Cosine.Profile
