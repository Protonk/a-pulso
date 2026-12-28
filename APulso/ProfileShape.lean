import APulso.ReleaseProfile

/-! The possible shapes of a full limit at fixed fractions of the
remaining time. This does not assert that the limit exists. -/

namespace APulso.Release
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set Filter Real
open scoped Topology
noncomputable section

private theorem linear {A : ℝ → ℝ} (nn : ∀ x, 0 ≤ x → 0 ≤ A x)
    (add : ∀ x y, 0 ≤ x → 0 ≤ y → A (x+y) = A x + A y) {x : ℝ} (hx : 0 ≤ x) :
    A x = x * A 1 := by
  have mono {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) : A a ≤ A b := by
    have hb := sub_nonneg.mpr ab
    have eq := add a (b-a) ha hb
    rw [add_sub_cancel] at eq
    rw [eq]
    exact le_add_of_nonneg_right (nn _ hb)
  have scale (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : A (n*a) = n*A a := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul]
      have h := add 0 0 le_rfl le_rfl
      rw [add_zero] at h
      linarith
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add _ _ (by positivity) ha,ih,add_mul,one_mul]
  have nat (n : ℕ) : A n = n*A 1 := by simpa using scale n zero_le_one
  have pos := nn 1 zero_le_one
  by_contra ne
  have diff := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (A 1 / |A x - x*A 1|)
  have big := (div_lt_iff₀ diff).mp hn
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul] at big
  apply big.not_ge
  let m := ⌊(n:ℝ)*x⌋₊
  have lo : (m:ℝ) ≤ n*x := Nat.floor_le (by positivity)
  have hi : (n:ℝ)*x < m+1 := Nat.lt_floor_add_one _
  have lower := mono (Nat.cast_nonneg m) lo
  have upper := mono (by positivity : 0 ≤ (n:ℝ)*x) hi.le
  rw [nat,scale n hx] at lower
  rw [scale n hx,← Nat.cast_succ,nat,Nat.cast_succ] at upper
  exact abs_le.mpr ⟨by linarith only [lower,mul_le_mul_of_nonneg_right hi.le pos],
    by linarith only [upper,mul_le_mul_of_nonneg_right lo pos]⟩

private theorem classify {f : ℝ → ℝ}
    (range : ∀ b ∈ Ioc (0:ℝ) 1, f b ∈ Icc (0:ℝ) 1)
    (one : f 1 = 1)
    (mul : ∀ {b c : ℝ}, b ∈ Ioc (0:ℝ) 1 → c ∈ Ioc (0:ℝ) 1 → f (b*c) = f b * f c) :
    (∀ b ∈ Ioo (0:ℝ) 1, f b = 0) ∨
    ∃ α : ℝ, 0 ≤ α ∧ ∀ b ∈ Ioc (0:ℝ) 1, f b = b ^ α := by
  by_cases pos : ∀ b ∈ Ioc (0:ℝ) 1, 0 < f b
  · right
    let A := fun x => -log (f (exp (-x)))
    have mem {x : ℝ} (hx : 0 ≤ x) : exp (-x) ∈ Ioc (0:ℝ) 1 :=
      ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
    have nn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ A x := by
      have h := range _ (mem hx)
      exact neg_nonneg.mpr (log_nonpos h.1 h.2)
    have add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : A (x+y) = A x + A y := by
      unfold A
      rw [neg_add,exp_add,mul (mem hx) (mem hy),
        log_mul (pos _ (mem hx)).ne' (pos _ (mem hy)).ne',neg_add]
    refine ⟨A 1,nn _ zero_le_one,?_⟩
    intro b hb
    have eq := linear nn add (neg_nonneg.mpr (log_nonpos hb.1.le hb.2))
    change -log (f (exp (- -log b))) = -log b * A 1 at eq
    rw [neg_neg,exp_log hb.1,neg_mul,neg_inj] at eq
    rw [rpow_def_of_pos hb.1,← eq,exp_log (pos _ hb)]
  left
  push Not at pos
  obtain ⟨a,ha,small⟩ := pos
  have zero := le_antisymm small (range _ ha).1
  intro b hb
  have mem (n : ℕ) : b^n ∈ Ioc (0:ℝ) 1 :=
    ⟨pow_pos hb.1 _,pow_le_one₀ hb.1.le hb.2.le⟩
  have pow (n : ℕ) : f (b^n) = (f b)^n := by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ,mul (mem n) ⟨hb.1,hb.2.le⟩,ih,pow_succ]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ha.1 hb.2
  have ratio : b^n / a ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos (mem n).1 ha.1,(div_le_one ha.1).mpr hn.le⟩
  have eq := mul ha ratio
  rw [mul_div_cancel₀ _ ha.1.ne',zero,zero_mul,pow] at eq
  exact of_not_not fun h => (pow_ne_zero n h) eq

/-- At nonzero fractions there is only the immediate drop or a
nonnegative power. The value at the horizon is a separate limit. -/
theorem profile_shape {g u : ℝ → State} {H : ℝ} (hH : 0 < H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (earlier : ∀ s ∈ Ico 0 H, Arc u (fun x => (g x).val) 0 s)
    {f : ℝ → ℝ} (profile : ∀ a ∈ Ioc (0:ℝ) 1,
      Tendsto (fun s => reading u (cut H a s) s) (𝓝[<] H) (𝓝 (f a))) :
    f 1 = 1 ∧ ((∀ b ∈ Ioo (0:ℝ) 1, f b = 0) ∨
      ∃ α : ℝ, 0 ≤ α ∧ ∀ b ∈ Ioc (0:ℝ) 1, f b = b ^ α) := by
  have one : f 1 = 1 := by
    apply tendsto_nhds_unique (profile 1 ⟨zero_lt_one,le_rfl⟩)
    have eq (s : ℝ) : reading u (cut H 1 s) s = 1 := by
      rw [cut,one_mul,sub_sub_cancel,reading,sub_self,coastValue_of_live _ (flowPrefix _).zero_mem,
        show flowAction (u s) 0 = 0 from (flowPrefix _).action_zero,neg_zero,exp_zero,mul_one]
    simp_rw [eq]
    exact tendsto_const_nhds
  refine ⟨one,classify ?_ one (profile_mul hH cg earlier profile)⟩
  intro b hb
  apply isClosed_Icc.mem_of_tendsto (profile b hb)
  exact Eventually.of_forall fun s => stable_one.coast_range _ _

/-- Arrival controls every intermediate reading, even when the
fraction left changes with the release date. -/
theorem reached_profile {g u : ℝ → State} {H : ℝ} (hH : 0 < H)
    (hu : Arc u (fun x => (g x).val) 0 H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    {t : ℝ → ℝ} (mid : ∀ s ∈ Ico 0 H, t s ∈ Icc s H) :
    Tendsto (fun s => reading u (t s) s) (𝓝[<] H) (𝓝 1) := by
  refine (reached hu cg hH).squeeze' tendsto_const_nhds ?_
    (Eventually.of_forall fun s => (stable_one.coast_range (t s-s) (u s)).2)
  filter_upwards [Ico_mem_nhdsLT hH] with s hs
  have st := sub_nonneg.mpr (mid s hs).1
  have le := sub_le_sub_right (mid s hs).2 s
  by_cases live : H-s ∈ (flowPrefix (u s)).attained
  · have part := (exactWeight (u s)).live_prefix st le live
    have act := (flowPrefix (u s)).mono part live le
    rw [reading,reading,coastValue_of_live _ live,coastValue_of_live _ part,mul_one,mul_one]
    exact exp_le_exp.mpr (neg_le_neg act)
  rw [reading,coastValue_of_dead _ live]
  exact (stable_one.coast_range _ _).1

end
end APulso.Release
