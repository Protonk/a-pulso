import APulso.Arc

/-! A comparison of two attained directions can have zero limiting
response and still take a large positive value at one of the two dates.
Only the Hilbert space argument lives here. -/

namespace APulso.TerminalDigit
open Set Filter
open scoped Topology InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : ℝ → E} {T r : ℝ}

def unit (x : E) := ‖x‖⁻¹ • x

theorem unit_le (x : E) : ‖unit x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h,unit]
  rw [unit, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

def Settles (X : ℝ → E) (s T : ℝ) : Prop :=
  ∀ t ∈ Ico s T, ∃ L : ℝ, Tendsto (fun v => inner ℝ (X v) (unit (X t))) (𝓝[<] T) (𝓝 L)

def Large (X : ℝ → E) (T : ℝ) : Prop :=
  ∀ r < T, ∀ B : ℝ, ∃ t ∈ Ioo r T, B < ‖X t‖

def Vanishes (X : ℝ → E) (T : ℝ) (z : E) : Prop :=
  Tendsto (fun v => inner ℝ (X v) z) (𝓝[<] T) (𝓝 0)

def mix (x y : E) (c : ℝ) := (1/2 : ℝ) • (unit x - c • unit y)

theorem mix_le (x y : E) {c : ℝ} (small : |c| ≤ 1) : ‖mix x y c‖ ≤ 1 := by
  rw [mix,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have bd := norm_sub_le (unit x) (c • unit y)
  rw [norm_smul,Real.norm_eq_abs] at bd
  linarith only [bd,unit_le x,mul_le_one₀ small (norm_nonneg _) (unit_le y)]

theorem mix_bound {x y v : E} {c K : ℝ} (small : |c| ≤ 1)
    (a : |inner ℝ v (unit x)| ≤ K) (b : |inner ℝ v (unit y)| ≤ K) :
    |inner ℝ v (mix x y c)| ≤ K := by
  rw [mix,real_inner_smul_right,inner_sub_right,real_inner_smul_right,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have d := abs_sub (inner ℝ v (unit x)) (c * inner ℝ v (unit y))
  rw [abs_mul] at d
  linarith only [d,a,b,mul_le_of_le_one_left (abs_nonneg (inner ℝ v (unit y))) small]

theorem gain {c : ℝ} {x y : E} (small : |c| ≤ 1) (overlap : |inner ℝ (unit x) (unit y)| ≤ 1/4) :
    3/8 * ‖x‖ ≤ inner ℝ x (mix x y c) := by
  unfold mix
  have h : c * inner ℝ (unit x) (unit y) ≤ 1/4 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul small overlap (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have cross := mul_le_mul_of_nonneg_left h (norm_nonneg x)
  have self : ‖x‖ • unit x = x := by
    by_cases h : x = 0
    · simp [h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
  have diag : inner ℝ x (unit x) = ‖x‖ := by
    by_cases h : x = 0
    · simp [h]
    rw [unit,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h)]
  rw [mul_left_comm,← real_inner_smul_left,self] at cross
  rw [real_inner_smul_right,inner_sub_right,diag,real_inner_smul_right]
  linarith only [cross]

private theorem cancel {a b : ℝ} (h : |a| ≤ |b|) : ∃ c : ℝ, |c| ≤ 1 ∧ a = c * b := by
  by_cases e : b = 0
  · subst b
    exact ⟨0,by norm_num,by simpa using h⟩
  exact ⟨a/b, by rw [abs_div]; exact div_le_one_of_le₀ h (abs_nonneg _),
    (div_mul_cancel₀ a e).symm⟩

/-- One order or the other cancels the terminal response. Neither
the dates nor the lower bound in gain depend on this choice. -/
theorem cancel_pair {a b : ℝ} (fixed : Settles X r T) (ha : a ∈ Ico r T) (hb : b ∈ Ico r T) :
    ∃ t p c, ((t = a ∧ p = b) ∨ (t = b ∧ p = a)) ∧ |c| ≤ 1 ∧
      Vanishes X T (mix (X t) (X p) c) := by
  obtain ⟨L,fa⟩ := fixed a ha
  obtain ⟨M,fb⟩ := fixed b hb
  rcases le_total |L| |M| with low|low
  · obtain ⟨c,hc,eq⟩ := cancel low
    refine ⟨a,b,c,Or.inl ⟨rfl,rfl⟩,hc,?_⟩
    unfold Vanishes mix
    simp_rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right]
    simpa only [← eq,sub_self,mul_zero] using ((fa.sub (fb.const_mul c)).const_mul (1/2))
  obtain ⟨c,hc,eq⟩ := cancel low
  refine ⟨b,a,c,Or.inr ⟨rfl,rfl⟩,hc,?_⟩
  unfold Vanishes mix
  simp_rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right]
  simpa only [← eq,sub_self,mul_zero] using ((fb.sub (fa.const_mul c)).const_mul (1/2))

end
end APulso.TerminalDigit
