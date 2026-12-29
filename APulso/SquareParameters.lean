import APulso.SquareScreenBase
import APulso.SquareLong

/-! Choose the two frequency scales and the common multiplier in the
radius before specifying the forbidden budget, local comparison or
minimum frequency. Only the initial local constant needs to grow later. -/

namespace APulso.SquareParameters
noncomputable section

/-- The same radius multiplier works for every later choice of A, L and N. -/
structure Uniform (E α ε α₀ β δ a b T : ℝ) : Prop where
  rise : α < α₀
  upper : α₀ < 1
  mid : α < β
  loss : 0 < δ
  ha : 0 < a
  hb : 0 < b
  ht : 2 ≤ T
  cover : b ≤ T * a^2
  large : 36 * Real.sqrt (2/α) ≤ T * a^((7:ℝ)/4)
  room : δ < 7/10
  share : β ≤ (1-10*δ/7)*α₀
  later : ∀ A L N : ℝ, 0 ≤ A → 0 ≤ L → 0 ≤ N →
    ∃ K : ℝ, 0 < K ∧ L < K - 4*A ∧ α ≤ (1-4*A/K)*β ∧
      SquareScreen.cost K N a E (SquareLong.cost α₀ b) (64/α/T^3) ε ≤ δ

variable {E α ε α₀ β a r : ℝ}

private theorem low (hE : 0 ≤ E) (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ Real.sqrt 26 * a^((7:ℝ)/2) * E^((3:ℝ)/2) ≤ r := by
  let z := Real.sqrt 26 * E^((3:ℝ)/2)
  have hz : 0 ≤ z := by unfold z; positivity
  have hw : 0 < r / (z+1) := by positivity
  refine ⟨(r / (z+1))^((2:ℝ)/7), by positivity, ?_⟩
  rw [← Real.rpow_mul hw.le, show (2:ℝ)/7 * (7/2) = 1 by norm_num, Real.rpow_one,
    mul_right_comm]
  change z * (r / (z+1)) ≤ r
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

private theorem afford {z R : ℝ} (hr : 0 < r) (hp : 0 < R) (h : z/r ≤ R) :
    z/R ≤ r := by
  rw [div_le_iff₀ hp, mul_comm]
  exact (div_le_iff₀ hr).mp h

private theorem high (h : 0 < α₀) (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ SquareLong.cost α₀ b ≤ r := by
  let z := 2 * Real.sqrt 2 * Real.sqrt SquareLong.surface / (Real.sqrt α₀ * α₀)
  let w := z/r + 1
  have hz : 0 ≤ z := by unfold z; positivity
  have hw : 0 < w := by unfold w; positivity
  refine ⟨w^((8:ℝ)/7), by positivity, ?_⟩
  rw [SquareLong.cost, ← Real.rpow_mul hw.le, show (8:ℝ)/7 * (7/8) = 1 by norm_num,
    Real.rpow_one, ← div_div]
  exact afford hr hw (by unfold w; linarith)

private theorem radius (α b E : ℝ) (ha : 0 < a) (hr : 0 < r) (hε : 0 < ε) :
    ∃ T : ℝ, 2 ≤ T ∧ b ≤ T * a^2 ∧ 36 * Real.sqrt (2/α) ≤ T * a^((7:ℝ)/4) ∧
      64/α/T^3 * (234*E)/ε ≤ r := by
  let z := 64/α * (234*E)
  let T := max 2 (max (b/a^2) (max (36 * Real.sqrt (2/α) / a^((7:ℝ)/4)) (z/(r*ε))))
  have ht : 2 ≤ T := le_max_left ..
  have h := max_le_iff.mp (le_max_right (a := (2:ℝ)) _ : _ ≤ T)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h.2
  refine ⟨T, ht, (div_le_iff₀ (by positivity)).mp h.1, (div_le_iff₀ (by positivity)).mp h₁, ?_⟩
  have ht' : 1 ≤ T := by linarith
  have h3 : T ≤ T^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ ht' (show 1 ≤ (3:ℕ) by decide)
  rw [div_mul_eq_mul_div, div_le_iff₀ hε]
  exact afford (mul_pos hr hε) ((zero_lt_one.trans_le ht').trans_le h3) (h₂.trans h3)

private theorem local_constant (hβ : α < β) (hr : 0 < r) (A L N : ℝ)
    (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ L < K - 4*A ∧ α ≤ (1-4*A/K)*β ∧ 26*N^2 / (10*K) ≤ r := by
  obtain ⟨K,h⟩ := exists_gt (max (L + 4*A) (max (4*A*β/(β-α)) (26*N^2/10/r)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₂
  have hk : 0 < K := by linarith
  refine ⟨K,hk,by linarith, ?_, ?_⟩
  · rw [sub_mul, one_mul, div_mul_eq_mul_div]
    linarith only [afford (sub_pos.mpr hβ) hk h₃.le]
  rw [← div_div]
  exact afford hr hk h₄.le

/-- Spend one quarter of the allowed loss on each screen. The three
scale choices are complete before the last three inputs are supplied. -/
theorem choose (hE : 0 ≤ E) (hα : 0 < α) (h1 : α < 1) (hε : 0 < ε) :
    ∃ α₀ β δ a b T : ℝ, Uniform E α ε α₀ β δ a b T := by
  obtain ⟨α₀,rise,upper⟩ := exists_between h1
  obtain ⟨β,mid,below⟩ := exists_between rise
  have h₀ := hα.trans rise
  have hb' := hα.trans mid
  let δ := (7/10) * ((α₀-β)/α₀)
  have loss : 0 < δ := by unfold δ; exact mul_pos (by norm_num) (div_pos (sub_pos.mpr below) h₀)
  have room : δ < 7/10 := by
    have h : (α₀-β)/α₀ < 1 := (div_lt_one h₀).mpr (sub_lt_self _ hb')
    unfold δ
    linarith
  have share : β ≤ (1-10*δ/7)*α₀ := by
    apply le_of_eq
    unfold δ
    field_simp
    ring
  have hr : 0 < δ/4 := by positivity
  obtain ⟨a,ha,priceA⟩ := low hE hr
  obtain ⟨b,hb,priceB⟩ := high h₀ hr
  obtain ⟨T,ht,cover,large,priceT⟩ := radius α b E ha hr hε
  refine ⟨α₀,β,δ,a,b,T,rise,upper,mid,loss,ha,hb,ht,cover,large,room,share,?_⟩
  intro A L N hA hL _
  obtain ⟨K,hk,big,reserve,priceK⟩ := local_constant mid hr A L N hA hL
  refine ⟨K,hk,big,reserve,?_⟩
  unfold SquareScreen.cost
  linarith only [priceK, priceA, priceB, priceT]

end
end APulso.SquareParameters
