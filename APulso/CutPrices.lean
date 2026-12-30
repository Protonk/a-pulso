import APulso.CutChain

/-! A numerical model can relay a unit through every successive
layer and still pay a summable price for every finite source test.
These labels and transfers do not specify a Fourier motion. -/

namespace APulso.CutChain
open Finset
noncomputable section

def price (q : Row) : ℝ := 9 * length q / ((N q.1 : ℝ) * 8^q.1)

theorem price_nn (q : Row) : 0 ≤ price q := by
  unfold price length
  positivity

private theorem price_eq (q : Row) :
    price q = 9 * (1/2:ℝ)^q.1 / N q.1 := by
  rw [price, length, show (1/2:ℝ) = 4/8 by norm_num, div_pow]
  ring

private theorem positive (n : ℕ) : 0 < (N n : ℝ) := by exact_mod_cast N_pos n

private theorem mass (n : ℕ) : ((8:ℝ)^n)^2 = N n := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num [N]

theorem layer_price (n : ℕ) :
    ∑ q ∈ layer n, price q = 9 * (1/2:ℝ)^n := by
  have eq (q) (hq : q ∈ layer n) : price q = 9 * (1/2:ℝ)^n / N n := by
    rw [price_eq, (mem_layer q n).mp hq]
  rw [sum_congr rfl eq, sum_const, card_layer, nsmul_eq_mul, mul_div_cancel₀ _ (positive n).ne']

theorem total : HasSum price 18 := by
  have geo : HasSum (fun n : ℕ => 9 * (1/2:ℝ)^n) 18 := by
    have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).mul_left 9
    rwa [show (9:ℝ) * (1 - 1/2)⁻¹ = 18 by norm_num] at g
  have per (n : ℕ) : (∑' j : Fin (N n), price ⟨n,j⟩) = 9 * (1/2:ℝ)^n := by
    simp only [tsum_fintype, price_eq, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ (positive n).ne']
  have ok : Summable price := by
    refine (summable_sigma_of_nonneg price_nn).mpr ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp_rw [per]
    exact geo.summable
  have eq := ok.tsum_sigma
  simp_rw [per] at eq
  exact (eq.trans geo.tsum_eq) ▸ ok.hasSum

private theorem piece (F : Finset Row) (q : Row) (n : ℕ) :
    (∑ p ∈ F, if p.1 = n then (1 / ((N n : ℝ) * N q.1))^2 else 0) ≤
      1 / ((N n : ℝ) * (N q.1:ℝ)^2) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have sub : (F.filter (fun p => p.1 = n)) ⊆ layer n :=
    fun p hp => (mem_layer p n).mpr (mem_filter.mp hp).2
  have card := (card_le_card sub).trans_eq (card_layer n)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (sq_nonneg _)).trans_eq ?_
  have a := positive n
  have b := positive q.1
  field_simp

/-- The preceding layer costs at most 64/N³ in squares, the next at
most 1/N³. At the root we simply overestimate the empty first part. -/
theorem squares (F : Finset Row) (q : Row) :
    (∑ p ∈ F, edge p q ^ 2) ≤ (price q / length q)^2 := by
  refine le_trans ?_ (le_trans (add_le_add (piece F q (q.1-1)) (piece F q (q.1+1))) ?_)
  · rw [← sum_add_distrib]
    apply sum_le_sum
    intro p _
    by_cases a : p.1 + 1 = q.1
    · have e : p.1 = q.1 - 1 := by omega
      rw [edge, if_pos a, if_pos e, e]
      exact le_add_of_nonneg_right (by split <;> positivity)
    by_cases b : q.1 + 1 = p.1
    · rw [edge, if_neg a, if_pos b, neg_sq, if_pos b.symm, ← b, mul_comm (N q.1 : ℝ)]
      exact le_add_of_nonneg_left (by split <;> positivity)
    rw [edge, if_neg a, if_neg b, zero_pow (by decide : 2 ≠ 0)]
    split_ifs <;> positivity
  have x := positive q.1
  have y := positive (q.1-1)
  have z := positive (q.1+1)
  have prev : (N q.1 : ℝ) ≤ 64 * N (q.1-1) := by
    have le : N q.1 ≤ 64 * N (q.1-1) := by
      unfold N
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast le
  have next : (N q.1 : ℝ) ≤ N (q.1+1) := by
    exact_mod_cast (show N q.1 ≤ N (q.1+1) from Nat.pow_le_pow_right (by decide) (by omega))
  have a : 1 / ((N (q.1-1) : ℝ) * (N q.1:ℝ)^2) ≤ 64 / (N q.1 : ℝ)^3 := by
    field_simp
    rwa [mul_comm _ (64:ℝ)]
  have b : 1 / ((N (q.1+1) : ℝ) * (N q.1:ℝ)^2) ≤ 1 / (N q.1 : ℝ)^3 := by
    field_simp
    exact next
  rw [price, div_right_comm, mul_div_cancel_right₀ _ (by unfold length; positivity),
    div_pow, mul_pow, mass]
  apply (add_le_add a b).trans
  rw [← add_div]
  field_simp
  norm_num

theorem pay (F : Finset Row) (q : Row) :
    (∑ p ∈ F, |edge p q|) ≤ Real.sqrt F.card / length q * price q := by
  have cs : (∑ p ∈ F, |edge p q|)^2 ≤ (F.card : ℝ) * ∑ p ∈ F, edge p q ^ 2 := by
    simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) (fun p => |edge p q|)
  have price_pos := price_nn q
  have len : 0 < length q := by unfold length; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_pow, Real.sq_sqrt (by positivity)]
  exact cs.trans (mul_le_mul_of_nonneg_left (squares F q) (by positivity))

/-- The form of the source test used for transfers on a motion. -/
theorem pay_of_size (q : Row) {F : Finset Row} {b : ℝ}
    (size : Real.sqrt F.card ≤ b * length q) :
    (∑ p ∈ F, |edge p q|) ≤ b * price q := by
  have len : 0 < length q := by unfold length; positivity
  exact (pay F q).trans (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ len).mpr size) (price_nn q))

/-- Already the preceding layer forces the same geometric rate.
The factor 9 in the layer price is within 9/8 of this test. -/
theorem necessary {ρ : Row → ℝ}
    (test : ∀ F : Finset Row, ∀ q : Row,
      (∑ p ∈ F, |edge p q|) ≤ Real.sqrt F.card / length q * ρ q) (n : ℕ) :
    8 * (1/2:ℝ)^(n+1) ≤ ∑ q ∈ layer (n+1), ρ q := by
  have root_eq : Real.sqrt (N n) = (8:ℝ)^n := by
    rw [← mass, Real.sqrt_sq (by positivity)]
  let b := (8:ℝ)^n / 4^(n+1)
  have eq : b * (8 * (1/2:ℝ)^(n+1)) = 1 := by
    unfold b
    rw [show (1/2:ℝ) = 4/8 by norm_num, div_pow, pow_succ (8:ℝ)]
    field_simp
  apply le_of_mul_le_mul_left _ (show 0 < b by unfold b; positivity)
  rw [eq, ← transfer n, mul_sum]
  apply sum_le_sum
  intro q hq
  have p := test (layer n) q
  rw [card_layer, root_eq, length, (mem_layer q _).mp hq] at p
  exact (sum_le_sum fun _ _ => le_abs_self _).trans p

end
end APulso.CutChain
