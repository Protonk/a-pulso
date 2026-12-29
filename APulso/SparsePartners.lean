import APulso.ForcedSlope

/-! Delete a different set of partners for each first key. The price
uses only the inverse squared frequencies of the deleted partners and
the squared slope, whose integral is controlled by Arc.slope_budget. -/

namespace APulso.SparsePartners
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Brocot Finset
noncomputable section

variable {ε R : ℝ} {F : Finset Lattice} {U : Lattice → Finset Lattice}

/-- A finite set can include the zero key, whose coefficient vanishes. -/
theorem partner_mass (u : State) {S : Finset Lattice}
    (budget : (∑ q ∈ S, (length q)⁻¹ ^ 2) ≤ R) :
    (∑ q ∈ S, ‖u.val q‖) ^ 2 ≤ R * slopeSize u := by
  have eq (q : Lattice) : ‖u.val q‖ = (length q)⁻¹ * profile 1 u.val q := by
    by_cases h : q = 0
    · simp [h,u.property.1.1,profile]
    simp [profile,inv_mul_cancel_left₀ (zero_lt_one.trans_le (frequency_gap h)).ne']
  have h : (∑ q ∈ S, profile 1 u.val q ^ 2) ≤ slopeSize u := by
    unfold slopeSize sizeAt totalSize
    rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
    exact (lower_order u.property.1.1 (by decide : 1 ≤ 5) u.property.2).sum_le_tsum S
      (fun _ _ => sq_nonneg _)
  have nn := (sum_nonneg (s := S) fun q _ => sq_nonneg ((length q)⁻¹)).trans budget
  simp_rw [eq]
  exact (sum_mul_sq_le_sq_mul_sq S _ _).trans (mul_le_mul budget h (by positivity) nn)

/-- The bound on each set of partners is one-sided. A second key may
have been deleted by any number of first keys. -/
theorem deleted_bound (u : State) (he : 0 < ε) (hR : 0 ≤ R)
    (budget : ∀ p ∈ F, (∑ q ∈ U p, (length q)⁻¹ ^ 2) ≤ R) :
    (∑ p ∈ F, ∑ q ∈ U p, ‖u.val p‖ * ‖u.val q‖) ≤
      ε * (∑ p ∈ F, ‖u.val p‖) ^ 2 + R / (4 * ε) * slopeSize u := by
  have y : 0 ≤ slopeSize u := sq_nonneg _
  have nn := mul_nonneg hR y
  refine le_trans (b := (∑ p ∈ F, ‖u.val p‖) * Real.sqrt (R * slopeSize u)) ?_ ?_
  · rw [sum_mul]
    apply sum_le_sum
    intro p hp
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((Real.le_sqrt (by positivity) nn).mpr (partner_mass u (budget p hp))) (norm_nonneg _)
  have sq := sq_nonneg (2 * ε * (∑ p ∈ F, ‖u.val p‖) - Real.sqrt (R * slopeSize u))
  rw [sub_sq,Real.sq_sqrt nn] at sq
  field_simp
  linarith only [sq]

/-- First group the signed differences over all retained pairs. Take
one positive part after these cancellations. -/
def excess (u : State) (F : Finset Lattice) (U : Lattice → Finset Lattice)
    (old : Lattice → Lattice → ℝ) : ℝ :=
  max (∑ p ∈ F, ∑ q ∈ F \ U p, (‖u.val p‖ * ‖u.val q‖ - old p q)) 0

theorem excess_le (u : State) (F : Finset Lattice) (U : Lattice → Finset Lattice)
    {old : Lattice → Lattice → ℝ} (nn : ∀ p ∈ F, ∀ q ∈ F, 0 ≤ old p q) :
    excess u F U old ≤ (∑ p ∈ F, ‖u.val p‖) ^ 2 := by
  refine max_le ?_ (sq_nonneg _)
  rw [sq, sum_mul_sum]
  refine sum_le_sum fun p hp => le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := U p)) (fun _ _ _ => by positivity))
  exact sum_le_sum fun q hq => sub_le_self _ (nn p hp q (mem_sdiff.mp hq).1)

/-- Pointwise coverage allows the choices of partners and old values
to change at every observation. Only the grouped excess needs to be
integrable when the other three terms have known integrals. -/
theorem cover (u : State) (he : 0 < ε) (hR : 0 ≤ R)
    (budget : ∀ p ∈ F, (∑ q ∈ U p, (length q)⁻¹ ^ 2) ≤ R)
    {old : Lattice → Lattice → ℝ} (nn : ∀ p ∈ F, ∀ q ∈ F, 0 ≤ old p q) :
    (1 - ε) * (∑ p ∈ F, ‖u.val p‖) ^ 2 ≤
      excess u F U old + (∑ p ∈ F, ∑ q ∈ F, old p q) + R / (4 * ε) * slopeSize u := by
  have bound : (∑ p ∈ F, ‖u.val p‖) ^ 2 ≤
      excess u F U old + (∑ p ∈ F, ∑ q ∈ F, old p q) +
        (∑ p ∈ F, ∑ q ∈ U p, ‖u.val p‖ * ‖u.val q‖) := by
    unfold excess
    refine le_trans ?_ (add_le_add_left (add_le_add_left (le_max_left _ _) _) _)
    rw [sq, sum_mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have a := sum_inter_add_sum_sdiff F (U p) (fun q => ‖u.val p‖ * ‖u.val q‖)
    have b := sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := F) (s₂ := U p))
      (f := fun q => ‖u.val p‖ * ‖u.val q‖) (fun _ _ _ => by positivity)
    have c := sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := F) (t := U p))
      (f := old p) (fun q hq _ => nn p hp q hq)
    rw [sum_sub_distrib]
    linarith only [a,b,c]
  linarith only [bound,deleted_bound u he hR budget]

private theorem length_formula (q : Lattice) :
    length q ^ 2 = (q.1 : ℝ)^2 + (q.2.1 : ℝ)^2 + (q.2.2 : ℝ)^2 := by
  norm_num [length,EuclideanSpace.real_norm_sq_eq,vector,Fin.sum_univ_three,Matrix.cons_val_two]

private theorem sphere_card (S : Finset Lattice) (hR : 1 ≤ R)
    (same : ∀ q ∈ S, length q = R) : (S.card : ℝ) ≤ 18 * R^2 := by
  let n := ⌊R⌋₊
  let side := Icc (-(n : ℤ)) (n : ℤ)
  let code (q : Lattice) := (q.1, q.2.1, decide (q.2.2 < 0))
  have count : S.card ≤ (side ×ˢ (side ×ˢ (univ : Finset Bool))).card := by
    apply card_le_card_of_injOn code
    · intro q hq
      have cube_mem := (mem_cube q n).mpr
        (Nat.le_floor ((radius_le q).trans_eq (same q hq)))
      obtain ⟨hx,hy,_⟩ := (show q.1 ∈ side ∧ q.2.1 ∈ side ∧ q.2.2 ∈ side by
        simpa only [cube,mem_product,side] using cube_mem)
      exact mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,mem_univ _⟩⟩
    intro p hp q hq eq
    simp only [code, Prod.mk.injEq, decide_eq_decide] at eq
    obtain ⟨x,y,sign⟩ := eq
    have h := congrArg (· ^ 2) ((same p hp).trans (same q hq).symm)
    rw [length_formula, length_formula, x, y, add_right_inj] at h
    have z : p.2.2 ^ 2 = q.2.2 ^ 2 := by exact_mod_cast h
    rw [sq_eq_sq_iff_eq_or_eq_neg] at z
    exact Prod.ext x (Prod.ext y (by omega))
  have size : side.card = 2*n+1 := by
    unfold side
    rw [Int.card_Icc]
    omega
  simp only [card_product,size,card_univ,Fintype.card_bool] at count
  apply ((Nat.cast_le (α := ℝ)).mpr count).trans
  push_cast
  have hn : (n : ℝ) ≤ R := Nat.floor_le (zero_le_one.trans hR)
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (n : ℝ) + 1)
    (show 2 * (n : ℝ) + 1 ≤ 3 * R by linarith only [hR,hn]) 2
  linarith only [h]

/-- Uniform over all radii. The two horizontal coordinates and the
sign of the last coordinate identify a key on a sphere. -/
theorem sphere_budget (S : Finset Lattice) {r : ℝ}
    (same : ∀ q ∈ S, length q ^ 2 = r) : (∑ q ∈ S, (length q)⁻¹ ^ 2) ≤ 18 := by
  have eq (q) (hq : q ∈ S) : (length q)⁻¹ ^ 2 = r⁻¹ := by rw [inv_pow,same q hq]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  by_cases hz : r = 0
  · simp [hz]
  rcases S.eq_empty_or_nonempty with empty | ⟨q,hq⟩
  · simp [empty]
  have hq0 : q ≠ 0 := by
    intro h
    exact hz ((same q hq).symm.trans (by simp [h,length,vector]))
  have hq1 := frequency_gap hq0
  have pos := zero_lt_one.trans_le hq1
  rw [← same q hq,← div_eq_mul_inv]
  apply (div_le_iff₀ (pow_pos pos 2)).mpr
  exact sphere_card S hq1 fun p hp =>
    (sq_eq_sq₀ (norm_nonneg _) pos.le).mp ((same p hp).trans (same q hq).symm)

/-- For a fixed first key any finite menu of pair decay rates costs
at most 18 per rate. The menu can depend on the first key. -/
theorem rate_budget (p : Lattice) (S : Finset Lattice) (rates : Finset ℝ)
    (mem : ∀ q ∈ S, length p ^ 2 + length q ^ 2 ∈ rates) :
    (∑ q ∈ S, (length q)⁻¹ ^ 2) ≤ 18 * rates.card := by
  have row (r : ℝ) :
      (∑ q ∈ S with length p ^ 2 + length q ^ 2 = r, (length q)⁻¹ ^ 2) ≤ 18 := by
    apply sphere_budget _ (r := r - length p ^ 2)
    intro q hq
    linarith only [(mem_filter.mp hq).2]
  have h := sum_le_sum (s := rates) fun r _ => row r
  simp_rw [sum_filter] at h
  rw [sum_comm,sum_const,nsmul_eq_mul,mul_comm _ (18 : ℝ)] at h
  exact le_trans (sum_le_sum fun q hq => by simp [mem q hq]) h

end
end APulso.SparsePartners
