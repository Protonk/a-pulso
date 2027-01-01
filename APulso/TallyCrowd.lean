import APulso.TallyCrowdRates

/-! Two ways to use a large rectangle integral. A small diagonal
forces many of the same rows to contribute at two common dates.
It also pays for dropping repeated and reflected rows from the
sum of pairwise minima. The first conclusion needs the rectangle
itself, since different pairs may use different dates. -/

namespace APulso.CutFlow
open Toromi.Sobolev Set MeasureTheory
noncomputable section

variable {F : Finset Lattice} {A G : Lattice → ℝ → ℝ} {U : Lattice → ℝ}
  {a t b : ℝ}

private theorem rectRow_sq_integrable (hA : RectRates F A U a t)
    (G : Lattice → ℝ → ℝ) (y : ℝ) {p : Lattice} (hp : p ∈ F) :
    IntervalIntegrable (fun s => (rectRow G A U p y s)^2) volume a t := by
  simp only [rectRow,div_pow,mul_pow]
  exact ((hA.integrable p hp).const_mul _).div_const _

/-- At most m common rows at every two dates would charge the entire
rectangle to m copies of the later diagonal. -/
theorem rectMass_le_of_few (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) {m : ℕ}
    (few : ∀ s ∈ Ioo a t, ∀ y ∈ Ioo t b,
      (F.filter fun p => 0 < A p s ∧ 0 < G p y).card ≤ m) :
    rectMass F A G U a t b ≤ m * ∫ y in t..b, ∑ p ∈ F, (G p y)^2 := by
  rw [rectMass_swap hA hG,← intervalIntegral.integral_const_mul]
  simp_rw [rectSum_swap F A G]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hG.ordered (rectOuter_integrable hG hA)
    (hG.sumSquares.const_mul m) ?_
  intro y hy
  let R (p : Lattice) (s : ℝ) := (rectRow G A U p y s)^2
  have each (p) (hp : p ∈ F) : IntervalIntegrable (R p) volume a t :=
    rectRow_sq_integrable hA G y hp
  have sum : IntervalIntegrable (fun s => ∑ p ∈ F, R p s) volume a t := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  have cap (s) (hs : s ∈ Ioo a t) :
      (rectSum F G A U y s)^2 ≤ m * ∑ p ∈ F, R p s := by
    let S := F.filter fun p => 0 < A p s ∧ 0 < G p y
    have eq : (∑ p ∈ S, rectRow G A U p y s) = rectSum F G A U y s := by
      refine Finset.sum_filter_of_ne fun p hp ne => ?_
      constructor
      · exact (hA.nonneg p hp s hs).lt_of_ne (fun h => ne (by simp [rectRow,← h]))
      · exact (hG.nonneg p hp y hy).lt_of_ne (fun h => ne (by simp [rectRow,← h]))
    rw [← eq]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun p => rectRow G A U p y s)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
    have small : (S.card : ℝ) ≤ m := by exact_mod_cast few s hs y hy
    exact cs.trans (mul_le_mul small
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have le := intervalIntegral.integral_mono_on_of_le_Ioo hA.ordered (rectInner_integrable hA G y)
    (sum.const_mul m) cap
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum each] at le
  refine le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (Nat.cast_nonneg _))
  simp only [R,rectRow,div_pow,mul_pow,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul]
  rw [div_le_iff₀ (sq_pos_of_pos (hU p hp))]
  exact mul_le_mul_of_nonneg_left (hA.bound p hp) (sq_nonneg _)

/-- Both readings use the entire list. More than 2j common rows
ensure more than j classes even when the list includes reflections. -/
theorem rectCrowd (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) (j : ℕ) (μ ν : ℝ)
    (large : μ^2 + ν^2 + 2 * (j : ℝ) * (∫ y in t..b, ∑ p ∈ F, (G p y)^2) <
      rectMass F A G U a t b) :
    ∃ s ∈ Ioo a t, ∃ y ∈ Ioo t b,
      2*j < (F.filter fun p => 0 < A p s ∧ 0 < G p y).card ∧
      μ < Real.sqrt (t-a) * (∑ p ∈ F, A p s) ∧
      ν < Real.sqrt (b-t) * ∑ p ∈ F, G p y := by
  let A' := highRates F A a t μ
  let G' := highRates F G t b ν
  by_contra none
  have few (s) (hs : s ∈ Ioo a t) (y) (hy : y ∈ Ioo t b) :
      (F.filter fun p => 0 < A' p s ∧ 0 < G' p y).card ≤ 2*j := by
    by_cases lo : μ < Real.sqrt (t-a) * ∑ p ∈ F, A p s
    · by_cases hi : ν < Real.sqrt (b-t) * ∑ p ∈ F, G p y
      · simp only [A',G',highRates,if_pos lo,if_pos hi]
        exact le_of_not_gt fun h => none ⟨s,hs,y,hy,h,lo,hi⟩
      · simp [G',highRates,hi]
    · simp [A',highRates,lo]
  have cap := (rectMass_le_of_few (hA.high μ) (hG.high ν) hU few).trans
    (mul_le_mul_of_nonneg_left (hG.high_diagonal ν) (Nat.cast_nonneg _))
  rw [Nat.cast_mul,Nat.cast_ofNat] at cap
  linarith only [large,cap,rectMass_high hA hG hU μ ν]

/-- For each ordered pair of rows from different classes, take the
smaller entry before adding down the list. -/
def twoCredit (F : Finset Lattice) (A G : Lattice → ℝ → ℝ) (a t b : ℝ) :=
  ∑ p ∈ F, ∑ k ∈ F, if k = p ∨ k = -p then 0 else
    min (∫ s in a..t, A p s * A k s) (∫ y in t..b, G p y * G k y)

/-- An omitted pair costs at most the mean of its two diagonal
entries. Each index has at most two partners to omit. -/
private theorem omit_pairs (F : Finset Lattice) (f : Lattice → Lattice → ℝ)
    (D : Lattice → ℝ) (nn : ∀ p ∈ F, 0 ≤ D p)
    (cap : ∀ p ∈ F, ∀ k ∈ F, 2 * f p k ≤ D p + D k) :
    (∑ p ∈ F, ∑ k ∈ F, f p k) ≤
      (∑ p ∈ F, ∑ k ∈ F, if k = p ∨ k = -p then 0 else f p k) + 2 * ∑ p ∈ F, D p := by
  let d (p k : Lattice) := if k = p ∨ k = -p then D p else 0
  have bound : (∑ p ∈ F, ∑ k ∈ F, d p k) ≤ 2 * ∑ p ∈ F, D p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [d,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have sub : (F.filter fun k => k = p ∨ k = -p) ⊆ {p,-p} := by
      intro k hk
      simpa using (Finset.mem_filter.mp hk).2
    have small := (Finset.card_le_card sub).trans (show ({p,-p} : Finset Lattice).card ≤ 2 by
      simpa using Finset.card_insert_le p ({-p} : Finset Lattice))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) (nn p hp)
  have price : (∑ p ∈ F, ∑ k ∈ F, (d p k + d k p) / 2) ≤ 2 * ∑ p ∈ F, D p := by
    simp only [← Finset.sum_div,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun p k => d k p)]
    linarith only [bound]
  apply le_trans _ (add_le_add le_rfl price)
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk => ?_
  have sym : (p = k ∨ p = -k) ↔ (k = p ∨ k = -p) :=
    or_congr eq_comm (by constructor <;> intro h <;> rw [h,neg_neg])
  simp only [d,sym]
  split
  · linarith only [cap p hp k hk]
  · simp

/-- The later diagonal pays for both exclusions for any score
bounded pair by pair by the later inner products. -/
theorem RectRates.omitPairs (hG : RectRates F G U t b) (f : Lattice → Lattice → ℝ)
    (cap : ∀ p ∈ F, ∀ k ∈ F, f p k ≤ ∫ y in t..b, G p y * G k y) :
    (∑ p ∈ F, ∑ k ∈ F, f p k) ≤
      (∑ p ∈ F, ∑ k ∈ F, if k = p ∨ k = -p then 0 else f p k) +
        2 * ∫ y in t..b, ∑ p ∈ F, (G p y)^2 := by
  rw [intervalIntegral.integral_finsetSum hG.integrable]
  refine omit_pairs F f _
    (fun p _ => intervalIntegral.integral_nonneg hG.ordered fun _ _ => sq_nonneg _) ?_
  intro p hp k hk
  have cross := hG.integrable_product hp hk
  have le := intervalIntegral.integral_mono_on hG.ordered (cross.const_mul 2)
    ((hG.integrable p hp).add (hG.integrable k hk)) (fun y _ => by
      nlinarith only [sq_nonneg (G p y - G k y)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hG.integrable p hp)
    (hG.integrable k hk)] at le
  exact (mul_le_mul_of_nonneg_left (cap p hp k hk) zero_le_two).trans le

/-- No symmetry or closure of the list under reflection is assumed. -/
theorem rectMass_le_twoCredit (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) :
    rectMass F A G U a t b ≤ twoCredit F A G a t b +
      2 * ∫ y in t..b, ∑ p ∈ F, (G p y)^2 :=
  (rectMass_le hA hG hU).trans (hG.omitPairs _ fun _ _ _ _ => min_le_right _ _)

/-- The credit can itself use only dates passing the two reading tests. -/
theorem rectMass_le_highCredit (hA : RectRates F A U a t) (hG : RectRates F G U t b)
    (hU : ∀ p ∈ F, 0 < U p) (μ ν : ℝ) :
    rectMass F A G U a t b ≤
      twoCredit F (highRates F A a t μ) (highRates F G t b ν) a t b +
      2 * (∫ y in t..b, ∑ p ∈ F, (G p y)^2) + μ^2 + ν^2 := by
  have credit := rectMass_le_twoCredit (hA.high μ) (hG.high ν) hU
  linarith only [rectMass_high hA hG hU μ ν,credit,hG.high_diagonal ν]

end
end APulso.CutFlow
