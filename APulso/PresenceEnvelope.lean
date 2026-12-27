import APulso.EffectList

/-! Charge the effects at all observers of every row that remains
below one fixed amplitude profile. The profile may have infinite support. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Finset
noncomputable section

def presenceCost (u v : State) (q : Lattice) : ℝ :=
  plusOne v.val * ∑' k, profile 1 v.val k * profile 1 u.val (q-k) ^ 2

private theorem nn (u : State) (k : Lattice) : 0 ≤ profile 1 u.val k :=
  mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)

private theorem first (v : State) : HasSum (profile 1 v.val) (plusOne v.val) :=
  (summable_masses v.property.1.1
    (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)).2.2.hasSum

private theorem pairs (u v : State) :
    HasSum (fun z : Lattice × Lattice => profile 1 v.val z.2 * profile 1 u.val (z.1-z.2) ^ 2)
      (plusOne v.val * slopeSize u) := by
  have x := first v
  have y := squares u 1 (by decide)
  rw [← x.tsum_eq,show slopeSize u = _ from y.tsum_eq.symm,
    tsum_mul_tsum_of_summable_norm x.summable.norm y.summable.norm]
  exact TorusSeries.routes.hasSum_iff.mpr
    (summable_mul_of_summable_norm x.summable.norm y.summable.norm).hasSum

theorem presenceCost_nn (u v : State) (q : Lattice) : 0 ≤ presenceCost u v q :=
  mul_nonneg (tsum_nonneg (nn v)) (tsum_nonneg fun k => mul_nonneg (nn v k) (sq_nonneg _))

theorem presenceCost_sum (u v : State) :
    HasSum (presenceCost u v) (plusOne v.val ^ 2 * slopeSize u) := by
  rw [sq,mul_assoc]
  exact ((pairs u v).prod_fiberwise fun q =>
    ((pairs u v).summable.prod_factor q).hasSum).mul_left _

theorem presenceCost_bound (u v : State) (q : Lattice) (S : Finset Lattice) :
    (length q * ∑ k ∈ S, ‖v.val k‖ * ‖u.val (q-k)‖) ^ 2 ≤ 4 * presenceCost u v q := by
  let a := profile 1 v.val
  let b := fun k => profile 1 u.val (q-k)
  have step (k : Lattice) : length q * (‖v.val k‖ * ‖u.val (q-k)‖) ≤ 2 * (a k * b k) := by
    by_cases hk : k = 0
    · simp [hk,v.property.1.1,a,profile]
    by_cases hr : q-k = 0
    · simp [hr,u.property.1.1,b,profile]
    have h : vector q = vector k + vector (q-k) := by
      ext i
      fin_cases i <;> simp [vector]
    have len : length q ≤ length k + length (q-k) := by
      unfold length
      rw [h]
      exact norm_add_le ..
    have prod : length q ≤ 2 * (length k * length (q-k)) := by
      nlinarith [frequency_gap hk,frequency_gap hr]
    apply (mul_le_mul_of_nonneg_right prod (by positivity : 0 ≤ ‖v.val k‖ * ‖u.val (q-k)‖)).trans
    simp only [a,b,profile,pow_one]
    exact le_of_eq (by ring)
  have l := sum_le_sum (s := S) fun k _ => step k
  rw [← mul_sum, ← mul_sum] at l
  apply (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (by positivity)) l 2).trans
  rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  have m (k) : 0 ≤ a k * b k ^ 2 := mul_nonneg (nn v k) (sq_nonneg _)
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun k _ => nn v k)
    (fun k _ => m k) (r := fun k => a k * b k) (fun k _ => by change _ ≤ a k * _; exact le_of_eq (by ring))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact cs.trans (mul_le_mul ((first v).summable.sum_le_tsum S fun k _ => nn v k)
    (((pairs u v).summable.prod_factor q).sum_le_tsum S fun k _ => m k)
    (sum_nonneg fun k _ => m k) (tsum_nonneg (nn v)))

theorem presence_envelope (u v : State) (q : Lattice) {M : ℝ} (hM : 0 ≤ M)
    (S : Finset Lattice) (small : ∀ k ∈ S, ‖u.val k‖ ≤ M * ‖v.val k‖) :
    (∑ k ∈ S, |effect u k u.val q|) ≤
      4 * ‖u.val q‖ * M * Real.sqrt (presenceCost u v q) := by
  let f (k : Lattice) := ‖v.val k‖ * ‖u.val (q-k)‖
  have step (k : Lattice) (hk : k ∈ S) :
      |effect u k u.val q| ≤ (‖u.val q‖ * M) * (length q * (f k + f (-k))) := by
    apply (effect_bound u k u.property.1 q).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (small k hk)
      (nn u q)) (by positivity : 0 ≤ ‖u.val (k-q)‖ + ‖u.val (-k-q)‖)).trans
    simp only [f,profile,pow_one,mirror_norm v.property.1]
    rw [← neg_sub q k,← neg_sub q (-k),mirror_norm u.property.1,mirror_norm u.property.1]
    exact le_of_eq (by ring)
  have cap (A : Finset Lattice) :
      length q * (∑ k ∈ A, f k) ≤ 2 * Real.sqrt (presenceCost u v q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (2:ℝ),Real.sq_sqrt (presenceCost_nn u v q)]
    exact (presenceCost_bound u v q A).trans_eq (by norm_num)
  have c := cap (S.image (Equiv.neg Lattice))
  rw [sum_image (Equiv.neg Lattice).injective.injOn] at c
  apply (sum_le_sum step).trans
  rw [← mul_sum,← mul_sum,sum_add_distrib,mul_add (length q)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (cap S) c)
    (mul_nonneg (norm_nonneg (u.val q)) hM)).trans_eq (by ring)

end
end APulso.Brocot
