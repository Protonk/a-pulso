import APulso.RedistributionRise
import APulso.BrocotLattice

/-! Pay for the rows still accounted for by an earlier reading.
The two estimates use the same shell sums with different weights. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Finset
noncomputable section

/-- Compare the current squared amplitude with an earlier one discounted
at half the heat rate for squared amplitude. -/
def slowKeys (u v : State) (d : ℝ) : Set Lattice :=
  {k | ‖u.val k‖ ^ 2 / 2 ≤ Real.exp (-(length k ^ 2 * d)) * ‖v.val k‖ ^ 2}

private theorem window_sum {m : ℕ} (hm : 0 < m) (S : Finset Lattice)
    (f : Lattice → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (near : ∀ k, f k ^ 2 ≤ c * (length k)⁻¹ ^ 2)
    (far : ∀ k, f k ^ 2 ≤ c * (m:ℝ)^2 * (1 / length k ^ 4)) :
    ∑ k ∈ S, f k ^ 2 ≤ 52 * m * c := by
  rw [← sum_inter_add_sum_sdiff S (cube m)]
  have lo := (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := S) (s₂ := cube m))
    (fun k _ _ => sq_nonneg (f k))).trans (sum_le_sum fun k _ => near k)
  have hi := sum_le_sum (s := S \ cube m) fun k _ => far k
  rw [← mul_sum] at lo hi
  apply ((add_le_add lo hi).trans (add_le_add
    (mul_le_mul_of_nonneg_left (low_sum m) hc)
    (mul_le_mul_of_nonneg_left (high_sum m hm _ (fun k hk => (mem_sdiff.mp hk).2))
      (by positivity)))).trans
  have hp : 0 < (m : ℝ) := by positivity
  field_simp
  linarith

private theorem window_cs (u v : State) (d : ℝ) (j : ℕ) (hj : j ≤ 5)
    (f : Lattice → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ S : Finset Lattice, ∑ k ∈ S, f k ^ 2 ≤ C)
    (row : ∀ k ∈ slowKeys u v d, ‖u.val k‖ ≤ f k * profile j v.val k) :
    amplitudeSum u (slowKeys u v d) ^ 2 ≤ C * sizeAt j v.val ^ 2 := by
  apply (Real.le_sqrt (tsum_nonneg fun _ => norm_nonneg _) (by positivity)).mp
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro S
  let T := S.image Subtype.val
  apply (Real.le_sqrt (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).mpr
  have le : (∑ k ∈ S, ‖u.val k.val‖) ≤ ∑ k ∈ T, f k * profile j v.val k := by
    unfold T
    rw [sum_image (Subtype.val_injective.injOn)]
    exact sum_le_sum fun k _ => row k k.property
  have hs := squares v j hj
  exact (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) le 2).trans
    ((sum_mul_sq_le_sq_mul_sq T f (profile j v.val)).trans
      (mul_le_mul (bound T)
        ((hs.summable.sum_le_tsum T fun _ _ => sq_nonneg _).trans hs.tsum_eq.le)
        (by positivity) hc))

/-- Use whichever measurement at the earlier date costs less. -/
theorem slowKeys_budget (u v : State) {d : ℝ} {m : ℕ} (hm : 0 < m)
    (lag : 2 / (m:ℝ)^2 ≤ d) :
    amplitudeSum u (slowKeys u v d) ^ 2 ≤
      104 * (m:ℝ) * min ((m:ℝ)^2 * energy v) (slopeSize v) := by
  let W := fun k : Lattice => Real.sqrt (2 * Real.exp (-(length k ^ 2 * d)))
  have ws (k) : W k ^ 2 = 2 * Real.exp (-(length k ^ 2 * d)) :=
    Real.sq_sqrt (by positivity)
  have wp (k) : 0 ≤ W k := Real.sqrt_nonneg _
  have hp : 0 < (m:ℝ) := by positivity
  have heat (k : Lattice) :
      W k ^ 2 * length k ^ 2 ≤ 2 * (m:ℝ)^2 ∧
      W k ^ 2 * length k ^ 4 ≤ 2 * (m:ℝ)^4 := by
    let x := length k ^ 2 * d / 2
    have base : length k ^ 2 ≤ Real.exp x * (m:ℝ)^2 := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (sq_nonneg _))
      have h := (div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)).mp lag
      unfold x
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (length k)),sq_nonneg (m:ℝ)]
    have hx : 0 ≤ x := by
      have : 0 ≤ d := le_trans (by positivity) lag
      unfold x
      positivity
    have twice : Real.exp (length k ^ 2 * d) = Real.exp x ^ 2 := by
      rw [sq (Real.exp x), ← Real.exp_add, show x + x = length k ^ 2 * d by unfold x; ring]
    rw [ws, Real.exp_neg, twice]
    have h2 := pow_le_pow_left₀ (sq_nonneg _) base 2
    rw [mul_pow, ← pow_mul,show 2 * 2 = 4 by decide] at h2
    have h1 := base.trans (mul_le_mul_of_nonneg_right
      (show Real.exp x ≤ Real.exp x ^ 2 from le_self_pow₀ (Real.one_le_exp hx) (by decide))
      (sq_nonneg _))
    constructor <;> field_simp <;> nlinarith only [h1,h2]
  have row (k) (hk : k ∈ slowKeys u v d) : ‖u.val k‖ ≤ W k * ‖v.val k‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (wp _) (norm_nonneg _))
    rw [mul_pow,ws]
    change ‖u.val k‖ ^ 2 / 2 ≤ _ at hk
    linarith
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 104 * (m:ℝ))]
  apply le_min
  · let f := fun k : Lattice => if k = 0 then 0 else W k
    rw [← energy_eq, show 104 * (m:ℝ) * ((m:ℝ)^2 * sizeAt 0 v.val ^ 2) =
      52 * m * (2 * (m:ℝ)^2) * sizeAt 0 v.val ^ 2 by ring]
    apply window_cs u v d 0 (by decide) f (by positivity)
    · intro S
      apply window_sum hm S f (by positivity)
      · intro k
        by_cases h : k = 0
        · simp [f,h]; positivity
        have hl := zero_lt_one.trans_le (frequency_gap h)
        simp only [f, if_neg h, inv_pow, ← div_eq_mul_inv]
        exact (le_div_iff₀ (by positivity)).mpr (heat k).1
      · intro k
        by_cases h : k = 0
        · simp [f,h]; positivity
        have hl := zero_lt_one.trans_le (frequency_gap h)
        simp only [f, if_neg h, ← mul_div_assoc, mul_one]
        apply (le_div_iff₀ (by positivity)).mpr
        linarith only [(heat k).2]
    · intro k hk
      by_cases h : k = 0
      · simp [h,u.property.1.1,f,profile,v.property.1.1]
      simpa [profile,f,h] using row k hk
  · let f := fun k => W k * (length k)⁻¹
    rw [show 104 * (m:ℝ) * slopeSize v = 52 * m * 2 * sizeAt 1 v.val ^ 2 by
      unfold slopeSize; ring]
    apply window_cs u v d 1 (by decide) f (by positivity)
    · intro S
      apply window_sum hm S f (by positivity)
      · intro k
        unfold f
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [ws]
        have hd : 0 ≤ d := le_trans (by positivity) lag
        exact mul_le_of_le_one_right (by norm_num)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      · intro k
        by_cases h : k = 0
        · simp [h,f,show length 0 = 0 by simp [length,vector]]
        have hl := zero_lt_one.trans_le (frequency_gap h)
        unfold f
        field_simp
        linarith only [(heat k).1]
    · intro k hk
      by_cases h : k = 0
      · simp [h,u.property.1.1,f,profile,v.property.1.1]
      have hl := zero_lt_one.trans_le (frequency_gap h)
      simp only [f,profile,pow_one,mul_assoc,inv_mul_cancel_left₀ hl.ne']
      exact row k hk

end
end APulso.Brocot
