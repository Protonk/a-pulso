import APulso.BrocotLattice
import APulso.BrocotSpectrum
import APulso.Freeze

/-! Two scales for one restart. Hold the rows through N still for
1/N². Charge the rows from N to M to the observed translations, and
the remaining rows to the full squared H¹ size at a discount of 1/M. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Finset
noncomputable section

def cut (N : ℕ) (a : State) : State := by
  refine ⟨truncate N a.val,truncate_legal N a.property.1,?_⟩
  apply summable_of_ne_finset_zero (s := cube N)
  intro k hk
  simp [profile,truncate,hk]

/-- Squared slopes on every subset of the observed cube. -/
theorem captured (a : State) {M : ℕ} {S : Finset Lattice} (sub : S ⊆ cube M) :
    (∑ k ∈ S, profile 1 a.val k ^ 2) ≤ 4 * Q (2*M) a := by
  have h := Summable.of_norm_bounded (lower_order a.property.1.1
    (by decide : 1 ≤ 5) a.property.2) (row_bound (2*M) a)
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.sum_le_tsum S (fun k _ =>
    mul_nonneg (weight_bounds _ k).1 (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k hk
  rw [profile,pow_one,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (capture M (sub hk)) (sq_nonneg _)

private theorem outer (a : State) {N : ℕ} (hn : 0 < N)
    (S : Finset Lattice) (out : ∀ k ∈ S, k ∉ cube N)
    (small : (∑ k ∈ S, profile 1 a.val k ^ 2) ≤ (N:ℝ)/4096) :
    (∑ k ∈ S, negativeRow a.val k) ≤ 1/12 := by
  let f (k : Lattice) := 1 / length k ^ 2
  have eq (k) : negativeRow a.val k = f k * profile 1 a.val k := by
    simp only [negativeRow,f,profile,pow_one]
    by_cases h : length k = 0
    · simp [h]
    field_simp
  have b : (∑ k ∈ S, f k ^ 2) ≤ 26 / (N:ℝ) := by
    simpa [f,← pow_mul] using high_sum N hn S out
  simp_rw [eq]
  have pos : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  apply le_of_sq_le_sq _ (by norm_num)
  apply (sum_mul_sq_le_sq_mul_sq S f (profile 1 a.val)).trans
  apply (mul_le_mul b small (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
  field_simp
  linarith

private theorem outside_cut (a : State) {N M : ℕ} (hn : 0 < N) (nm : N ≤ M)
    (small : Q (2*M) a ≤ (N:ℝ)/16384) (tail : sizeAt 1 a.val ^ 2 ≤ (M:ℝ)/4096) :
    minusOne (a.val - (cut N a).val) ≤ 1/6 := by
  apply Real.tsum_le_of_sum_le (negativeRow_nonneg _)
  intro S
  have low (k) (hk : k ∈ S ∩ cube N) :
      negativeRow (a.val - (cut N a).val) k = 0 := by
    simp [negativeRow,cut,truncate,(mem_inter.mp hk).2]
  have high (k) (hk : k ∈ S \ cube N) :
      negativeRow (a.val - (cut N a).val) k = negativeRow a.val k := by
    simp [negativeRow,cut,truncate,(mem_sdiff.mp hk).2]
  rw [← sum_inter_add_sum_sdiff S (cube N), sum_eq_zero low,zero_add,sum_congr rfl high,
    ← sum_inter_add_sum_sdiff (S \ cube N) (cube M)]
  have b := outer a hn ((S \ cube N) ∩ cube M)
    (fun k hk => (mem_sdiff.mp (mem_inter.mp hk).1).2)
    (by linarith only [captured a (M := M) (S := (S \ cube N) ∩ cube M) inter_subset_right,small])
  have c := outer a (hn.trans_le nm) ((S \ cube N) \ cube M) (fun k hk => (mem_sdiff.mp hk).2)
    (by
      rw [sizeAt,totalSize,Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))] at tail
      exact ((lower_order a.property.1.1 (by decide : 1 ≤ 5) a.property.2).sum_le_tsum _
        (fun _ _ => sq_nonneg _)).trans tail)
  linarith only [b,c]

private theorem cut_bounds (a : State) {N : ℕ} (hn : 0 < N)
    (small : (∑ k ∈ cube N, profile 1 a.val k ^ 2) ≤ (N:ℝ)/4096) :
    plusOne (cut N a).val ≤ (N:ℝ)^2 / 8 ∧ wiener (cut N a).val ^ 2 ≤ (N:ℝ)^2 / 100 := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have w : wiener (cut N a).val = ∑ k ∈ cube N, (length k)⁻¹ * profile 1 a.val k := by
    rw [wiener,tsum_eq_sum (s := cube N) (fun k hk => by simp [cut,truncate,hk])]
    apply sum_congr rfl
    intro k hk
    by_cases h : k = 0
    · simp [cut,truncate,h,a.property.1.1,profile]
    simp [cut,truncate,hk,profile,inv_mul_cancel_left₀ (zero_lt_one.trans_le (frequency_gap h)).ne']
  have z : plusOne (cut N a).val = ∑ k ∈ cube N, 1 * profile 1 a.val k := by
    rw [plusOne,tsum_eq_sum (s := cube N) (fun k hk => by simp [cut,profile,truncate,hk])]
    exact sum_congr rfl fun k hk => by simp [cut,truncate,hk,profile]
  rw [w,z]
  constructor
  · have count : (∑ _k ∈ cube N, (1:ℝ)^2) ≤ (3*(N:ℝ))^3 := by
      simp only [one_pow,sum_const,nsmul_eq_mul,mul_one,card_cube]
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    apply le_of_sq_le_sq _ (by positivity)
    apply (sum_mul_sq_le_sq_mul_sq (cube N) (fun _ => 1) (profile 1 a.val)).trans
    apply (mul_le_mul count small (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
    linarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 4]
  · apply (sum_mul_sq_le_sq_mul_sq (cube N) (fun k => (length k)⁻¹) (profile 1 a.val)).trans
    apply (mul_le_mul (low_sum N) small (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
    linarith only [sq_nonneg (N:ℝ)]

/-- A low finite-depth reading and a discounted bound on the rest
guarantee a full parabolic time step. -/
theorem coast (a : State) {N M : ℕ} (hn : 0 < N) (nm : N ≤ M)
    (small : Q (2*M) a ≤ (N:ℝ)/16384) (tail : sizeAt 1 a.val ^ 2 ≤ (M:ℝ)/4096) :
    1 / (N:ℝ)^2 ∈ (flowPrefix a).attained := by
  have sub : cube N ⊆ cube M := fun k hk =>
    (mem_cube k M).mpr (((mem_cube k N).mp hk).trans nm)
  obtain ⟨z,w⟩ := cut_bounds a hn (by linarith only [captured a sub,small])
  apply frozen_coast_of_masses a (cut N a) (by positivity)
  have price : 3 * plusOne (cut N a).val + 5 / 2 * wiener (cut N a).val ^ 2 ≤
      2 / 5 * (N:ℝ)^2 := by linarith only [z,w]
  have pos : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have h := mul_le_mul_of_nonneg_left price (by positivity : 0 ≤ 1/(N:ℝ)^2)
  rw [show 1/(N:ℝ)^2 * (2/5*(N:ℝ)^2) = 2/5 by field_simp] at h
  linarith only [h,outside_cut a hn nm small tail]

end
end APulso.Brocot
