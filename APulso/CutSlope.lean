import APulso.TerminalJoin
import APulso.UniformTail
import APulso.Fresh

/-! A lower rate on every late squared slope at a missed forced horizon.
The auxiliary coast only compares discounts on attained prefixes. -/

namespace APulso.CutFlow

open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot TerminalRows TerminalJoin
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s t T : ℝ} {N : ℕ}

section Cube

open Finset

/-- A one-scale version of the estimates for the frozen cube in BrocotCoast.
Keep the numerical margin for the remaining force. -/
private theorem cube_cost (a : State) (hn : 0 < N) (small : slopeSize a ≤ (N : ℝ) / 4096) :
    minusOne (a.val - (cut N a).val) ≤ 1/12 ∧
    3 * minusOne (vectorField 1 (cut N a).val) + wiener (cut N a).val ^ 2 ≤
      2/5 * (N : ℝ)^2 := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hs (S : Finset Lattice) : (∑ k ∈ S, profile 1 a.val k ^ 2) ≤ (N:ℝ)/4096 :=
    ((squares a 1 (by decide)).summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans
      ((squares a 1 (by decide)).tsum_eq.le.trans small)
  constructor
  · apply Real.tsum_le_of_sum_le (negativeRow_nonneg _)
    intro S
    let f (k : Lattice) := 1 / length k ^ 2
    have low (k) (hk : k ∈ S ∩ cube N) :
        negativeRow (a.val - (cut N a).val) k = 0 := by
      simp [negativeRow,cut,truncate,(mem_inter.mp hk).2]
    have high (k) (hk : k ∈ S \ cube N) :
        negativeRow (a.val - (cut N a).val) k = f k * profile 1 a.val k := by
      simp only [negativeRow,cut,truncate,(mem_sdiff.mp hk).2, ite_false, Pi.sub_apply,
        sub_zero, f, profile, pow_one]
      by_cases h : length k = 0
      · simp [h]
      field_simp
    rw [← sum_inter_add_sum_sdiff S (cube N),sum_eq_zero low,zero_add,sum_congr rfl high]
    have b : (∑ k ∈ S \ cube N, f k ^ 2) ≤ 26 / (N:ℝ) := by
      simpa [f,← pow_mul] using high_sum N hn (S \ cube N) (fun _ hk => (mem_sdiff.mp hk).2)
    apply le_of_sq_le_sq _ (by norm_num)
    apply (sum_mul_sq_le_sq_mul_sq _ f (profile 1 a.val)).trans
    apply (mul_le_mul b (hs _) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
    field_simp
    linarith
  have masses : plusOne (cut N a).val ≤ (N:ℝ)^2 / 8 ∧
      wiener (cut N a).val ^ 2 ≤ (N:ℝ)^2 / 100 := by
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
      apply (mul_le_mul count (hs _) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
      linarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 4]
    · apply (sum_mul_sq_le_sq_mul_sq (cube N) (fun k => (length k)⁻¹) (profile 1 a.val)).trans
      apply (mul_le_mul (low_sum N) (hs _) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
      linarith only [sq_nonneg (N:ℝ)]
  linarith only [masses.1,masses.2,stationary_price (cut N a)]

end Cube

private theorem coast_floor (a : State) (hn : 0 < N) (small : slopeSize a ≤ (N:ℝ)/4096)
    {b : ℝ} (hb : 0 ≤ b) (short : b * (N:ℝ)^2 ≤ 1) :
    1/4 ≤ coastValue b (fun _ => 1) a := by
  let v := cut N a
  let r := minusOne (vectorField 1 v.val)
  let p := pathWeight (fun _ => wiener v.val)
  have ref : ForcedOn (fun _ => v) (fun _ => -vectorField 1 v.val) (fun _ => r) b := by
    refine ⟨continuousOn_const, continuousOn_const, fun _ _ => minusOne_nonneg _, ?_, ?_⟩
    · intro x _ k
      rw [Pi.neg_apply, add_neg_cancel]
      exact (hasDerivAt_const x (v.val k)).hasDerivWithinAt
    · intro _ _ S
      simpa [r,minusOne,negativeRow] using
        (field_mass v).sum_le_tsum S (fun k _ => negativeRow_nonneg _ k)
  have cmp := stable_one.coast_residual a _ _ _ hb ref.regular ref.continuous_price
    ref.nonneg ref.equation ref.price
  dsimp only at cmp
  rw [mul_one] at cmp
  have lo : 1 - b * wiener v.val ^ 2 ≤ p b := by
    simpa [p,pathWeight,sub_eq_neg_add] using Real.add_one_le_exp (-(b * wiener v.val ^ 2))
  obtain ⟨gap,cost⟩ := cube_cost a hn small
  have high : b * (3*r + wiener v.val ^ 2) ≤ 2/5 * (b * (N:ℝ)^2) := by
    rw [mul_left_comm (2/5 : ℝ)]
    exact mul_le_mul_of_nonneg_left cost hb
  change minusOne (a.val - v.val) ≤ 1/12 at gap
  change |coastValue b (fun _ => 1) a - p b| ≤
    3 * minusOne (a.val - v.val) + 3 * ∫ x in 0..b, p x * r at cmp
  have discounted : (∫ x in 0..b, p x * r) ≤ b*r := ref.discounted_price_le hb
  linarith only [lo,high,short,gap,(abs_le.mp cmp).1,discounted]

/-- The force is still present. Its mass on every remaining prefix is
small, so the actual discount keeps a fixed fraction of the coast floor. -/
private theorem join_of_cube (h : Run u g s T) (ht : t ∈ Ico s T) (hn : 0 < N)
    (small : slopeSize (u t) ≤ (N:ℝ)/4096) (short : (T-t)*(N:ℝ)^2 ≤ 1)
    {F : ℝ} (hF : 0 ≤ F) (force : ∀ q ∈ Icc s T, minusOne (g q).val ≤ F)
    (cheap : (T-t)*F ≤ 1/24) : Joins u g s T := by
  obtain ⟨K,upper⟩ := isCompact_Icc.bddAbove_image h.force3.norm
  have bound (q) (hq : q ∈ Icc s T) : ‖hilbert3 (g q)‖ ≤ K :=
    upper (mem_image_of_mem _ hq)
  have hK := (norm_nonneg _).trans (bound s (left_mem_Icc.mpr h.lt.le))
  apply (TerminalJoin.criterion h.lt h.force h.arc).mpr
  refine ⟨(‖hilbert3 (u t)‖ + K*(T-t)) / (1/8)^32, fun z hz => ?_⟩
  obtain ⟨b,lo,hi⟩ := exists_between (max_lt ht.2 hz)
  obtain ⟨tb,zb⟩ := max_lt_iff.mp lo
  have hb : b ∈ Ico s T := ⟨ht.1.trans tb.le, hi⟩
  refine ⟨b,hb,zb,?_⟩
  have sub : Icc t b ⊆ Icc s T := Icc_subset_Icc ht.1 hi.le
  have arc := (h.arc b hb).restrict ht.1 le_rfl
  have shift : MapsTo (fun x => t+x) (Icc 0 (b-t)) (Icc t b) :=
    fun x hx => ⟨le_add_of_nonneg_right hx.1, by linarith only [hx.2]⟩
  have cg := h.force.mono sub
  have nn := sub_nonneg.mpr tb.le
  have cmp := arc.shift.coast_cost (g := fun x => g (t+x)) (cg.comp (by fun_prop) shift)
    nn stable_one
  rw [mul_one, Arc.shift_weight, add_zero] at cmp
  have cf : ContinuousOn (fun q => minusOne (g q).val) (Icc s T) :=
    (path_masses h.force3 (fun q _ => (g q).property.1.1) (fun _ _ _ => rfl)).1
  have fee : (∫ q in (0:ℝ)..(b-t), minusOne (g (t+q)).val) ≤ 1/24 := by
    have up := intervalIntegral.integral_mono_on (μ := volume) nn
      (((cf.mono sub).comp (by fun_prop) shift).intervalIntegrable_of_Icc nn)
      (intervalIntegrable_const (c := F)) (fun q hq => force _ (sub (shift hq)))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at up
    exact up.trans ((mul_le_mul_of_nonneg_right (sub_le_sub_right hi.le t) hF).trans cheap)
  have floor := coast_floor _ hn small nn
    ((mul_le_mul_of_nonneg_right (sub_le_sub_right hi.le t) (sq_nonneg _)).trans short)
  have disc : 1/8 ≤ arcWeight u t b := by linarith only [(abs_le.mp cmp).1,fee,floor]
  have paid := arc.h3_paid tb.le cg (fun q hq => bound q (sub hq))
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) disc 32)
    (norm_nonneg _)).trans (paid.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hi.le _) hK)))

/-- On failure to join, the full squared slope has at least the reciprocal
square-root rate at every sufficiently late attained date. -/
theorem missed_slope_bound (h : Run u g s T) (miss : ¬ Joins u g s T) :
    ∀ᶠ t in 𝓝[<] T, 1/8192 ≤ Real.sqrt (T-t) * slopeSize (u t) := by
  have cf : ContinuousOn (fun q => minusOne (g q).val) (Icc s T) :=
    (path_masses h.force3 (fun q _ => (g q).property.1.1) (fun _ _ _ => rfl)).1
  obtain ⟨F,upper⟩ := isCompact_Icc.bddAbove_image cf
  have force (q) (hq : q ∈ Icc s T) : minusOne (g q).val ≤ F :=
    upper (mem_image_of_mem _ hq)
  have hF := (minusOne_nonneg _).trans (force s (left_mem_Icc.mpr h.lt.le))
  have lim : Tendsto (fun t => (T-t)*F) (𝓝[<] T) (𝓝 0) := by
    have idt : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    simpa using (idt.const_sub T).mul_const F
  filter_upwards [Ico_mem_nhdsLT h.lt, Ioo_mem_nhdsLT (show T-1/4 < T by linarith),
    lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/24))] with t ht near cheap
  let x := Real.sqrt (T-t)
  have xp : 0 < x := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have xs : x^2 = T-t := Real.sq_sqrt (sub_nonneg.mpr ht.2.le)
  have xh : x ≤ 1/2 := by nlinarith only [near.1,xs]
  let N := ⌊1/x⌋₊
  have left : (N:ℝ) ≤ 1/x := Nat.floor_le (by positivity)
  have right : 1/x < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have a := (le_div_iff₀ xp).mp left
  have b := (div_lt_iff₀ xp).mp right
  have large : 1/2 ≤ (N:ℝ)*x := by linarith only [b,xh]
  have hn : 0 < N := Nat.cast_pos.mp (pos_of_mul_pos_left (by linarith only [large] :
    0 < (N:ℝ)*x) xp.le)
  have short : (T-t)*(N:ℝ)^2 ≤ 1 := by
    rw [← xs, mul_comm, ← mul_pow]
    simpa using pow_le_pow_left₀ (by positivity) a 2
  have high : (N:ℝ)/4096 < slopeSize (u t) :=
    lt_of_not_ge fun small => miss (join_of_cube h ht hn small short hF force cheap.le)
  change 1/8192 ≤ x * slopeSize (u t)
  linarith only [mul_le_mul_of_nonneg_left high.le xp.le,large]

theorem missed_slope (h : Run u g s T) (miss : ¬ Joins u g s T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (T-t) * slopeSize (u t) :=
  ⟨1/8192, by norm_num, missed_slope_bound h miss⟩

end
end APulso.CutFlow
