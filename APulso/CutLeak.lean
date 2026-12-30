import APulso.CutPrices

/-! A second numerical example. Reduce the amount sent at each
successive step. Each layer after the first keeps a positive net
gain. These gains sum to one, but their first moment diverges. -/

namespace APulso.CutLeak
open CutChain (Row N N_pos root length layer mem_layer card_layer targets)
open Finset Filter
open scoped Topology
noncomputable section

def amount (n : ℕ) : ℝ := 1 + (1/4:ℝ)^n

def edge (p q : Row) : ℝ := amount (min p.1 q.1) * CutChain.edge p q

def price (q : Row) := 2 * CutChain.price q

theorem reverse (p q : Row) : edge p q = -edge q p := by
  rw [edge, edge, min_comm, CutChain.reverse, mul_neg]

theorem price_nn (q : Row) : 0 ≤ price q :=
  mul_nonneg zero_le_two (CutChain.price_nn q)

theorem total : HasSum price 36 := by
  rw [show (36:ℝ) = 2 * 18 by norm_num]
  exact CutChain.total.mul_left 2

theorem pay (q : Row) {F : Finset Row} {b : ℝ}
    (size : Real.sqrt F.card ≤ b * length q) :
    (∑ p ∈ F, |edge p q|) ≤ b * price q := by
  have cap (n : ℕ) : |amount n| ≤ 2 := by
    unfold amount
    rw [abs_of_nonneg (by positivity)]
    linarith only [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (n := n)]
  have term (p) (_ : p ∈ F) : |edge p q| ≤ 2 * |CutChain.edge p q| := by
    rw [edge, abs_mul]
    exact mul_le_mul_of_nonneg_right (cap _) (abs_nonneg _)
  apply (sum_le_sum term).trans
  rw [← mul_sum, price, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (CutChain.pay_of_size q size) zero_le_two

theorem transfer (n : ℕ) :
    (∑ q ∈ layer (n+1), ∑ p ∈ layer n, edge p q) = amount n := by
  calc
    _ = amount n * (∑ q ∈ layer (n+1), ∑ p ∈ layer n, CutChain.edge p q) := by
      simp only [mul_sum]
      refine sum_congr rfl fun q hq => sum_congr rfl fun p hp => ?_
      rw [edge, (mem_layer p _).mp hp, (mem_layer q _).mp hq, min_eq_left (Nat.le_succ n)]
    _ = _ := by rw [CutChain.transfer, mul_one]

private def kept (n : ℕ) : ℝ := if n = 0 then 0 else 3 * (1/4:ℝ)^n

def gain (p : Row) : ℝ := kept p.1 / N p.1

theorem gain_formula (p : Row) :
    gain p = if p = root then 0 else 3 * (1/4:ℝ)^p.1 / N p.1 := by
  simp only [gain, kept, CutChain.root_iff]
  split <;> simp

theorem gain_nn (p : Row) : 0 ≤ gain p := by
  unfold gain kept
  split <;> positivity

private theorem reduce (n : ℕ) : amount (n-1) - kept n = amount n := by
  cases n with
  | zero => simp [kept]
  | succ i =>
    rw [Nat.succ_sub_one, kept, if_neg (Nat.succ_ne_zero _), amount, amount, pow_succ]
    ring

private def forward (p q : Row) : ℝ :=
  if q.1 = p.1+1 then 1 / ((N p.1:ℝ) * N (p.1+1)) else 0

private theorem next_sum (p : Row) : HasSum (forward p) (1 / (N p.1:ℝ)) := by
  have sum : (∑ q ∈ layer (p.1+1), forward p q) = 1 / (N p.1:ℝ) := by
    have term (q) (hq : q ∈ layer (p.1+1)) :
        forward p q = 1 / ((N p.1:ℝ) * N (p.1+1)) := if_pos ((mem_layer q _).mp hq)
    rw [sum_congr rfl term, sum_const, card_layer, nsmul_eq_mul, ← div_div]
    exact mul_div_cancel₀ _ (by exact_mod_cast (N_pos _).ne')
  rw [← sum]
  exact hasSum_sum_of_ne_finset_zero (fun q hq =>
    if_neg (fun eq => hq ((mem_layer q _).mpr eq)))

private theorem split (p q : Row) :
    edge p q = amount (p.1-1) * CutChain.edge p q - kept p.1 * forward p q := by
  unfold edge forward
  by_cases b : q.1 = p.1 + 1
  · rw [if_pos b, CutChain.edge, if_pos b.symm, b, min_eq_left (Nat.le_succ _),
      ← sub_mul, reduce]
  rw [if_neg b, mul_zero, sub_zero]
  by_cases c : q.1 + 1 = p.1
  · rw [show min p.1 q.1 = p.1 - 1 by omega]
  rw [CutChain.edge, if_neg (Ne.symm b), if_neg c, mul_zero, mul_zero]

theorem row (p : Row) :
    HasSum (edge p) ((if p = root then 2 else 0) - gain p) := by
  have a := ((CutChain.row p).mul_left (amount (p.1-1))).sub ((next_sum p).mul_left (kept p.1))
  have eq : amount (p.1-1) * (if p = root then 1 else 0) = (if p = root then 2 else 0) := by
    by_cases b : p = root
    · norm_num [b, amount, root]
    simp [b]
  rw [eq, ← mul_div_assoc, mul_one] at a
  exact a.congr_fun (split p)

theorem gain_eq (p : Row) : gain p = max (-(∑' q, edge p q)) 0 := by
  rw [(row p).tsum_eq]
  by_cases b : p = root
  · norm_num [b, gain, kept, root]
  rw [if_neg b, zero_sub, neg_neg, max_eq_left (gain_nn p)]

theorem loss_eq (p : Row) : max (∑' q, edge p q) 0 = if p = root then 2 else 0 := by
  rw [(row p).tsum_eq]
  by_cases b : p = root
  · norm_num [b, gain, kept, root]
  rw [if_neg b, zero_sub, max_eq_right (neg_nonpos.mpr (gain_nn p))]

private theorem per (n : ℕ) : (∑' j : Fin (N n), gain ⟨n,j⟩) = kept n := by
  have pos : (0:ℝ) < N n := by exact_mod_cast N_pos n
  simp only [tsum_fintype, gain, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ pos.ne']

theorem gain_total : HasSum gain 1 := by
  have geo : HasSum kept 1 := by
    have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1/4:ℝ) < 1)).mul_left 3
    have k := g.sub (hasSum_ite_eq (0:ℕ) (3:ℝ))
    rw [show (3:ℝ) * (1 - 1/4)⁻¹ - 3 = 1 by norm_num] at k
    refine k.congr_fun fun n => ?_
    by_cases h : n = 0
    · simp [kept,h]
    simp [kept,h]
  have ok : Summable gain := by
    refine (summable_sigma_of_nonneg gain_nn).mpr ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp_rw [per]
    exact geo.summable
  have eq := ok.tsum_sigma
  simp_rw [per] at eq
  exact (eq.trans geo.tsum_eq) ▸ ok.hasSum

/-- Every smaller geometric weight gives a finite sum. -/
theorem subcritical {a : ℝ} (ha : 0 ≤ a) (lt : a < 4) :
    Summable (fun p => a^p.1 * gain p) := by
  have nn (p : Row) : 0 ≤ a^p.1 * gain p := mul_nonneg (pow_nonneg ha _) (gain_nn p)
  refine (summable_sigma_of_nonneg nn).mpr ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  change Summable (fun n => ∑' j : Fin (N n), a^n * gain ⟨n,j⟩)
  simp_rw [tsum_mul_left, per]
  have sm := (summable_geometric_of_lt_one (by positivity : 0 ≤ a/4)
    (by linarith : a/4 < 1)).mul_left 3
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) sm
  · unfold kept
    split <;> positivity
  by_cases h : n = 0
  · simp [h, kept]
  rw [kept, if_neg h, mul_left_comm, ← mul_pow, mul_one_div]

private theorem moment {n : ℕ} (pos : 0 < n) : 4^n * kept n = 3 := by
  rw [kept, if_neg pos.ne', mul_left_comm, ← mul_pow]
  norm_num

theorem layer_moment (n : ℕ) :
    (∑ p ∈ layer (n+1), length p * gain p) = 3 := by
  have eq (p) (hp : p ∈ layer (n+1)) :
      length p * gain p = 4^(n+1) * (kept (n+1) / N (n+1)) := by
    rw [length, gain, (mem_layer p _).mp hp]
  have pos : (0:ℝ) < N (n+1) := by exact_mod_cast N_pos (n+1)
  rw [sum_congr rfl eq, sum_const, card_layer, nsmul_eq_mul,
    mul_left_comm, mul_div_cancel₀ _ pos.ne', moment (Nat.succ_pos _)]

theorem not_summable : ¬Summable (fun p => length p * gain p) := by
  intro ok
  have nn (p : Row) : 0 ≤ length p * gain p :=
    mul_nonneg (by unfold length; positivity) (gain_nn p)
  have tend := ((summable_sigma_of_nonneg nn).mp ok).2.tendsto_atTop_zero
  have e : ∀ᶠ n : ℕ in atTop, (∑' j : Fin (N n),
      length (⟨n,j⟩ : Row) * gain ⟨n,j⟩) = 3 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change (∑' j : Fin (N n), (4:ℝ)^n * gain ⟨n,j⟩) = 3
    rw [tsum_mul_left, per, moment hn]
  exact (by norm_num : (0:ℝ) ≠ 3) (tendsto_nhds_unique (tend.congr' e) tendsto_const_nhds)

def out (F : Finset Row) := ∑ q ∈ targets F, ∑ p ∈ F, edge p q

private theorem internal (F : Finset Row) : ∑ q ∈ F, ∑ p ∈ F, edge p q = 0 := by
  have anti : (∑ q ∈ F, ∑ p ∈ F, edge p q) = -(∑ q ∈ F, ∑ p ∈ F, edge p q) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun q _ => reverse _ _
  linarith only [anti]

/-- All partial layers are allowed, including cuts missing the root. -/
theorem finite_cut (F : Finset Row) :
    out F = (if root ∈ F then 2 else 0) - ∑ p ∈ F, gain p := by
  have full (p) (hp : p ∈ F) : (∑ q ∈ F ∪ targets F, edge p q) =
      (if p = root then 2 else 0) - gain p := by
    rw [← (row p).tsum_eq]
    refine (tsum_eq_sum ?_).symm
    intro q off
    have hq : q ∉ F := fun h => off (mem_union_left _ h)
    have miss : q ∉ layer (p.1 + 1) ∪ layer (p.1 - 1) :=
      fun m => off (mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨p,hp,m⟩,hq⟩))
    simp only [mem_union, mem_layer] at miss
    rw [edge, CutChain.edge, if_neg (by omega), if_neg (by omega), mul_zero]
  have dis : Disjoint F (targets F) :=
    disjoint_left.mpr fun _ h m => (mem_sdiff.mp m).2 h
  have all := sum_congr rfl full
  rw [sum_comm, sum_union dis, internal, zero_add, sum_sub_distrib, sum_ite_eq'] at all
  exact all

theorem lower {F : Finset Row} (h : root ∈ F) : 1 < out F := by
  let n := F.sup Sigma.fst + 1
  let q : Row := ⟨n, ⟨0, N_pos n⟩⟩
  have free : q ∉ F := fun m => Nat.not_succ_le_self _ (le_sup (f := Sigma.fst) m)
  have pos : 0 < gain q := by
    change 0 < kept n / N n
    rw [kept, if_neg (Nat.succ_ne_zero _)]
    exact div_pos (by positivity) (by exact_mod_cast N_pos n)
  have a := (gain_total.summable.sum_le_tsum (insert q F)
    (fun p _ => gain_nn p)).trans_eq gain_total.tsum_eq
  rw [sum_insert free] at a
  rw [finite_cut, if_pos h]
  linarith only [pos,a]

theorem exhaust : Tendsto out atTop (𝓝 1) := by
  have a : Tendsto (fun F : Finset Row => ∑ p ∈ F, gain p) atTop (𝓝 1) := gain_total
  have b := a.const_sub 2
  rw [show (2:ℝ) - 1 = 1 by norm_num] at b
  refine b.congr' ?_
  filter_upwards [eventually_ge_atTop ({root} : Finset Row)] with F sub
  rw [finite_cut, if_pos (sub (mem_singleton_self _))]

end
end APulso.CutLeak
