import APulso.SquareWeights
import APulso.Negative
import Toromi.NextReceiverGeneral

/-! The shorter inputs of the covered splits carry a definite part
of the inverse-length discrepancy with any fixed earlier state.
Count each such key once, however many squares use it. -/

namespace APulso.SquareChange
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot SupplyBound RelayOrders RelayPositive
open RelayRoots RelayInterval SquarePacking SquareWeights Finset
open scoped InnerProductSpace
noncomputable section

private theorem transverse (x : State) (k : Lattice) : inner ℂ (x.val k) (freq k) = 0 := by
  rw [← inner_conj_symm, x.property.1.2.2]
  simp

private theorem tested (x : State) (k q : Lattice) :
    along (x.val k) (incoming x k q) = Sobolev.work k (x.val (k-q)) (x.val q) (x.val k) := by
  have eq : freq (k-q) + freq q = freq k := by
    ext i
    fin_cases i <;> simp [freq]
  have move : inner ℂ (freq k) (x.val (k-q)) = inner ℂ (freq q) (x.val (k-q)) := by
    rw [← eq, inner_add_left, x.property.1.2.2, zero_add]
  rw [along, incoming, pressure_pair k _ _ (transverse x k), advectTerm,
    sub_sub_cancel, inner_smul_right, Sobolev.work, move]

/-- Pair the two orders before taking absolute values, as in §1.1.4. -/
theorem paired (x : State) (e : Order) :
    |c x e| ≤ length e.1 ^ 2 * (‖x.val (short e)‖ * ‖x.val e.1‖ * ‖x.val (other e)‖) := by
  rw [c_short, c, abs_mul, abs_of_nonneg (show 0 ≤ length e.1 from norm_nonneg _)]
  simp only [tested, sub_sub_cancel]
  have le := NextReceiver.orthogonal_symbol e.1 (x.val e.1)
    (x.val (other e)) (x.val (short e)) (transverse x e.1)
  exact (mul_le_mul_of_nonneg_left le (show 0 ≤ length e.1 from norm_nonneg _)).trans_eq
    (by ring)

private theorem scalar {k p q : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (short : p ≤ q) (out : k ≤ 2*q) :
    p * k^2 ≤ Real.sqrt 2 * Real.sqrt (k^3) * Real.sqrt (q^3) := by
  have h : p^2*k ≤ 2*q^3 := by
    calc
      _ ≤ q^2 * (2*q) := by gcongr
      _ = _ := by ring
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (pow_nonneg hk 3),
    Real.sq_sqrt (pow_nonneg hq 3)]
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hk 3)]

variable {x : State} {Q : Set Lattice} {F G : Finset Order} {e : Order}
  {L α ε D δ : ℝ}

/-- Test a split at its longest length, using both orders together. -/
theorem longest_weight (x : State) (e : Order) :
    longest e * c x e ≤ 2 * Real.sqrt 2 * ‖x.val (short e)‖ * w x e.1 * w x (other e) := by
  have hk : 0 ≤ length e.1 := norm_nonneg _
  have hq : 0 ≤ length (other e) := norm_nonneg _
  have pos : 0 ≤ longest e := hk.trans (le_max_left _ _)
  have l := longest_le_other e
  have bound := scalar hk hq hq le_rfl ((le_max_left _ _).trans l)
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (paired x e)) pos).trans ?_
  rw [← mul_assoc]
  have size : longest e * length e.1 ^ 2 ≤
      2 * Real.sqrt 2 * Real.sqrt (length e.1^3) * Real.sqrt (length (other e)^3) := by
    linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg (length e.1)),bound]
  exact (mul_le_mul_of_nonneg_right size (by positivity)).trans_eq (by unfold w; ring)

/-- The paired estimate also gives the factor four in §1.34.5.
The two upper shell cutoffs are unnecessary for this inequality. -/
theorem paired_block (x : State) (e : Order) {r P : ℝ} (hr : 0 ≤ r)
    (lower : r ≤ longest e) (small : P ≤ length (short e)) :
    r * Real.sqrt P * c x e ≤ 4 * y x (short e) * w x e.1 * w x (other e) := by
  have q : 0 ≤ length (other e) := norm_nonneg _
  have out := (show length e.1 ≤ longest e from le_max_left _ _).trans (longest_le_other e)
  have bound := scalar (show 0 ≤ length e.1 from norm_nonneg _) q q le_rfl out
  have size : r * length e.1^2 ≤
      4 * Real.sqrt (length e.1^3) * Real.sqrt (length (other e)^3) := by
    have two := Real.sqrt_le_iff.mpr (show 0 ≤ (2:ℝ) ∧ 2 ≤ (2:ℝ)^2 by norm_num)
    have weaken := mul_le_mul_of_nonneg_right two (mul_nonneg
      (Real.sqrt_nonneg (length e.1^3)) (Real.sqrt_nonneg (length (other e)^3)))
    have lo := mul_le_mul_of_nonneg_right (lower.trans (longest_le_other e))
      (sq_nonneg (length e.1))
    linarith only [lo,bound,weaken]
  have le := mul_le_mul size (Real.sqrt_le_sqrt small) (Real.sqrt_nonneg _) (by positivity)
  have cost := (le_abs_self _).trans (paired x e)
  refine (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ r * Real.sqrt P)).trans ?_
  rw [← mul_assoc, mul_right_comm r]
  exact (mul_le_mul_of_nonneg_right le (by positivity)).trans_eq (by unfold y w; ring)

theorem edge (h : Kept x Q G L α) (he : e ∈ G) :
    c x e ≤ Real.sqrt 2 * negativeRow x.val (short e) * w x e.1 * w x (other e) := by
  have hp := zero_lt_one.trans_le (short_one h he)
  have bound := scalar (show 0 ≤ length e.1 from norm_nonneg _) hp.le
    (show 0 ≤ length (other e) from norm_nonneg _) (short_le e)
    ((le_max_left _ _).trans (longest_le_other e))
  refine ((le_abs_self _).trans (paired x e)).trans ?_
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right bound (by positivity)).trans_eq ?_
  unfold negativeRow w
  field_simp

private theorem inputs_inj (ho : Oriented F) :
    Set.InjOn (fun e => (short e,other e)) ↑F := by
  intro e he f hf h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  rw [other, other, a] at b
  exact ends_inj ho he hf (Prod.ext a (sub_left_inj.mp b))

private theorem squares (x : State) (v : Lattice → ℝ) (nn : ∀ p, 0 ≤ v p)
    (f : Order → Lattice)
    (inj : Set.InjOn (fun e => (short e,f e)) ↑F) :
    (∑ e ∈ F, v (short e) * w x (f e)^2) ≤
      (∑ p ∈ F.image short, v p) * Z x := by
  have le := RelayReuse.projection F (F.image short) (F.image f) short f
    v (fun k => w x k^2) (fun _ he => ⟨mem_image_of_mem _ he,
      mem_image_of_mem _ he⟩) inj nn (fun _ => sq_nonneg _)
  exact le.trans (mul_le_mul_of_nonneg_left (w_sum x _)
    (sum_nonneg fun _ _ => nn _))

/-- Sum a common bound with an arbitrary nonnegative weight on the
shorter input. Both other rows draw on the same third moment. -/
theorem weighted (x : State) (ho : Oriented F) (v : Lattice → ℝ) (nn : ∀ p, 0 ≤ v p) :
    (∑ e ∈ F, v (short e) * w x e.1 * w x (other e)) ≤
      (∑ p ∈ F.image short, v p) * Z x := by
  have out := squares x v nn Prod.fst (ends_inj ho)
  have partner := squares x v nn other (inputs_inj ho)
  have price (e : Order) (_ : e ∈ F) :
      v (short e) * w x e.1 * w x (other e) ≤
        (v (short e) * w x e.1^2 + v (short e) * w x (other e)^2) / 2 := by
    linarith only [mul_nonneg (nn (short e)) (sq_nonneg (w x e.1 - w x (other e)))]
  refine (sum_le_sum price).trans ?_
  rw [← sum_div, sum_add_distrib]
  linarith only [out,partner]

/-- At a fixed shorter input neither the output nor the partner can
repeat. The two sums of squares therefore cost the same full Z. -/
theorem contribution (h : Kept x Q G L α) (sub : F ⊆ G) :
    (∑ e ∈ F, c x e) ≤ Real.sqrt 2 * (∑ p ∈ F.image short, negativeRow x.val p) * Z x := by
  refine (sum_le_sum fun e he => edge h (sub he)).trans ?_
  simp only [mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [mul_assoc] using weighted x (h.oriented.subset sub) (negativeRow x.val)
      (negativeRow_nonneg _)) (Real.sqrt_nonneg _)

/-- The price is borne by the signed shorter inputs of the squares
themselves, each counted only once. -/
theorem mass (h : Kept x Q G L α) (p : Packing G D) (he : ε ≤ 1)
    (share : (1-ε) * (∑ e ∈ G, c x e) < ∑ e ∈ p.covered, c x e) :
    α * (1-ε) / Real.sqrt 2 <
      ∑ j ∈ p.covered.image short, negativeRow x.val j := by
  have paid := ((mul_le_mul_of_nonneg_left h.big.le (sub_nonneg.mpr he)).trans_lt share).trans_le
    (contribution h p.covered_sub)
  have pos : 0 < Z x := (Z_nn x).lt_of_ne (fun eq => by rw [← eq] at paid; simp at paid)
  apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
  apply lt_of_mul_lt_mul_right _ pos.le
  linarith only [paid]

/-- At a fixed earlier state only a small part of the sum was
present on these same rows. -/
theorem discrepancy (h : Kept x Q G L α) (p : Packing G D) (he : ε ≤ 1)
    (share : (1-ε) * (∑ e ∈ G, c x e) < ∑ e ∈ p.covered, c x e)
    (v : State) (old : (∑ j ∈ p.covered.image short, negativeRow v.val j) < δ) :
    α * (1-ε) / Real.sqrt 2 - δ <
      ∑ j ∈ p.covered.image short, negativeRow (x.val-v.val) j := by
  have step (j : Lattice) :
      negativeRow x.val j ≤ negativeRow (x.val-v.val) j + negativeRow v.val j := by
    rw [negativeRow, negativeRow, negativeRow, Pi.sub_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _)
      (inv_nonneg.mpr (norm_nonneg _))
  have total := sum_le_sum (s := p.covered.image short) fun j _ => step j
  rw [sum_add_distrib] at total
  linarith only [mass h p he share, total, old]

open RelayDeletion (without signed mem_without)

/-- Fix the old state before choosing the interval in (59). One
finite list and one allowance work for every subsequent state. -/
theorem earlier (v : State) (hd : 0 < δ) :
    ∃ (A : ℝ) (B : Finset Lattice), 0 ≤ A ∧ (∀ x, Allowed x A ↑B) ∧
      ∀ I : Finset Lattice, Disjoint B I → (∑ j ∈ I, negativeRow v.val j) < δ := by
  have sum := (summable_masses v.property.1.1
    (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)).1.hasSum
  obtain ⟨R,hr⟩ := (sum.eventually_const_lt (sub_lt_self _ hd)).exists
  let B := R.erase 0
  let A := ∑ j ∈ B, (length j)⁻¹
  have nn : 0 ≤ A := sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
  refine ⟨A,B,nn,fun x => ⟨notMem_erase _ _,?_⟩,?_⟩
  · intro T sub
    have le : (∑ j ∈ T, (length j)⁻¹) ≤ A :=
      sum_le_sum_of_subset_of_nonneg (coe_subset.mp sub)
        (fun _ _ _ => inv_nonneg.mpr (norm_nonneg _))
    exact le.trans (le_mul_of_one_le_right nn (le_add_of_nonneg_right (X_nn x)))
  intro I disj
  have keep : (∑ j ∈ B, negativeRow v.val j) = ∑ j ∈ R, negativeRow v.val j := by
    by_cases h : 0 ∈ R
    · rw [sum_erase_eq_sub h]
      simp [negativeRow,v.property.1.1]
    rw [show B = R from erase_eq_of_notMem h]
  have cost := NegativeBound.state v (B ∪ I)
  rw [sum_union disj, keep] at cost
  change minusOne v.val - δ < ∑ j ∈ R, negativeRow v.val j at hr
  linarith only [cost,hr]

/-- After deleting the fixed list, use the very rows of the packing
for the comparison. No choice of a new list at the later date. -/
theorem changed (v : State) (hd : 0 < δ) :
    ∃ (A : ℝ) (B : Finset Lattice), 0 ≤ A ∧ (∀ x, Allowed x A ↑B) ∧
      ∀ (x : State) (Q : Set Lattice) (G : Finset Order) (L α D ε : ℝ),
        let T := without G (signed ↑B)
        Kept x Q T L α → ε ≤ 1 → ∀ p : Packing T D,
          (1-ε) * (∑ e ∈ T, c x e) < ∑ e ∈ p.covered, c x e →
          α * (1-ε) / Real.sqrt 2 - δ <
            ∑ j ∈ p.covered.image short, negativeRow (x.val-v.val) j := by
  obtain ⟨A,B,nn,allow,tail⟩ := earlier v hd
  refine ⟨A,B,nn,allow,?_⟩
  intro x Q G L α D ε T h he p share
  apply discrepancy h p he share v
  apply tail
  refine disjoint_left.mpr ?_
  intro j hj hit
  obtain ⟨e,he,rfl⟩ := mem_image.mp hit
  obtain ⟨_,_,left,right⟩ := mem_without.mp (p.covered_sub he)
  rcases short_cases e with a|a
  · exact left (Or.inl (a.1 ▸ hj))
  exact right (Or.inl (a.1 ▸ hj))

end
end APulso.SquareChange
