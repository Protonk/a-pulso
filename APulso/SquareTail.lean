import APulso.SquareCharge
import APulso.SquareOverlap

/-! From dyadic shells to the share of the positive sum in (65).
A cut may depend on the state. The packing used on both sides of the
cut depends only on the surviving labels and the prescribed mark. -/

namespace APulso.SquareTail
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime RelayOrders RelayPositive RelayRoots RelayInterval
open SquarePacking SquareCharge Finset
open scoped Classical
noncomputable section

variable {x : State} {Q : Set Lattice} {F G : Finset Order} {L α ε B : ℝ} {D : ℕ}

/-- Sum the tail starting at any dyadic cut by peeling its first shell.
The factor four uses 1 + 4 / √2 ≤ 4. -/
theorem above (F : Finset Order) (x : State) (hb : 0 ≤ B)
    (shells : ∀ i : ℕ, Real.sqrt (2^i) * (∑ e ∈ block F (2^i), c x e) ≤ B)
    (n : ℕ) :
    Real.sqrt (2^n) * (∑ e ∈ F with (2:ℝ)^n ≤ longest e, c x e) ≤ 4 * B := by
  let part (n j : ℕ) := F.filter fun e =>
    (2:ℝ)^n ≤ longest e ∧ longest e < 2^(n+j)
  have step (j n : ℕ) :
      Real.sqrt (2^n) * (∑ e ∈ part n j, c x e) ≤ 4 * B := by
    induction j generalizing n with
    | zero =>
      have h0 : part n 0 = ∅ := by
        ext e
        simp [part, not_lt]
      rw [h0, sum_empty, mul_zero]
      positivity
    | succ j ih =>
      have disj : Disjoint (block F (2^n)) (part (n+1) j) := by
        apply disjoint_left.mpr
        intro e a b
        have low := (mem_filter.mp b).2.1
        rw [pow_succ'] at low
        exact (not_le.mpr (mem_filter.mp a).2.2) low
      have eq : part n (j+1) = block F (2^n) ∪ part (n+1) j := by
        ext e
        simp only [part, block, mem_filter, mem_union, show n + (j+1) = n+1+j by omega,
          pow_succ' (2:ℝ) n]
        have a : (2:ℝ)^n ≤ 2*2^n := by linarith [show 0 < (2:ℝ)^n by positivity]
        have b : 2*(2:ℝ)^n ≤ 2^(n+1+j) := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        by_cases h : longest e < 2*2^n
        · simp [h,not_le.mpr h,h.trans_le b]
        simp [h,le_of_not_gt h,a.trans (le_of_not_gt h)]
      have hi := ih (n+1)
      rw [pow_succ', Real.sqrt_mul (by norm_num), mul_assoc] at hi
      have bound : Real.sqrt 2 ≥ 4/3 := by
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have tail :
          Real.sqrt (2^n) * (∑ e ∈ part (n+1) j, c x e) ≤ 3 * B := by
        apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt 2 by positivity)
        exact hi.trans (by nlinarith)
      rw [eq, sum_union disj, mul_add]
      linarith only [shells n, tail]
  obtain ⟨R,hR⟩ := (F.finite_toSet.image longest).bddAbove
  obtain ⟨i,_,hi⟩ := exists_nat_pow_near (le_max_right R 1) (show (1:ℝ) < 2 by norm_num)
  let j := i+1
  have hj : R < 2^j := (le_max_left _ _).trans_lt hi
  have eq : (F.filter fun e => (2:ℝ)^n ≤ longest e) = part n j := by
    ext e
    simp only [part, mem_filter]
    exact ⟨fun h => ⟨h.1,h.2,((hR (Set.mem_image_of_mem longest h.1)).trans_lt hj).trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))⟩,fun h => ⟨h.1,h.2.1⟩⟩
  rw [eq]
  exact step j n

/-- The common-column estimate supplies the needed overlap after packing. -/
theorem below_cut (h : Kept x Q G L α) (hl : 0 ≤ L) (sub : F ⊆ G)
    (low : Low F D) (n : ℕ) :
    L * (1+X x) * (∑ e ∈ F with longest e < (2:ℝ)^n, c x e) ≤
      Real.sqrt (2*constant D) * (2:ℝ)^n * (∑ e ∈ G, c x e) := by
  refine below h hl sub (C := constant D) (by unfold constant; positivity) n ?_
  intro i _
  have hl' := low.mono (filter_subset (fun e => (2:ℝ)^i ≤ longest e ∧ longest e < 2*2^i) F)
  have hs := hl'.shell (r := 2^i) (by positivity)
  push_cast at hs
  exact hs fun _ he => (mem_filter.mp he).2.2
/-- Choosing the cut at scale m²(1+X) gives a uniform estimate
whenever L ≥ m⁴. Here a and b are the sums below and above the cut. -/
private theorem combine {a b m cutoff x z s K C : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hp : 0 < α) (big : α*z < s) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hm : 1 ≤ m) (hl : m^4 ≤ L)
    (lo : m^2*(1+x) ≤ cutoff) (hi : cutoff ≤ 2*(m^2*(1+x)))
    (ha : L*(1+x)*a ≤ K*cutoff*s)
    (hb : Real.sqrt cutoff * b ≤ 4*(C*Real.sqrt x*z)) :
    m*(a+b) ≤ (2*K+4*C/α)*s := by
  have hs : 0 < s := (mul_nonneg hp.le hz).trans_lt big
  have mp : 0 < m := zero_lt_one.trans_le hm
  have ml : m^2*m ≤ L := by
    rw [← pow_succ]
    exact (pow_le_pow_right₀ hm (show 2+1 ≤ 4 by decide)).trans hl
  have small : m*a ≤ 2*K*s := by
    by_cases h : a ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos mp.le h).trans (by positivity)
    have h' := le_of_not_ge h
    apply le_of_mul_le_mul_left _ (show 0 < m^2*(1+x) by positivity)
    calc
      _ = m^2*m*(1+x)*a := by ring
      _ ≤ L*(1+x)*a := by gcongr
      _ ≤ K*cutoff*s := ha
      _ ≤ K*(2*(m^2*(1+x)))*s := by gcongr
      _ = _ := by ring
  have large : m*b ≤ 4*C/α*s := by
    have pos : 0 < Real.sqrt cutoff := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) lo)
    have wm : m * Real.sqrt x ≤ Real.sqrt cutoff := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt hx]
      exact (mul_le_mul_of_nonneg_left (by linarith : x ≤ 1+x) (sq_nonneg _)).trans lo
    apply le_of_mul_le_mul_left _ pos
    calc
      _ = m*(Real.sqrt cutoff*b) := by ring
      _ ≤ m*(4*(C*Real.sqrt x*z)) := by gcongr
      _ = 4*C*(m*Real.sqrt x)*z := by ring
      _ ≤ 4*C*Real.sqrt cutoff*(s/α) := by
        have lt : z < s/α := by rw [lt_div_iff₀ hp, mul_comm]; exact big
        gcongr
      _ = _ := by ring
  rw [mul_add,add_mul]
  exact add_le_add small large

/-- The only input still needed is the estimate on a single large shell. -/
theorem remainder (h : Kept x Q G L α) (hp : 0 < α) (sub : F ⊆ G)
    (low : Low F D) {m C : ℝ} (hc : 0 ≤ C) (hm : 1 ≤ m) (hl : m^4 ≤ L)
    (shells : ∀ i : ℕ, Real.sqrt (2^i) * (∑ e ∈ block F (2^i), c x e) ≤
      C * Real.sqrt (X x) * Z x) :
    m * (∑ e ∈ F, c x e) ≤
      (2 * Real.sqrt (2*constant D) + 4*C/α) * ∑ e ∈ G, c x e := by
  have hx := X_nn x
  have hz := Z_nn x
  have start : 1 ≤ m^2*(1+X x) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hm) (le_add_of_nonneg_right hx)
  obtain ⟨i,hi,hj⟩ := exists_nat_pow_near start (show (1:ℝ) < 2 by norm_num)
  have upper : (2:ℝ)^(i+1) ≤ 2*(m^2*(1+X x)) := by rw [pow_succ']; gcongr
  have hl' : 0 ≤ L := le_trans (by positivity) hl
  have ha := below_cut h hl' sub low (i+1)
  have hb := above F x (by positivity : 0 ≤ C * Real.sqrt (X x) * Z x) shells (i+1)
  have both := combine hx hz hp h.big (Real.sqrt_nonneg _) hc hm hl hj.le upper ha hb
  have split := sum_filter_add_sum_filter_not F (fun e => longest e < (2:ℝ)^(i+1)) (c x)
  simp only [not_lt] at split
  rw [split] at both
  exact both

end
end APulso.SquareTail
