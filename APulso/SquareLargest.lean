import APulso.RelayReuse
import Mathlib.Data.Finset.Powerset

/-! Keep the T largest weights on a finite set. Choices at different
dyadic sizes may be independent. A sum of squares controls their
simultaneous cost without a factor counting the sizes. -/

namespace APulso.SquareLargest
open Finset
open scoped Classical
noncomputable section

variable {α : Type*}

/-- When T exceeds the size of Q take the entire set. Otherwise
maximality lets us exchange any chosen point for any outsider. -/
theorem largest (Q : Finset α) (w : α → ℝ) (T : ℕ) :
    ∃ S ⊆ Q, S.card ≤ T ∧ ∀ q ∈ Q, q ∉ S → T * w q ≤ ∑ b ∈ S, w b := by
  by_cases small : Q.card ≤ T
  · exact ⟨Q,Subset.rfl,small,fun _ hq hn => (hn hq).elim⟩
  obtain ⟨S,hS,best⟩ := exists_max_image (Q.powersetCard T) (fun A => ∑ b ∈ A, w b)
    (powersetCard_nonempty.mpr (le_of_not_ge small))
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hS
  refine ⟨S,sub,card.le,fun q hq hn => ?_⟩
  have step (b) (hb : b ∈ S) : w q ≤ w b := by
    have hne : q ∉ S.erase b := fun h => hn (mem_of_mem_erase h)
    have good : insert q (S.erase b) ∈ Q.powersetCard T := by
      refine mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hq,(erase_subset _ _).trans sub⟩,?_⟩
      rw [card_insert_of_notMem hne, card_erase_add_one hb, card]
    have better := best _ good
    rw [sum_insert hne, ← sum_erase_add _ w hb] at better
    linarith
  simpa only [sum_const, nsmul_eq_mul, card] using sum_le_sum step

def pick (Q : Finset α) (w : α → ℝ) (T : ℕ) := (largest Q w T).choose

theorem pick_sub (Q : Finset α) (w : α → ℝ) (T : ℕ) : pick Q w T ⊆ Q :=
  (largest Q w T).choose_spec.1

theorem pick_card (Q : Finset α) (w : α → ℝ) (T : ℕ) : (pick Q w T).card ≤ T :=
  (largest Q w T).choose_spec.2.1

theorem outside {Q : Finset α} {w : α → ℝ} {T : ℕ} {q : α}
    (hq : q ∈ Q) (hn : q ∉ pick Q w T) :
    T * w q ≤ ∑ b ∈ pick Q w T, w b :=
  (largest Q w T).choose_spec.2.2 q hq hn

/-- When the next allowance doubles, the previous total s contributes
2 s²/T. The loss in the inequality is exactly (s - 2 T m)²/T. -/
private theorem doubling {T : ℝ} (hT : 0 < T) (s m : ℝ) :
    2*m*s + T*m^2 + 2*(s+T*m)^2/(2*T) ≤ 2*s^2/T + 6*(m^2*T) := by
  field_simp
  nlinarith only [sq_nonneg (s - 2*T*m)]

private theorem step (Q S : Finset α) (f : α → ℝ) {T m : ℝ}
    (hf : ∀ q ∈ Q, 0 ≤ f q) (hT : 0 < T) (hm : 0 ≤ m)
    (sub : S ⊆ Q) (card : (S.card : ℝ) ≤ T) :
    (∑ q ∈ Q, (f q + if q ∈ S then m else 0)^2) +
      2 * (∑ q ∈ Q, (f q + if q ∈ S then m else 0))^2 / (2*T) ≤
      (∑ q ∈ Q, (f q)^2) + 2 * (∑ q ∈ Q, f q)^2 / T + 6 * (m^2*T) := by
  let d (q : α) := if q ∈ S then m else 0
  let s := ∑ q ∈ Q, f q
  have dn (q) : 0 ≤ d q := by unfold d; split <;> simp [hm]
  have dm (q) : d q ≤ m := by unfold d; split <;> simp [hm]
  have ds : (∑ q ∈ Q, d q) ≤ T*m := by
    simp only [d, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, sum_const,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card hm
  have lin : (∑ q ∈ Q, (f q + d q))^2 ≤ (s + T*m)^2 := by
    apply pow_le_pow_left₀ (sum_nonneg fun q hq => add_nonneg (hf q hq) (dn q)) _ 2
    rw [sum_add_distrib]
    exact add_le_add le_rfl ds
  have quad : (∑ q ∈ Q, (f q + d q)^2) ≤
      (∑ q ∈ Q, (f q)^2) + (2*m*s + T*m^2) := by
    calc
      _ ≤ ∑ q ∈ Q, ((f q)^2 + (2*m*f q + m*d q)) := by
        refine sum_le_sum fun q hq => ?_
        nlinarith only [mul_le_mul_of_nonneg_right (dm q) (hf q hq),
          mul_le_mul_of_nonneg_right (dm q) (dn q)]
      _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum]
        exact add_le_add le_rfl (add_le_add le_rfl
          ((mul_le_mul_of_nonneg_left ds hm).trans_eq (by ring)))
  refine (add_le_add quad (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left lin (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 2*T))).trans ?_
  linarith only [doubling hT s m]

private def tally (S : ℕ → Finset α) (m : ℕ → ℝ) (n : ℕ) (q : α) : ℝ :=
  ∑ i ∈ range n, if q ∈ S i then m i else 0

private theorem potential (Q : Finset α) (S : ℕ → Finset α) (m : ℕ → ℝ)
    {r : ℝ} (hr : 0 < r) (n : ℕ)
    (nn : ∀ i < n, 0 ≤ m i) (sub : ∀ i < n, S i ⊆ Q)
    (card : ∀ i < n, ((S i).card : ℝ) ≤ (2:ℝ)^i*r) :
    (∑ q ∈ Q, (tally S m n q)^2) +
      2 * (∑ q ∈ Q, tally S m n q)^2 / ((2:ℝ)^n*r) ≤
      6 * ∑ i ∈ range n, (m i)^2 * ((2:ℝ)^i*r) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have old := ih (fun i hi => nn i (Nat.lt_succ_of_lt hi))
      (fun i hi => sub i (Nat.lt_succ_of_lt hi))
      (fun i hi => card i (Nat.lt_succ_of_lt hi))
    have nonneg (q) (_ : q ∈ Q) : 0 ≤ tally S m n q := by
      refine sum_nonneg fun i hi => ?_
      split
      · exact nn i (Nat.lt_succ_of_lt (mem_range.mp hi))
      exact le_rfl
    have new := step Q (S n) _ nonneg (by positivity : 0 < (2:ℝ)^n*r)
      (nn n (Nat.lt_succ_self n)) (sub n (Nat.lt_succ_self n)) (card n (Nat.lt_succ_self n))
    have eq (q) : tally S m (n+1) q =
        tally S m n q + if q ∈ S n then m n else 0 := sum_range_succ _ _
    simp only [eq, pow_succ' (2:ℝ) n, mul_assoc (2 : ℝ), sum_range_succ, mul_add]
    exact new.trans (add_le_add old le_rfl)

/-- Bound a sum over arbitrary choices with geometrically increasing
cardinality limits. In particular the maximizing sets need not be nested. -/
theorem squared (Q : Finset α) (w : α → ℝ) (a : ℕ → ℝ) (S : ℕ → Finset α)
    (n : ℕ) {r X Z : ℝ} (hr : 0 < r) (nn : ∀ i < n, 0 ≤ a i)
    (sub : ∀ i < n, S i ⊆ Q) (card : ∀ i < n, ((S i).card : ℝ) ≤ (2:ℝ)^i*r)
    (ha : (∑ i ∈ range n, a i ^ 2) ≤ X) (hw : (∑ q ∈ Q, w q ^ 2) ≤ Z) :
    (∑ i ∈ range n, a i * (∑ q ∈ S i, w q) / Real.sqrt ((2:ℝ)^i*r))^2 ≤ 6 * X * Z := by
  let m (i : ℕ) := a i / Real.sqrt ((2:ℝ)^i*r)
  have mt (i) : m i ^ 2 * ((2:ℝ)^i*r) = a i ^ 2 := by
    unfold m
    rw [div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have pot := potential Q S m hr n (fun i hi => div_nonneg (nn i hi) (by positivity)) sub card
  simp only [mt] at pot
  have bd := (le_add_of_nonneg_right (by positivity)).trans
    (pot.trans (mul_le_mul_of_nonneg_left ha (by norm_num)))
  have eq : (∑ i ∈ range n, a i * (∑ q ∈ S i, w q) / Real.sqrt ((2:ℝ)^i*r)) =
      ∑ q ∈ Q, tally S m n q * w q := by
    simp only [tally, sum_mul, ite_mul, zero_mul]
    rw [sum_comm (s := Q)]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub i (mem_range.mp hi)),
      ← mul_sum]
    unfold m
    ring
  have hx : 0 ≤ X := (sum_nonneg fun _ _ => sq_nonneg _).trans ha
  rw [eq]
  exact (sum_mul_sq_le_sq_mul_sq Q (tally S m n) w).trans
    (mul_le_mul bd hw (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

theorem bound (Q : Finset α) (w : α → ℝ) (a : ℕ → ℝ) (S : ℕ → Finset α)
    (n : ℕ) {r X Z : ℝ} (hr : 0 < r) (nn : ∀ i < n, 0 ≤ a i)
    (sub : ∀ i < n, S i ⊆ Q) (card : ∀ i < n, ((S i).card : ℝ) ≤ (2:ℝ)^i*r)
    (ha : (∑ i ∈ range n, a i ^ 2) ≤ X) (hw : (∑ q ∈ Q, w q ^ 2) ≤ Z) :
    (∑ i ∈ range n, a i * (∑ q ∈ S i, w q) / Real.sqrt ((2:ℝ)^i*r)) ≤
      3 * Real.sqrt X * Real.sqrt Z := by
  have hx : 0 ≤ X := (sum_nonneg fun _ _ => sq_nonneg _).trans ha
  have hz : 0 ≤ Z := (sum_nonneg fun _ _ => sq_nonneg _).trans hw
  apply le_of_sq_le_sq _ (by positivity)
  refine (squared Q w a S n hr nn sub card ha hw).trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hz]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hx) hz

/-- Apply the simultaneous bound to a largest subset at each size. -/
theorem picked (Q : Finset α) (w : α → ℝ) (a : ℕ → ℝ) (n : ℕ)
    {r : ℕ} {X Z : ℝ} (hr : 0 < r) (nn : ∀ i < n, 0 ≤ a i)
    (ha : (∑ i ∈ range n, a i ^ 2) ≤ X) (hw : (∑ q ∈ Q, w q ^ 2) ≤ Z) :
    (∑ i ∈ range n, a i * (∑ q ∈ pick Q w (2^i*r), w q) / Real.sqrt ((2:ℝ)^i*r)) ≤
      3 * Real.sqrt X * Real.sqrt Z := by
  refine bound Q w a (fun i => pick Q w (2^i*r)) n (r := r) (by positivity)
    nn (fun i _ => pick_sub ..) (fun i _ => ?_) ha hw
  exact_mod_cast pick_card Q w (2^i*r)

end
end APulso.SquareLargest
