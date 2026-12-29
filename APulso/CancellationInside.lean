import APulso.CancellationCoast
import APulso.CancellationRows
import APulso.CancellationSign

/-! At any positive target level the lower rows, an arbitrarily long
cancellation and the next signed derivative can be prescribed together. -/

namespace APulso.Agreement
open Set Filter
open scoped Topology
noncomputable section

variable {H t : ℝ}

theorem coast_predict (n m : ℕ) (b : ℕ → ℝ) (R : ℝ) (ht : t ∈ Ico 0 H) :
    ∃ a, OnCoast a (n+m+1) H ∧ (∀ j ≤ n, a j t = b j) ∧
      (∀ k < m, jet k (reversed a (n+1)) t = 0) ∧ jet m (reversed a (n+1)) t = R := by
  let f (j : ℕ) (_ : ℝ) := b j
  let p (j : ℕ) := prediction n j f t
  let d := OddPair.step t
  have hd : 0 < d := by unfold d OddPair.step; positivity
  let target (i : ℕ) := if i ≤ n then reversed f i t else
    if i = n+m+1 then p (m+1) + R / d^m else p (i-n)
  obtain ⟨a,h,vals⟩ := prescribe_reversed (n+m+1) (by omega) ht target
  have first (i) (hi : i ≤ n) : a i t = f i t := by
    have eq := vals i (by omega)
    rw [show target i = reversed f i t from if_pos hi, reversed, reversed] at eq
    exact mul_left_cancel₀ (by simp : (-1 : ℝ)^i ≠ 0) eq
  have quiet : ∀ k < m, jet k (reversed a (n+1)) t = 0 := by
    apply (h.law.predict_iff n m ht).mpr
    intro j hj
    rw [prediction_congr n j first, vals _ (by omega)]
    cases j with
    | zero => simp [target]
    | succ j =>
      rw [show target (n+(j+1)) = p (n+(j+1)-n) from
        (if_neg (by omega : ¬n+(j+1) ≤ n)).trans (if_neg (by omega))]
      simp [p]
  refine ⟨a,h,first,quiet,?_⟩
  rw [h.law.predict_rate n m ht quiet, prediction_congr n _ first, vals _ le_rfl]
  change d^m * (target _ - p (m+1)) = R
  unfold target
  rw [if_neg (by omega), if_pos rfl, add_sub_cancel_left, mul_div_cancel₀ _ (pow_ne_zero _ hd.ne')]

/-- Even the sign immediately after the cancellation can be chosen. -/
theorem coast_departure (n m : ℕ) (b : ℕ → ℝ) {R : ℝ} (hR : R ≠ 0) (ht : t ∈ Ico 0 H) :
    ∃ a, OnCoast a (n+m+1) H ∧ (∀ j ≤ n, a j t = b j) ∧
      (∀ k < m, jet k (reversed a (n+1)) t = 0) ∧ jet m (reversed a (n+1)) t = R ∧
      ∀ᶠ x in 𝓝[>] t, 0 < R * reversed a (n+1) x := by
  obtain ⟨a,h,init,zero,rate⟩ := coast_predict n m b R ht
  refine ⟨a,h,init,zero,rate,?_⟩
  have c := h.law.predict_jet_cont (fun j => (h.cont j).mono Ico_subset_Icc_self) n
  have pos := right_sign (g := fun k => jet k (reversed a (n+1))) ht
    (fun k _ => c k) (fun k _ _ hx => h.law.predict_jet n k hx) zero (rate ▸ hR)
  filter_upwards [pos] with x hx
  rw [← rate]
  exact hx 0 (Nat.zero_le m)

end
end APulso.Agreement
