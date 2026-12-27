import APulso.RecentSupply
import APulso.WorkMask
import APulso.Drawdown

/-! Two tests at the same late date. Total negative work has escaped
every fixed list and envelope. At many growing rows, help by presence
has escaped a larger list and a larger envelope. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter
noncomputable section

variable {a u v : State} {M L b s H : ℝ} {N : ℕ}

theorem donor_outside (hL : 1 ≤ L) (A : Finset Lattice)
    (small : L * (∑' k, coveredWork u v M A k) < drawdown u) :
    ∃ k ∉ A, M * ‖v.val k‖ < ‖u.val k‖ ∧ rowWork u k < 0 := by
  have nn : 0 ≤ ∑' k, coveredWork u v M A k :=
    tsum_nonneg fun _ => by unfold coveredWork; split <;> positivity
  by_contra! none
  apply (not_le_of_gt ((le_mul_of_one_le_left nn hL).trans_lt small))
  apply hasSum_le _ (drawdown_sum u) (coveredWork_sum u v M A).hasSum
  intro k
  unfold coveredWork
  split
  · exact max_le (neg_le_abs _) (abs_nonneg _)
  · rename_i ne
    exact max_le (neg_nonpos.mpr
      (none k (not_or.mp ne).1 (lt_of_not_ge (not_or.mp ne).2))) le_rfl

theorem donor_history (hb : 0 ≤ b) (bs : b ≤ s) (live : s ∈ (flowPrefix a).attained)
    (hM : 1 ≤ M) (hL : 1 ≤ L) (A : Finset Lattice)
    (small : let w := PeriodicIVP.flow.value a
             L * (∑' k, coveredWork (w s) (w b) M A k) < drawdown (w s)) :
    let w := PeriodicIVP.flow.value a
    ∃ k ∉ A, M * ‖(w b).val k‖ < ‖(w s).val k‖ ∧ rowWork (w s) k < 0 ∧
      gain (w s) k < 0 ∧ ∃ r ∈ Ico b s, 0 < gain (w r) k := by
  obtain ⟨k,hk,more,paid⟩ := donor_outside hL A small
  exact ⟨k,hk,more,paid,(donor_signs _ _ paid).1,grew_before hb bs live k
    ((le_mul_of_one_le_left (norm_nonneg _) hM).trans_lt more)⟩

theorem Supplied.helper_history {q : Lattice} (hb : 0 ≤ b) (bs : b ≤ s)
    (live : s ∈ (flowPrefix a).attained) (hN : 1 ≤ N) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (h : Supplied (PeriodicIVP.flow.value a s) (PeriodicIVP.flow.value a b) q N M L)
    (A : Finset Lattice) (size : A.card ≤ N) :
    let w := PeriodicIVP.flow.value a
    ∃ k ∉ A, M * Real.sqrt N * ‖(w b).val k‖ < ‖(w s).val k‖ ∧
      0 < effect (w s) k (w s).val q ∧ ∃ r ∈ Ico b s, 0 < gain (w r) k := by
  obtain ⟨k,hk,more,helps⟩ := h.helper (zero_le_one.trans hM) hL A size
  have n : (1:ℝ) ≤ N := by exact_mod_cast hN
  have big := one_le_mul_of_one_le_of_one_le hM (Real.one_le_sqrt.mpr n)
  exact ⟨k,hk,more,helps,grew_before hb bs live k
    ((le_mul_of_one_le_left (norm_nonneg _) big).trans_lt more)⟩

theorem large_drawdown (u : State) (R : ℝ)
    (rise : 24920064 * R ^ 2 * N * slopeSize u < production u - loss u) :
    R * Real.sqrt N < drawdown u := by
  apply lt_of_pow_lt_pow_left₀ 2 (drawdown_nn u)
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ))]
  by_contra! small
  have le := mul_le_mul_of_nonneg_left small (by unfold slopeSize; positivity :
    0 ≤ 24920064 * slopeSize u)
  linarith only [rise,le,drawdown_bound u]

/-- The two lists play different roles. The bound K on a list of
net donors is fixed before the window. At each chosen recipient a
list of N helpers may still be discarded after seeing the recipient. -/
theorem late_supply (stop : PeriodicIVP.flow.limit a = some H)
    (hb : b ∈ Ico 0 H) (K : ℕ) (hM : 1 ≤ M) (hL : 1 ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∃ s ∈ Ico (opening H n) (start H n),
      b ≤ s ∧ s ∈ (flowPrefix a).attained ∧
      let u := PeriodicIVP.flow.value a s
      let v := PeriodicIVP.flow.value a b
      M * Real.sqrt n < drawdown u ∧
      (∀ A : Finset Lattice, A.card ≤ K →
        L * (∑' k, coveredWork u v M A k) < drawdown u) ∧
      ∀ F : Finset Lattice, F.card ≤ n → ∃ q ∉ F, Supplied u v q n M L := by
  let v := PeriodicIVP.flow.value a b
  let B := 2 * Real.sqrt (energy a) * (M * wiener v.val + Real.sqrt (K * energy a))
  let R := M + L * B
  let C := energy a + 4 * L ^ 2 * (energy a + M ^ 2 * plusOne v.val ^ 2)
  have w : 0 ≤ wiener v.val := tsum_nonneg fun _ => norm_nonneg _
  have e := energy_nn a
  have mp : 0 < M := zero_lt_one.trans_le hM
  have lp : 0 < L := zero_lt_one.trans_le hL
  have bp : 0 ≤ B := by unfold B; positivity
  have cp : 0 ≤ C := by unfold C; positivity
  let T := 1 + 24920064 * R ^ 2 + C
  have tp : 0 < T := by unfold T; positivity
  filter_upwards [late_rise_below stop T tp,opening_late hb.2] with n h after
  obtain ⟨s,hs,live,low,rise⟩ := h
  let u := PeriodicIVP.flow.value a s
  have y : 0 ≤ slopeSize u := sq_nonneg _
  have eu : energy u ≤ energy a := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (FlowEnergy.nonincrease a live.1 live.2) 2
  have rapid : T * n * slopeSize u < production u - loss u :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (by positivity)) rise
  have big : R * Real.sqrt n < drawdown u := by
    apply large_drawdown
    have r : 24920064 * R ^ 2 ≤ T := by unfold T; linarith
    exact lt_of_le_of_lt (by gcongr) rapid
  refine ⟨s,hs,after.trans hs.1,live,?_,?_,supplied_outside u v M L ?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg lp.le bp)) (Real.sqrt_nonneg _)) big
  · intro A size
    have bound : (∑' k, coveredWork u v M A k) ≤ B * Real.sqrt (slopeSize u) :=
      coveredWork_bound v mp.le eu size
    have small : slopeSize u ≤ n := by
      change slopeSize u < (n:ℝ)/16384 at low
      linarith only [low,Nat.cast_nonneg (α := ℝ) n]
    apply lt_of_le_of_lt _ big
    calc
      _ ≤ L * (B * Real.sqrt (slopeSize u)) := mul_le_mul_of_nonneg_left bound lp.le
      _ = L * B * Real.sqrt (slopeSize u) := by ring
      _ ≤ R * Real.sqrt n := by
        have rb : L * B ≤ R := le_add_of_nonneg_left mp.le
        gcongr
  · have r : energy u + 4 * L ^ 2 * (energy u + M ^ 2 * plusOne v.val ^ 2) ≤ T := by
      refine le_trans (b := C) (by unfold C; gcongr) ?_
      exact le_add_of_nonneg_left (by positivity)
    exact lt_of_le_of_lt (by gcongr) rapid

end
end APulso.Brocot
