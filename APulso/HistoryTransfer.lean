import APulso.HistoryReversal

/-! Bound all the erased absolute work at one output. The finite
list is free to depend on the output and the state. An output above
its own allowance pays only for the two input slots and the list. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Finset
open scoped InnerProductSpace
noncomputable section

variable {V : Lattice → ℝ} {A : ℝ} {k : ℕ} {v : State} {S : Finset Lattice} {i p : Lattice}

private theorem state_squares (v : State) :
    Summable (fun p => (length p * ‖v.val p‖)^2) := by
  simpa only [profile,pow_one] using (Brocot.squares v 1 (by decide)).summable

private theorem mix_part (zero : V 0 = 0) (nn : ∀ p, 0 ≤ V p)
    (slope : Summable (fun p => (length p * V p)^2))
    (v : State) (i : Lattice) (F : Finset Lattice) :
    (∑ p ∈ F, V p * ‖v.val (i-p)‖) ≤ mixCost V v i := by
  have sm := SupplyConvolution.converges (b := fun p => ‖v.val p‖) zero
    (by simp [v.property.1.1]) slope (state_squares v) i
  exact sm.sum_le_tsum F fun p _ => mul_nonneg (nn p) (norm_nonneg _)

private theorem edge_magnitude (v : State) (p i : Lattice) :
    |edge v p i| ≤ 2 * ‖v.val i‖ * ‖Brocot.incoming v i p‖ := by
  rw [edge,abs_mul,abs_of_pos zero_lt_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) zero_le_two

private theorem edge_output (v : State) (p i : Lattice) :
    |edge v p i| ≤ 2 * length i * ‖v.val i‖ * (‖v.val p‖ * ‖v.val (i-p)‖) := by
  refine (edge_magnitude v p i).trans ?_
  exact (mul_le_mul_of_nonneg_left (ReturnQuota.at_output v i p)
    (by positivity : 0 ≤ 2 * ‖v.val i‖)).trans_eq (by ring)

/-- A list of k ordered terms may be chosen after seeing the output. -/
theorem edge_list_cost (size : S.card ≤ k) (v : State) (i : Lattice) :
    (∑ p ∈ S, |edge v p i|) ≤ 2 * ‖v.val i‖ * Real.sqrt (k * Brocot.inputSquares v i) := by
  refine (sum_le_sum (s := S) (fun p _ => edge_magnitude v p i)).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have nn := Brocot.inputSquares_nn v i
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr ((Brocot.incoming_list v i S).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) nn))

private theorem erased_input (allow : Allowance V) (ha : 1 ≤ A)
    (above : Above V A v i) (off : p ∉ S) :
    |edge v p i - keptEdge V A v S p i| ≤
      2*A*length i*‖v.val i‖ * (V p * ‖v.val (i-p)‖ + V (i-p) * ‖v.val p‖) := by
  have an := zero_le_one.trans ha
  have ln : 0 ≤ length i := norm_nonneg _
  have left := mul_nonneg (allow.nn p) (norm_nonneg (v.val (i-p)))
  have right := mul_nonneg (allow.nn (i-p)) (norm_nonneg (v.val p))
  unfold keptEdge
  split
  · rw [sub_self,abs_zero]
    exact mul_nonneg (by positivity) (add_nonneg left right)
  rename_i miss
  rw [sub_zero]
  have cost : ‖v.val p‖ * ‖v.val (i-p)‖ ≤ A * (V p * ‖v.val (i-p)‖ + V (i-p) * ‖v.val p‖) := by
    by_cases good : Above V A v p
    · have failed := le_of_not_gt (show ¬ A * V (i-p) < ‖v.val (i-p)‖ from
        fun yes => miss ⟨⟨above,good,yes⟩,off⟩)
      rw [mul_comm ‖v.val p‖]
      refine (mul_le_mul_of_nonneg_right failed (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left left) an
    · have failed := le_of_not_gt (show ¬ A * V p < ‖v.val p‖ from good)
      refine (mul_le_mul_of_nonneg_right failed (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right right) an
  exact (edge_output v p i).trans ((mul_le_mul_of_nonneg_left cost
    (by positivity : 0 ≤ 2 * length i * ‖v.val i‖)).trans_eq (by ring))

private theorem erased_off_list (allow : Allowance V) (ha : 1 ≤ A)
    (above : Above V A v i) (F : Finset Lattice) (off : ∀ p ∈ F, p ∉ S) :
    (∑ p ∈ F, |edge v p i - keptEdge V A v S p i|) ≤
      4*A*length i*‖v.val i‖*mixCost V v i := by
  have an := zero_le_one.trans ha
  have ln : 0 ≤ length i := norm_nonneg _
  have part := mix_part allow.zero allow.nn allow.slope v i
  have rev := part (F.image (Equiv.subLeft i))
  rw [sum_image (Equiv.subLeft i).injective.injOn] at rev
  simp only [Equiv.subLeft_apply,sub_sub_cancel] at rev
  refine (sum_le_sum (s := F) fun p hp => erased_input allow ha above (off p hp)).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (part F) rev)
    (by positivity : 0 ≤ 2*A*length i*‖v.val i‖)).trans_eq (by ring)

/-- Charge each erased term on the extra list at most once.
Outside the list either input can be responsible for erasure. -/
theorem kept_abs_le_input (allow : Allowance V) (ha : 1 ≤ A)
    (size : S.card ≤ k) (above : Above V A v i) :
    (∑' p, |edge v p i - keptEdge V A v S p i|) ≤ inputCost V A k v i := by
  apply Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
  intro F
  rw [← sum_inter_add_sum_sdiff F S,add_comm,inputCost]
  refine add_le_add (erased_off_list allow ha above _ (fun _ h => (mem_sdiff.mp h).2)) ?_
  refine le_trans ?_ (edge_list_cost ((card_le_card inter_subset_right).trans size : (F ∩ S).card ≤ k) v i)
  refine sum_le_sum fun p hp => ?_
  have hs := (mem_inter.mp hp).2
  simp [keptEdge,hs]

/-- When the output itself fails the history test, the output cost
alone covers every order. -/
theorem edge_abs_le_output (miss : ¬ Above V A v i) :
    (∑' p, |edge v p i|) ≤ 2*A*length i*V i*mixCost (fun p => ‖v.val p‖) v i := by
  have ln : 0 ≤ length i := norm_nonneg _
  have failed : ‖v.val i‖ ≤ A * V i := le_of_not_gt miss
  apply Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
  intro F
  have part := mix_part (V := fun p => ‖v.val p‖) (by simp [v.property.1.1])
    (fun _ => norm_nonneg _) (state_squares v) v i F
  refine (sum_le_sum (s := F) fun p _ => edge_output v p i).trans ?_
  rw [← mul_sum]
  have dn := mul_nonneg zero_le_two ln
  have step : 2 * length i * ‖v.val i‖ ≤ 2*A*length i*V i :=
    (mul_le_mul_of_nonneg_left failed dn).trans_eq (by ring)
  exact mul_le_mul step part (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ((mul_nonneg dn (norm_nonneg _)).trans step)

/-- Absolute work of all erased terms, including any extra list
of at most k terms on this output. -/
theorem kept_abs_le_history (allow : Allowance V) (ha : 1 ≤ A) (size : S.card ≤ k)
    (v : State) (i : Lattice) :
    (∑' p, |edge v p i - keptEdge V A v S p i|) ≤ historyCost V A k v i := by
  have an := zero_le_one.trans ha
  have ln : 0 ≤ length i := norm_nonneg _
  unfold historyCost
  by_cases hit : Above V A v i
  · refine (kept_abs_le_input allow ha size hit).trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg (mul_nonneg (by positivity) (allow.nn _))
      (tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have gone (p) : keptEdge V A v S p i = 0 :=
    if_neg (fun h => hit h.1.1)
  simp only [gone,sub_zero]
  refine (edge_abs_le_output hit).trans (le_add_of_nonneg_left ?_)
  exact add_nonneg (mul_nonneg (by positivity)
    (tsum_nonneg fun p => mul_nonneg (allow.nn p) (norm_nonneg _))) (by positivity)

theorem keptWork_le_input (allow : Allowance V) (ha : 1 ≤ A)
    (size : S.card ≤ k) (above : Above V A v i) :
    |LineWork.work v i - keptWork V A v S i| ≤ inputCost V A k v i :=
  (keptWork_error_le ..).trans (kept_abs_le_input allow ha size above)

theorem keptWork_le_history (allow : Allowance V) (ha : 1 ≤ A) (size : S.card ≤ k)
    (v : State) (i : Lattice) :
    |LineWork.work v i - keptWork V A v S i| ≤ historyCost V A k v i :=
  (keptWork_error_le ..).trans (kept_abs_le_history allow ha size v i)

end
end APulso.CutFlow
