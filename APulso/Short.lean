import APulso.Memory

/-! The entire family of hidden sign choices fits the same short time
interval. Increasing the number of loops decreases the action. -/

namespace APulso.Loops
open APulso.Replay APulso.Shear Filter Real
open scoped Topology

variable {n N : ℕ} (h : 0 < N)

/-- All three gaps count, including the first half-life at rest. -/
theorem book_elapsed (s : Fin n → Bool) :
    (execute h (book s) (book_valid s)).elapsed =
      (3 * n : ℕ) * (log 2 / (N : ℝ)^2) := by
  have durations : (book s).map (duration N) =
      (book s).map (Function.const Move (log 2 / (N : ℝ)^2)) := by
    apply List.map_congr_left
    intro c hc
    simp [duration, book_half s c hc, one_div]
  rw [execute_elapsed, durations, List.map_const, List.sum_replicate, nsmul_eq_mul, book_length]

private theorem accumulated (r : ℝ) (bs : List Bool) (f : Frame) (hx : f.x = 0) :
    (run f (bs.flatMap (block r))).action = f.action + bs.length * (3*r^2/4) := by
  induction bs generalizing f with
  | nil => simp
  | cons b bs ih =>
    have pair : (run f (block r b)).x = 0 ∧
        (run f (block r b)).action = f.action + 3*r^2/4 := by
      cases b <;> simp [block, step, hx] <;> constructor <;> ring
    rw [List.flatMap_cons, run_append, ih _ pair.1, pair.2, List.length_cons]
    push_cast
    ring

/-- The two active coasts per block spend 3r²/4 together. -/
theorem book_action (s : Fin n → Bool) (hn : 0 < n) :
    (execute h (book s) (book_valid s)).action = 1 / (192 * (n : ℝ)) := by
  rw [execute_action, book, accumulated _ _ rest rfl, List.length_ofFn]
  simp only [rest, zero_add]
  field_simp
  norm_num

/-- Choose a single frequency before any of the signs are selected. -/
theorem short_books (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (N : ℕ) (h : 0 < N), ∀ s : Fin n → Bool,
      (execute h (book s) (book_valid s)).elapsed < ε := by
  have grow := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim : Tendsto (fun k : ℕ => (3*n : ℕ) * (log 2 / (k : ℝ)^2)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_const_nhds (x := log 2)).div_atTop grow).const_mul ((3*n : ℕ) : ℝ)
  obtain ⟨k,hk,hε⟩ := ((eventually_gt_atTop (0:ℕ)).and (lim.eventually (gt_mem_nhds he))).exists
  exact ⟨k, hk, fun s => (book_elapsed hk s).trans_lt hε⟩

/-- No fixed number of extra bits suffices even with both time and
action arbitrarily small and a common strict price bound. -/
theorem short_obstruction (b : ℕ) {z ε : ℝ} (hz : z ≠ 0) (he : 0 < ε) :
    ∃ (n N : ℕ) (h : 0 < N),
      (∀ s : Fin n → Bool, let w := execute h (book s) (book_valid s)
        w.elapsed < ε ∧ w.action < ε ∧ w.cost ≤ 3/4) ∧
      ¬ WithBits (observed h (n := n)) (fun s => question rest z (book s)) b := by
  have lim : Tendsto (fun k : ℕ => 1 / (192 * (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  obtain ⟨k,hk,hε⟩ := ((eventually_gt_atTop b).and (lim.eventually (gt_mem_nhds he))).exists
  obtain ⟨m,hm,short⟩ := short_books k he
  exact ⟨k, m, hm, fun s => ⟨short s,
    (book_action hm s ((Nat.zero_le b).trans_lt hk)).trans_lt hε, book_cost hm s⟩,
    fun enc => hk.not_ge ((bits_iff hm hz k b).mp enc)⟩

end APulso.Loops
