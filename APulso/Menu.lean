import APulso.Memory
import APulso.Comparison
import APulso.Short

/-! A public menu of k yes/no questions. The slot is chosen after the
sender's message. Each comparison uses two attained Toromi histories. -/

namespace APulso.Loops
open APulso.Replay APulso.Shear
noncomputable section
variable {n k N : ℕ} (h : 0 < N)

/-- Would one additional positive kick, just after the first kick of
this block, have increased the final discounted switch-off reading? -/
def improves (s : Fin n → Bool) (j : Fin n) : Bool :=
  decide (terminalQ h _ (book_valid s) <
    terminalQ h _ (insertAfter_valid (book_valid s) (3*j.val) (1/(24*n))))

theorem improves_eq (s : Fin n → Bool) (j : Fin n) :
    improves h s j = !(s j) := by
  have slot : 3*j.val < (book s).length := by rw [book_length]; omega
  apply Bool.eq_iff_iff.mpr
  rw [improves, decide_eq_true_eq, ← slot_iff h (book_valid s) slot,
    Loops.improves_iff, Bool.not_eq_true']

/-- Announce any k distinct blocks, then ask about just one of them.
The message cost is exactly k bits even with the full public record. -/
theorem menu_iff (menu : Fin k ↪ Fin n) (b : ℕ) :
    WithBits (observed h) (fun signs i => improves h signs (menu i)) b ↔ k ≤ b := by
  apply menu_bits_iff (observed_eq h)
  intro pattern
  refine ⟨Function.extend menu (fun i => !(pattern i)) (fun _ => false), ?_⟩
  funext i
  simp only [improves_eq, menu.injective.extend_apply, Bool.not_not]

/-- The additional intervention costs at most 1/8 before discounting. -/
theorem comparison_cost (s : Fin n → Bool) (j : Fin n) :
    (execute h _ (insertAfter_valid (book_valid s) (3*j.val) (1/(24*n)))).cost ≤ 7/8 := by
  refine (replay_cost h s (3*j.val) (1/(24*n))).trans ?_
  have one : (1:ℝ) ≤ n := by exact_mod_cast j.pos
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(24*n))]
  have e : (1:ℝ)/(24*n) ≤ 1/24 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  linarith only [e]

/-- Even a single yes/no question can defeat any fixed bit allowance
under arbitrarily tight time and action ceilings. -/
theorem short_comparisons (b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (n N : ℕ) (h : 0 < N),
      (∀ s : Fin n → Bool, let w := execute h (book s) (book_valid s)
        w.elapsed < ε ∧ w.action < ε ∧ w.cost ≤ 3/4 ∧
          ∀ j : Fin n, (execute h _ (insertAfter_valid (book_valid s)
            (3*j.val) (1/(24*n)))).cost ≤ 7/8) ∧
      ¬ WithBits (observed h (n := n)) (improves h) b := by
  obtain ⟨n, N, h, small, needs⟩ := short_obstruction b one_ne_zero he
  refine ⟨n, N, h, fun s => ⟨(small s).1, (small s).2.1, (small s).2.2,
    comparison_cost h s⟩, ?_⟩
  intro enc
  have le := (menu_iff h (Function.Embedding.refl (Fin n)) b).mp enc
  exact needs ((bits_iff h one_ne_zero n b).mpr le)

end
end APulso.Loops
