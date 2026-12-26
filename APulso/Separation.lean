import APulso.Accuracy

/-! With identical public records, one separating late question per
pair forces distinct messages. A finite family can always be encoded
by naming its member. The question set itself can be infinite. -/

namespace APulso

variable {H R I : Type*} {ε : ℝ} {n b : ℕ}

/-- Restrict the histories or the menu without changing the message. -/
theorem ApproxWithBits.restrict {record : H → R} {answer : H → I → ℝ}
    (scheme : ApproxWithBits record answer ε b)
    {G J : Type*} (family : G → H) (ask : J → I) :
    ApproxWithBits (record ∘ family) (fun g j => answer (family g) (ask j)) ε b := by
  obtain ⟨send, read, ok⟩ := scheme
  exact ⟨send ∘ family, fun r msg j => read r msg (ask j),
    fun g j => ok (family g) (ask j)⟩

/-- The distinguishing question may depend on both histories. Its gap
must be strict since a midpoint can serve two values at distance `2 * ε`. -/
theorem ApproxWithBits.separated_le {record : H → R} {answer : H → I → ℝ}
    (scheme : ApproxWithBits record answer ε b) (family : Fin n → H)
    (same : ∀ j k, record (family j) = record (family k))
    (apart : ∀ j k, j ≠ k → ∃ i, 2 * ε < |answer (family j) i - answer (family k) i|) :
    n ≤ 2 ^ b := by
  obtain ⟨send, close⟩ := (approxWithBits_iff _ _ _ _).mp scheme
  have inj : Function.Injective (send ∘ family) := by
    intro j k msg
    by_contra ne
    obtain ⟨i, gap⟩ := apart j k ne
    exact gap.not_ge (close _ _ (same j k) msg i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

/-- A menu inside a larger set of allowed questions suffices for a
lower bound. For each history a single question separates it from all
others in the family. -/
theorem ApproxWithBits.diagonal_le {record : H → R} {answer : H → I → ℝ}
    (scheme : ApproxWithBits record answer ε b) (family : Fin n → H)
    (same : ∀ j k, record (family j) = record (family k)) (ask : Fin n → I)
    (gap : ∀ j k, j ≠ k → 2 * ε < |answer (family j) (ask j) - answer (family k) (ask j)|) :
    n ≤ 2 ^ b :=
  scheme.separated_le family same (fun j k ne => ⟨ask j, gap j k ne⟩)

variable {record : Fin n → R} {answer : Fin n → I → ℝ}

/-- On the separated family itself the counting bound is sharp,
including zero or one possible history. -/
theorem approxWithBits_separated_iff (he : 0 ≤ ε)
    (same : ∀ j k, record j = record k)
    (apart : ∀ j k, j ≠ k → ∃ i, 2 * ε < |answer j i - answer k i|) :
    ApproxWithBits record answer ε b ↔ n ≤ 2 ^ b := by
  constructor
  · exact fun scheme => scheme.separated_le id same apart
  · intro width
    obtain ⟨code⟩ : Nonempty (Fin n ↪ (Fin b → Bool)) := by
      apply Function.Embedding.nonempty_of_card_le
      simpa [Fintype.card_fun] using width
    apply (approxWithBits_iff _ _ _ _).mpr
    refine ⟨code, fun j k _ msg i => ?_⟩
    rw [code.injective msg, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) he

/-- Take `ask = id` for a square table, or name the same questions
inside a larger menu. Encoding the index works for every column. -/
theorem approxWithBits_diagonal_iff (he : 0 ≤ ε)
    (same : ∀ j k, record j = record k) (ask : Fin n → I)
    (gap : ∀ j k, j ≠ k → 2 * ε < |answer j (ask j) - answer k (ask j)|) :
    ApproxWithBits record answer ε b ↔ n ≤ 2 ^ b :=
  approxWithBits_separated_iff he same (fun j k ne => ⟨ask j, gap j k ne⟩)

end APulso
