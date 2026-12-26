import APulso.Response

/-! A record is sufficient for a question when a single decoder works on
every compatible history. The answer type can itself be a function of a
later choice. Existence here places no computability requirement on a decoder. -/

namespace APulso
open Toromi Toromi.SuccessorProcedure

variable {H R Y : Type*}

/-- Exact answers must agree on each fiber of the record. An arbitrary
default on impossible records accounts for the nonempty answer type. -/
theorem decoder_iff [Nonempty Y] (record : H → R) (answer : H → Y) :
    (∃ decode : R → Y, ∀ i, decode (record i) = answer i) ↔
      Function.FactorsThrough answer record := by
  rw [Function.factorsThrough_iff]
  exact ⟨fun ⟨d,h⟩ => ⟨d, funext fun i => (h i).symm⟩,
    fun ⟨d,h⟩ => ⟨d, fun i => (congrFun h i).symm⟩⟩

namespace History
variable {a b : H → State} (w : ∀ i, History (a i) (b i))

/-- Prediction. The record can answer every late choice of a continuation
exactly when it distinguishes different terminal fields or spent actions. -/
theorem predict_iff (record : H → R) :
    (∃ decode : R → List Instruction → Option ℝ, ∀ i, decode (record i) = (w i).future) ↔
      ∀ i j, record i = record j → b i = b j ∧ (w i).action = (w j).action := by
  rw [decoder_iff record (fun i => (w i).future)]
  exact ⟨fun h i j e => ((w i).future_eq_iff (w j)).mp (h e),
    fun h i j e => ((w i).future_eq_iff (w j)).mpr (h i j e)⟩

/-- Retrospection. Even given every future reply, an earlier fact can be
recovered exactly only if it is constant at fixed terminal field and action.
Conversely this condition suffices. -/
theorem recover_iff [Nonempty Y] (answer : H → Y) :
    (∃ decode : (List Instruction → Option ℝ) → Y, ∀ i, decode (w i).future = answer i) ↔
      ∀ i j, b i = b j → (w i).action = (w j).action → answer i = answer j := by
  rw [decoder_iff (fun i => (w i).future) answer]
  constructor
  · intro h i j e ha
    exact h (((w i).future_eq_iff (w j)).mpr ⟨e, ha⟩)
  · intro h i j e
    obtain ⟨hb,ha⟩ := ((w i).future_eq_iff (w j)).mp e
    exact h i j hb ha

end History

/-- The sender sees the case before it is erased. After the handoff the
receiver may use the public record and exactly `b` extra bits. If `Y` is
a function type this single message must work for all late queries. -/
def WithBits (record : H → R) (answer : H → Y) (b : ℕ) : Prop :=
  ∃ (send : H → Fin b → Bool) (read : R → (Fin b → Bool) → Y),
    ∀ i, read (record i) (send i) = answer i

/-- On a family indexed by n independent choices the full cost of the
choices survives whenever the record is constant and answers separate. -/
theorem withBits_iff {n b : ℕ} {record : (Fin n → Bool) → R} {answer : (Fin n → Bool) → Y}
    (same : ∀ i j, record i = record j) (separate : Function.Injective answer) :
    WithBits record answer b ↔ n ≤ b := by
  constructor
  · rintro ⟨send, read, ok⟩
    have inj : Function.Injective send := by
      intro i j h
      apply separate
      rw [← ok i, ← ok j, h, same i j]
    have h := Fintype.card_le_of_injective send inj
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.pow_le_pow_iff_right (by decide : 1 < 2)] using h
  · intro le
    refine ⟨fun i k => if h : k.val < n then i ⟨k.val,h⟩ else false,
      fun _ msg => answer (fun k => msg (Fin.castLE le k)), ?_⟩
    intro i
    apply congrArg answer
    funext k
    simp

/-- For a public menu of k yes/no questions it suffices that every answer
pattern occurs within a single public record. -/
theorem menu_bits_iff {k b : ℕ} {record : H → R} {answer : H → Fin k → Bool}
    (same : ∀ i j, record i = record j) (onto : Function.Surjective answer) :
    WithBits record answer b ↔ k ≤ b := by
  choose lift ok using onto
  constructor
  · rintro ⟨send, read, correct⟩
    have sub : WithBits (record ∘ lift) id b :=
      ⟨send ∘ lift, read, fun i => (correct (lift i)).trans (ok i)⟩
    exact (withBits_iff (fun i j => same (lift i) (lift j)) Function.injective_id).mp sub
  · intro le
    obtain ⟨send, read, correct⟩ := (withBits_iff
      (record := record ∘ lift) (fun i j => same (lift i) (lift j)) Function.injective_id).mpr le
    refine ⟨send ∘ answer, read, fun i => ?_⟩
    rw [same i (lift (answer i))]
    exact correct (answer i)

end APulso
