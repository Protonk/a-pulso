import Init.Data.Nat.Bitwise.Lemmas

/-! An invariant subset is a union of whole cycles for each
permutation. Intersect the possible sizes by intersecting bit masks.
Equal lengths occupy separate positions in a list. -/

namespace APulso.Incidence

def sumMask : List Nat → Nat
  | [] => 1
  | k :: ks => let m := sumMask ks; m ||| (m <<< k)

theorem sublist_bit {s ks : List Nat} (h : s.Sublist ks) :
    (sumMask ks).testBit s.sum = true := by
  induction h with
  | slnil => rfl
  | cons _ _ ih => simp [sumMask,ih]
  | cons_cons k _ ih => simp [sumMask,Nat.le_add_right,ih]

def commonMask : List (List Nat) → Nat
  | [] => 0
  | [ks] => sumMask ks
  | ks :: js :: rest => sumMask ks &&& commonMask (js :: rest)

def CommonSize (cycles : List (List Nat)) (n : Nat) : Prop :=
  ∀ ks ∈ cycles, ∃ s : List Nat, s.Sublist ks ∧ s.sum = n

theorem CommonSize.bit {cycles : List (List Nat)} {n : Nat}
    (h : CommonSize cycles n) (ne : cycles ≠ []) :
    (commonMask cycles).testBit n = true := by
  induction cycles with
  | nil => exact (ne rfl).elim
  | cons ks rest ih =>
    obtain ⟨s,sub,sum⟩ := h ks (by simp)
    have first : (sumMask ks).testBit n = true := sum ▸ sublist_bit sub
    cases rest with
    | nil => exact first
    | cons js tail =>
      have later := ih (fun ls hl => h ls (List.mem_cons_of_mem _ hl)) (by simp)
      rw [commonMask,Nat.testBit_and,first,later]
      rfl

theorem CommonSize.ends {cycles : List (List Nat)} {n N : Nat}
    (h : CommonSize cycles n) (ne : cycles ≠ [])
    (check : commonMask cycles = 1 ||| (1 <<< N)) : n = 0 ∨ n = N := by
  have b := h.bit ne
  rw [check,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
    Bool.or_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq] at b
  exact b.imp_right Eq.symm

/-- Cycle lengths supplied by the four reductions at 43, 53, 59, 61,
in that order. The arithmetic below takes these lists as its input. -/
def orbitLengths : List (List Nat) := [
  [2,43,51,54,55,297,793,1034,1828,2375,3320,6893],
  [1,11,38,49,482,1252,3152,3598,3728,4434],
  [1,1,5,6,13,98,170,412,1665,3791,10583],
  [1,1,5,7,18,39,154,735,1080,5131,9574]]

theorem orbit_mask : commonMask orbitLengths = 1 ||| (1 <<< 16745) := rfl

theorem orbit_size {n : Nat} (h : CommonSize orbitLengths n) : n = 0 ∨ n = 16745 :=
  h.ends (by decide) orbit_mask

/-- Check both members of each factor pair using its smaller member. -/
theorem divisor_test {n d b : Nat} (P : Nat → Prop) (pos : 0 < n) (cut : n < b*b)
    (check : ∀ i : Fin b, i.val ∣ n → P i.val ∧ P (n/i.val)) (dv : d ∣ n) : P d := by
  by_cases hd : d < b
  · exact (check ⟨d,hd⟩ dv).1
  obtain ⟨q,eq⟩ := dv
  have hq : q < b := by
    apply Nat.lt_of_not_ge
    intro h
    rw [eq] at cut
    exact (Nat.not_le_of_gt cut) (Nat.mul_le_mul (Nat.le_of_not_gt hd) h)
  have qd : q ∣ n := ⟨d,eq.trans (Nat.mul_comm _ _)⟩
  rw [← Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos qd pos) eq]
  exact (check ⟨q,hq⟩ qd).2

def others43 := orbitLengths[0].erase 43

/-- A class that contains the 43-cycle and has size dividing the
total must contain every point. -/
theorem class_size {d : Nat} (dv : d ∣ 16745)
    (allowed : ∃ s : List Nat, s.Sublist others43 ∧ d = 43 + s.sum) : d = 16745 := by
  let P := fun n => (sumMask others43 <<< 43).testBit n = true → n = 16745
  have check : ∀ i : Fin 130, i.val ∣ 16745 → P i.val ∧ P (16745/i.val) := by
    unfold P
    decide
  apply divisor_test P (by decide) (b := 130) (by decide) check dv
  obtain ⟨s,sub,rfl⟩ := allowed
  simp [Nat.le_add_right,sublist_bit sub]

end APulso.Incidence
