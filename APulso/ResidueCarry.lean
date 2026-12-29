import APulso.ResidueDigits

/-! A signed split has an ordinary carry in each coordinate. In binary
five occupied children exhibit both parities of each nonempty sum of
next digits. -/

namespace APulso.ResidueCarry
open Toromi.Sobolev ResidueTree Finset

/-- Move one place in a signed coordinate, using Euclidean remainders. -/
theorem carry {b p q k : ℤ} (hb : 2 ≤ b) (h : p + q = k) :
    p / b + q / b = k / b - (p % b + q % b - k % b) / b := by
  have diff : p % b + q % b - k % b = b * (k / b - (p / b + q / b)) := by
    simp only [Int.emod_def]
    linarith
  rw [diff, Int.mul_ediv_cancel_left _ (by omega), sub_sub_cancel]

theorem carry_value {b p q k : ℤ} (hb : 2 ≤ b) (h : p + q = k) :
    (p % b + q % b - k % b) / b = if b ≤ p % b + q % b then 1 else 0 := by
  have pay := carry hb h
  subst k
  rw [Int.add_ediv_of_pos (by omega)] at pay
  linarith only [pay]

abbrev Bits := Fin 2 × Fin 2 × Fin 2

/-- The quotient can be negative. Its remainder is a bit. -/
def bit (m : ℕ) (z : ℤ) : Fin 2 :=
  ⟨(z / 2^m % 2).toNat, by omega⟩

def digits (m : ℕ) (p : Lattice) : Bits :=
  (bit m p.1, bit m p.2.1, bit m p.2.2)

/-- A one in the coefficient triple selects that coordinate. -/
def parity (c x : Bits) : Fin 2 :=
  c.1*x.1 + c.2.1*x.2.1 + c.2.2*x.2.2

theorem four : ∀ c : Bits, c ≠ 0 → ∀ a : Fin 2,
    (univ.filter (fun x => parity c x = a)).card = 4 := by decide

private theorem place (m : ℕ) (z : ℤ) :
    z % 2^m + 2^m * ((bit m z).val : ℤ) = z % 2^(m+1) := by
  unfold bit
  dsimp only
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (2:ℤ) ≠ 0)),
    Int.emod_def, Int.emod_def, Int.emod_def, Int.ediv_ediv_of_nonneg (by positivity), pow_succ]
  ring

/-- The finer residue and the original signed key have the same next digits. -/
theorem digits_residue (m : ℕ) (p : Lattice) :
    digits m (residue 2 (m+1) p) = digits m p := by
  have same (z : ℤ) : bit m (z % 2^(m+1)) = bit m z := by
    have h := place m (z % 2^(m+1))
    rw [Int.emod_emod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ m)), Int.emod_emod] at h
    have e := mul_left_cancel₀ (by positivity : (2 : ℤ)^m ≠ 0)
      (add_left_cancel (h.trans (place m z).symm))
    exact Fin.ext (by exact_mod_cast e)
  simp only [digits, residue, Nat.cast_ofNat, same]

private theorem recover (m : ℕ) {p q : Lattice} (same : residue 2 m p = residue 2 m q)
    (next : digits m p = digits m q) : residue 2 (m+1) p = residue 2 (m+1) q := by
  simp only [residue, Nat.cast_ofNat, digits, Prod.mk.injEq] at same next ⊢
  simp only [← place, same.1, same.2.1, same.2.2, next.1, next.2.1, next.2.2, and_self]

private theorem distinct (m : ℕ) (S : Set Lattice) (p : Lattice) :
    Set.InjOn (digits m) (children 2 m S p) := by
  rintro _ ⟨q,⟨_,hq⟩,rfl⟩ _ ⟨r,⟨_,hr⟩,rfl⟩ eq
  rw [digits_residue, digits_residue] at eq
  exact recover m (hq.trans hr.symm) eq

/-- Every requested parity occurs for each nonzero coefficient triple. -/
theorem five {m : ℕ} {S : Set Lattice} {p : Lattice}
    (many : 5 ≤ (children 2 m S p).ncard) (c : Bits) (hc : c ≠ 0) (a : Fin 2) :
    ∃ q ∈ children 2 m S p, parity c (digits m q) = a := by
  by_contra! bad
  let F := univ.filter (fun x => parity c x = Fin.rev a)
  have only : ∀ q ∈ children 2 m S p, digits m q ∈ (F : Set Bits) := by
    intro q hq
    have flip : ∀ i j : Fin 2, i ≠ j → i = Fin.rev j := by decide
    exact mem_filter.mpr ⟨mem_univ _, flip _ _ (bad q hq)⟩
  have bound := Set.ncard_le_ncard_of_injOn (digits m) only (distinct m S p)
  rw [Set.ncard_coe_finset, show F.card = 4 from four c hc _] at bound
  omega

end APulso.ResidueCarry
