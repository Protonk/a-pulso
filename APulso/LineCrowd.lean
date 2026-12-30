import APulso.LineCover

/-! A finite selection that escapes the quadratic bound must meet
many lines many times in one and the same band. -/

namespace APulso.LineCrowd
open Toromi.Sobolev Finset LineScale LineCover
open scoped Classical
noncomputable section

variable {k : Lattice} {F : Finset Lattice} {L m : ℝ}

def Many (k : Lattice) (L m : ℝ) (F : Finset Lattice) (n : ℕ) : Prop :=
  ∀ Q : Finset Lattice, (Q.card : ℝ) ≤ L * (2:ℝ)^n →
    ∃ p ∈ band F n, (∀ q ∈ Q, ¬Same k p q) ∧
      m < (((band F n).filter fun r => Same k r p).card : ℝ)

private theorem unique_band {p : Lattice} {i j : ℕ}
    (a : p ∈ band F i) (b : p ∈ band F j) : i = j := by
  have le {i j : ℕ} (x : p ∈ band F i) (y : p ∈ band F j) : i ≤ j := by
    by_contra! h
    have e : 2 * (2:ℝ)^j ≤ (2:ℝ)^i := by
      rw [mul_comm, ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) h
    exact (not_lt.mpr (e.trans (mem_filter.mp x).2.1)) (mem_filter.mp y).2.2
  exact le_antisymm (le a b) (le b a)

/-- In each band, try to cover all the lines with more than m
selected keys. What is left then has at most m keys on every line. -/
theorem find (hk : k ≠ 0) (hm : 0 ≤ m) (large : ¬Thin (5*L + cost k m) F) :
    ∃ n, Many k L m F n := by
  let rich (p : Lattice) := ∃ n, p ∈ band F n ∧
    m < (((band F n).filter fun r => Same k r p).card : ℝ)
  by_contra no
  apply large
  have a : Covered k L (F.filter rich) := by
    intro n
    have bad : ¬Many k L m F n := fun h => no ⟨n,h⟩
    unfold Many at bad
    push Not at bad
    obtain ⟨Q,bound,out⟩ := bad
    refine ⟨Q,bound,fun p hp => ?_⟩
    obtain ⟨inF,cut⟩ := mem_filter.mp hp
    obtain ⟨pF,i,pi,more⟩ := mem_filter.mp inF
    have pn : p ∈ band F n := mem_filter.mpr ⟨pF,cut⟩
    obtain rfl := unique_band pi pn
    by_contra! outside
    exact (not_lt.mpr (out p pn outside)) more
  have b : Sparse k m (F.filter fun p => ¬rich p) := by
    intro n q
    let S := (band (F.filter fun p => ¬rich p) n).filter fun r => Same k r q
    by_cases h : S.Nonempty
    · obtain ⟨p,hp⟩ := h
      obtain ⟨pb,i,pi⟩ := mem_filter.mp hp
      obtain ⟨pr,cut⟩ := mem_filter.mp pb
      obtain ⟨pF,poor⟩ := mem_filter.mp pr
      have sub : S ⊆ (band F n).filter fun r => Same k r p := by
        intro r hr
        obtain ⟨rb,j,rj⟩ := mem_filter.mp hr
        obtain ⟨rr,rcut⟩ := mem_filter.mp rb
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp rr).1,rcut⟩,j-i,?_⟩
        rw [pi,rj,sub_smul]
        abel
      exact le_trans (Nat.cast_le.mpr (card_le_card sub))
        (le_of_not_gt fun gt => poor ⟨n,mem_filter.mpr ⟨pF,cut⟩,gt⟩)
    · change (S.card : ℝ) ≤ m
      simpa [not_nonempty_iff_eq_empty.mp h] using hm
  simpa only [filter_union_filter_not_eq] using combined a b hk

end
end APulso.LineCrowd
