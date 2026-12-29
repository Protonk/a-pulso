import APulso.ResiduePoint

/-! At each active rank, every passing date offers a positive split
with many residue choices. Every positive alternative at that same
date admits a continuation, including those that fail a residue test.
Names can recur across the history. -/

namespace APulso.ResidueHistory
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open RelayMarks RelayRank SupplyBound SquarePacking Set
noncomputable section

/-- The receiving row is at depth d+1, rank j+1. The preceding stage
uses rank j, which need not be the last active rank at this output. -/
def Pass (u : ℝ → State) (s θ η M : ℝ) (d j : ℕ) (t : ℝ) (k : Lattice) (v : ℝ) : Prop :=
  let P := marked u s θ η M d
  Passing u η M P (stage u s θ η M P j) k t v

def fiber (u : ℝ → State) (s θ η M : ℝ) (d j : ℕ) (t : ℝ) (k : Lattice) (v : ℝ) :
    Set Lattice :=
  let P := marked u s θ η M d
  ResiduePoint.positive (u v) k (direction (u t) k) (P v) (stage u s θ η M P j v)

/-- One ordered representative works in every prescribed base.
On a tie the other representative can give a different shorter key. -/
def Choice (B : Finset ℕ) (n : ℕ) (k : Lattice) (T : Set Lattice) : Prop :=
  ∃ q ∈ T, k-q ≠ q ∧
    ∀ b ∈ B, ¬ResidueTree.Sparse b 1 n (ResidueMask.shorter T k) (short (k,q))

mutual
  /-- The next passing date can be chosen freely. The alternatives
  quantified here use the original fiber before any residue test. -/
  inductive Trail (B : Finset ℕ) (n : ℕ) (u : ℝ → State) (s θ η M : ℝ) :
      ℕ → ℕ → ℝ → Lattice → Prop where
    | stop {j t k} (occ : 0 < ‖(u t).val k‖) : Trail B n u s θ η M 0 j t k
    | proceed {d j t k} (rank : j+1 ≤ cap (length k))
        (active : k ∈ stage u s θ η M (marked u s θ η M d) (j+1) t)
        (earlier : ∃ v ∈ Ioo s t, Pass u s θ η M d j t k v)
        (choices : ∀ v ∈ Ioo s t, Pass u s θ η M d j t k v →
          Choice B n k (fiber u s θ η M d j t k v))
        (alternatives : ∀ v ∈ Ioo s t, Pass u s θ η M d j t k v →
          ∀ q ∈ fiber u s θ η M d j t k v, Follow B n u s θ η M d j v k q) :
        Trail B n u s θ η M (d+1) (j+1) t k

  /-- A branching lowers depth on both inputs and resets their ranks.
  A relay keeps depth and lowers rank, possibly following the partner
  of the input whose digits were counted. -/
  inductive Follow (B : Finset ℕ) (n : ℕ) (u : ℝ → State) (s θ η M : ℝ) :
      ℕ → ℕ → ℝ → Lattice → Lattice → Prop where
    | both {d j v k q}
        (left : Trail B n u s θ η M d (cap (length (k-q))) v (k-q))
        (right : Trail B n u s θ η M d (cap (length q)) v q) :
        Follow B n u s θ η M d j v k q
    | relay {d j v k q y} (side : y = k-q ∨ y = q)
        (child : Trail B n u s θ η M (d+1) (min j (cap (length y))) v y) :
        Follow B n u s θ η M d j v k q
end

variable {B : Finset ℕ} {n d j : ℕ} {u : ℝ → State} {s t θ η M δ v : ℝ} {k : Lattice}

/-- A passing date offers one simultaneous choice and continuations
for all the other positive orders as well. -/
theorem step (h : Trail B n u s θ η M (d+1) (j+1) t k)
    (hv : v ∈ Ioo s t) (pass : Pass u s θ η M d j t k v) :
    Choice B n k (fiber u s θ η M d j t k v) ∧
      ∀ q ∈ fiber u s θ η M d j t k v, Follow B n u s θ η M d j v k q := by
  cases h with
  | proceed _ _ _ choices alternatives => exact ⟨choices _ hv pass, alternatives _ hv pass⟩

variable (hb : ∀ b ∈ B, 2 ≤ b) (ht : 0 < θ) (hm : 0 ≤ M)
  (budget : 16 * ResidueBases.cost B 1 n ≤ (δ*M)^2) (hd : 0 < δ) (slack : η+δ < 1)

include hb hm budget hd slack in
private theorem choose (occ : 0 < ‖(u t).val k‖) (pass : Pass u s θ η M d j t k v) :
    Choice B n k (fiber u s θ η M d j t k v) := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp [(u t).property.1.1] at occ
  obtain ⟨q, _, eligible, ne, pos, good⟩ := ResiduePoint.pair hb hk (direction_norm _ _ occ).le
    hm budget hd slack pass.1 pass.2
  exact ⟨q, ⟨eligible, pos⟩, ne, good⟩

include hb ht hm budget hd slack

private theorem build (lower : ∀ {v y}, y ∈ marked u s θ η M d v →
    Trail B n u s θ η M d (cap (length y)) v y)
    (rank : j ≤ cap (length k)) (active : k ∈ stage u s θ η M (marked u s θ η M d) j t) :
    Trail B n u s θ η M (d+1) j t k := by
  induction j using Nat.strong_induction_on generalizing t k with
  | h j ih =>
    cases j with
    | zero => exact (Set.notMem_empty _ active).elim
    | succ j =>
      obtain ⟨occ, paid⟩ := (stage_step rank).mp active
      refine .proceed rank active (earlier_of_pos ((mul_pos ht occ).trans paid))
        (fun _ _ pass => choose hb hm budget hd slack occ pass) ?_
      intro v _ _ q hq
      have relay {y : Lattice} (side : y = k-q ∨ y = q)
          (mem : y ∈ stage u s θ η M (marked u s θ η M d) j v) :
          Follow B n u s θ η M d j v k q :=
        .relay side (ih _ (Nat.lt_succ_of_le (min_le_left _ _)) (min_le_right _ _)
          ((stage_min u s θ η M _ j v y).mp mem))
      rcases hq.1 with ⟨qP, pP⟩ | qQ | pQ
      · exact .both (lower pP) (lower qP)
      · exact relay (Or.inr rfl) qQ
      exact relay (Or.inl rfl) pQ

/-- Depth zero records occupancy alone. Every prescribed positive
depth uses the same threshold and list of bases at every split. -/
theorem history (mem : k ∈ marked u s θ η M d t) :
    Trail B n u s θ η M d (cap (length k)) t k := by
  induction d generalizing t k with
  | zero => exact .stop mem
  | succ d ih => exact build hb ht hm budget hd slack ih le_rfl mem

/-- One may also start at any active stage below the cap. -/
theorem atStage (rank : j ≤ cap (length k))
    (active : k ∈ stage u s θ η M (marked u s θ η M d) j t) :
    Trail B n u s θ η M (d+1) j t k :=
  build hb ht hm budget hd slack (fun h => history hb ht hm budget hd slack h) rank active

end
end APulso.ResidueHistory
