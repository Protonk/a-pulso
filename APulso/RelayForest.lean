import APulso.RelayChoice
import APulso.RelayMenu

/-! Assemble disjoint histories at one date. Keep the possibly infinite
forbidden set in the split relation and all newly used names in a finite
list. The forest itself refers only to the original split relation. -/

namespace APulso.RelayForest
open Finset RelayChoice

variable {Node Key : Type*} [DecidableEq Key]

/-- Forbid the same external list at every split, including both
endpoints of each relay. -/
def avoiding (key : Node → Key) (split : Node → Node → Node → Prop)
    (F : Set Key) (x p q : Node) : Prop :=
  split x p q ∧ key p ∉ F ∧ key q ∉ F

/-- Every history has its full number of distinct input names, and the
remaining histories avoid its entire record. -/
inductive Histories (key : Node → Key) (split : Node → Node → Node → Prop) (d : ℕ) :
    List Node → Finset Key → Prop where
  | nil : Histories key split d [] ∅
  | cons {x xs i S T} (first : History key split d x i S) (full : S.card = 2 * i)
      (rest : Histories key split d xs T) (fresh : Disjoint S T) :
      Histories key split d (x :: xs) (S ∪ T)

/-- The starting rows may include current inputs as well as roots.
None of the starting names occurs as an input in any earlier history. -/
structure Forest (key : Node → Key) (split : Node → Node → Node → Prop) (d : ℕ) where
  starts : List Node
  inputs : Finset Key
  different : (starts.map key).Nodup
  unused : Disjoint (starts.map key).toFinset inputs
  histories : Histories key split d starts inputs

variable {key : Node → Key} {split : Node → Node → Node → Prop}
  {marked : ℕ → ℕ → Node → Prop} {w : Key → ℝ} {A K : ℝ}
  {F : Set Key} {d N : ℕ}

def Forest.names (h : Forest key split d) : Finset Key :=
  (h.starts.map key).toFinset ∪ h.inputs

/-- Reusing a forest with a different external set costs at most the
external allowance plus the reserve. This also covers any partial list. -/
theorem combined_bound (nn : ∀ a, 0 ≤ w a)
    (valid : ∀ S : Finset Key, ↑S ⊆ F → ∑ a ∈ S, w a ≤ A)
    (L : Finset Key) (cost : (∑ a ∈ L, w a) ≤ K) :
    ∀ S : Finset Key, ↑S ⊆ F ∪ (L : Set Key) → ∑ a ∈ S, w a ≤ A + K := by
  intro S sub
  have rest : ↑(S \ L) ⊆ F := by
    intro a ha
    obtain ⟨hs, hl⟩ := mem_sdiff.mp ha
    exact (sub hs).resolve_right hl
  have cover : S ⊆ (S \ L) ∪ L := by
    intro a ha
    by_cases hl : a ∈ L
    · exact mem_union_right _ hl
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hl⟩)
  refine (sum_le_sum_of_subset_of_nonneg cover (fun a _ _ => nn a)).trans ?_
  rw [sum_union (disjoint_left.mpr fun a ha => (mem_sdiff.mp ha).2)]
  exact add_le_add (valid _ rest) cost

private theorem nonneg (d : ℕ) : 0 ≤ budget d :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

private theorem forget {x : Node} {i : ℕ} {S : Finset Key}
    (h : History key (avoiding key split F) d x i S) :
    History key split d x i S ∧ Disjoint F (S : Set Key) := by
  induction h with
  | stop => exact ⟨.stop _, by simp⟩
  | relay step side _ ih =>
    refine ⟨.relay step.1 side ih.1, ?_⟩
    simp only [coe_insert, Set.disjoint_insert_right]
    exact ⟨step.2.1, step.2.2, ih.2⟩
  | both step _ _ left right =>
    refine ⟨.both step.1 left.1 right.1, ?_⟩
    simp only [coe_insert, coe_union, Set.disjoint_insert_right, Set.disjoint_union_right]
    exact ⟨step.2.1, step.2.2, left.2, right.2⟩

/-- Reserve one history budget per starting row. The finite list L
includes all starting names and may include other restrictions. -/
theorem histories (choose : Choice key (avoiding key split F) marked w K)
    (empty : ∀ d x, ¬marked (d+1) 0 x)
    (xs : List Node) (roots : ∀ x ∈ xs, ∃ n, marked d n x)
    (L : Finset Key) (room : (∑ a ∈ L, w a) + xs.length * budget d ≤ K) :
    ∃ S : Finset Key, Histories key split d xs S ∧ Disjoint F (S : Set Key) ∧
      Disjoint L S ∧ (∑ a ∈ S, w a) ≤ xs.length * budget d := by
  induction xs generalizing L with
  | nil => exact ⟨∅, .nil, by simp⟩
  | cons x xs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at room ⊢
    obtain ⟨n, hn⟩ := roots x List.mem_cons_self
    have left := mul_nonneg (Nat.cast_nonneg (α := ℝ) xs.length) (nonneg d)
    obtain ⟨i,S,h,ls,full,cost⟩ := distinct choose empty d n x hn L
      (by linarith only [room, left])
    change (∑ a ∈ S, w a) ≤ budget d at cost
    obtain ⟨first,fs⟩ := forget h
    obtain ⟨T,rest,ft,lt,ct⟩ := ih (fun y hy => roots y (List.mem_cons_of_mem _ hy))
      (L ∪ S) (by rw [sum_union ls]; linarith only [room, cost])
    obtain ⟨lt, st⟩ := disjoint_union_left.mp lt
    refine ⟨_, .cons first full rest st, ?_, disjoint_union_right.mpr ⟨ls,lt⟩, ?_⟩
    · rw [coe_union]
      exact Set.disjoint_union_right.mpr ⟨fs,ft⟩
    · rw [sum_union st, add_comm (_ * budget d)]
      exact add_le_add cost ct

/-- With names of cost at most one, allow 1 + b_d for each start. -/
def reserve (N d : ℕ) : ℝ := N * (1 + budget d)

/-- Build one forest for a given forbidden set. No finiteness of F is
required. All starting names are reserved before the first split. -/
theorem build (choose : Choice key (avoiding key split F) marked w (reserve N d))
    (empty : ∀ d x, ¬marked (d+1) 0 x)
    (xs : List Node) (size : xs.length ≤ N) (diff : (xs.map key).Nodup)
    (roots : ∀ x ∈ xs, ∃ n, marked d n x)
    (small : ∀ x ∈ xs, w (key x) ≤ 1)
    (free : Disjoint F ((xs.map key).toFinset : Set Key)) :
    ∃ h : Forest key split d, h.starts = xs ∧ Disjoint F (h.names : Set Key) ∧
      (∑ a ∈ h.names, w a) ≤ reserve N d := by
  have paid : (∑ a ∈ (xs.map key).toFinset, w a) ≤ (xs.length : ℝ) := by
    calc
      _ ≤ ∑ _a ∈ (xs.map key).toFinset, (1 : ℝ) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
        exact small x hx
      _ = _ := by simp [List.toFinset_card_of_nodup diff]
  have room : (∑ a ∈ (xs.map key).toFinset, w a) + xs.length * budget d ≤ reserve N d := by
    have bound := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size : (xs.length : ℝ) ≤ N)
      (add_nonneg zero_le_one (nonneg d))
    unfold reserve
    linarith only [bound, paid]
  obtain ⟨S,h,fs,ls,cs⟩ := histories choose empty xs roots _ room
  refine ⟨⟨xs,S,diff,ls,h⟩, rfl, ?_, ?_⟩
  · rw [Forest.names, coe_union]
    exact Set.disjoint_union_right.mpr ⟨free,fs⟩
  · change (∑ a ∈ (xs.map key).toFinset ∪ S, w a) ≤ _
    rw [sum_union ls]
    exact (add_le_add le_rfl cs).trans room

/-- The predicate ready can require N roots, or triples consisting
of a root and its two current inputs with the corresponding larger
reserve. Every finite partial sum tests the external budget A. -/
theorem finite_family (w : Key → ℝ) (A : ℝ) (d N : ℕ) (ready : List Node → Prop)
    (empty : ∀ d x, ¬marked (d+1) 0 x)
    (start : ∀ F : Set Key, (∀ S : Finset Key, ↑S ⊆ F → ∑ a ∈ S, w a ≤ A) →
      ∃ xs : List Node, ready xs ∧ xs.length ≤ N ∧ (xs.map key).Nodup ∧
        (∀ x ∈ xs, ∃ n, marked d n x) ∧ (∀ x ∈ xs, w (key x) ≤ 1) ∧
        Disjoint F ((xs.map key).toFinset : Set Key))
    (choose : ∀ F : Set Key, (∀ S : Finset Key, ↑S ⊆ F → ∑ a ∈ S, w a ≤ A) →
      Choice key (avoiding key split F) marked w (reserve N d)) :
    ∃ menu : Finset (Forest key split d),
      (∀ h ∈ menu, ready h.starts ∧ h.starts.length ≤ N ∧
        (∀ x ∈ h.starts, ∃ n, marked d n x) ∧ (∀ x ∈ h.starts, w (key x) ≤ 1) ∧
        (∑ a ∈ h.names, w a) ≤ reserve N d) ∧
      ∀ F : Set Key, (∀ S : Finset Key, ↑S ⊆ F → ∑ a ∈ S, w a ≤ A) →
        ∃ h ∈ menu, Disjoint F (h.names : Set Key) := by
  let success : Set (Forest key split d) :=
    {h | ready h.starts ∧ h.starts.length ≤ N ∧ (∀ x ∈ h.starts, ∃ n, marked d n x) ∧
      (∀ x ∈ h.starts, w (key x) ≤ 1) ∧ (∑ a ∈ h.names, w a) ≤ reserve N d}
  suffices cover : ∀ F : Set Key, (∀ S : Finset Key, ↑S ⊆ F → ∑ a ∈ S, w a ≤ A) →
      ∃ h ∈ success, Disjoint F (h.names : Set Key) by
    obtain ⟨menu, ok, works⟩ := RelayMenu.budget w A Forest.names success cover
    exact ⟨menu, fun _ h => ok h, works⟩
  intro F valid
  obtain ⟨xs,ok,size,diff,roots,small,free⟩ := start F valid
  obtain ⟨h,eq,away,cost⟩ := build (choose F valid) empty xs size diff roots small free
  exact ⟨h, ⟨eq.symm ▸ ok, eq.symm ▸ size, eq.symm ▸ roots, eq.symm ▸ small, cost⟩, away⟩

end APulso.RelayForest
