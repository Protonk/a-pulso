import APulso.RelayApplication
import APulso.RelayForest
import APulso.RelayLoss

/-! Current starts move with the receiving date. Earlier choices
carry fixed dates. The key of a node ignores its date and sign. -/

namespace APulso.RelayNames
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

open RelayMarks RelayOrders RelayLoss SupplyBound
open FourierProducts (combined)

abbrev Node := Option ℝ × Lattice

def date (t : ℝ) (x : Node) := x.1.getD t

def name (k : Lattice) : Lattice := Classical.choose
  (show ∃ p, p ∈ ({k,-k} : Set Lattice) from ⟨k,by simp⟩)

def key (x : Node) := name x.2

def Mark (u : ℝ → State) (s b θ η M t : ℝ) (d j : ℕ) (x : Node) : Prop :=
  date t x ∈ Ioo s b ∧ match d with
  | 0 => 0 < ‖(u (date t x)).val x.2‖
  | n+1 => j ≤ RelayRank.cap (length x.2) ∧
      x.2 ∈ stage u s θ η M (marked u s θ η M n) j (date t x)

def AtRank (u : ℝ → State) (s b θ η M t : ℝ) (x p q : Node)
    (v : ℝ) (d n : ℕ) : Prop :=
  p.1 = some v ∧ q.1 = some v ∧ p.2 = x.2 - q.2 ∧
    v ∈ Ioo s (date t x) ∧ Mark u s b θ η M t (d+1) (n+1) x ∧
    Passing u η M (marked u s θ η M d)
      (stage u s θ η M (marked u s θ η M d) n) x.2 (date t x) v ∧
    q.2 ∈ eligible x.2 (marked u s θ η M d v)
      (stage u s θ η M (marked u s θ η M d) n v) ∧
    0 < along (direction (u (date t x)) x.2) (combined (u v) p.2 q.2)

def Split (u : ℝ → State) (s b θ η M t : ℝ) (x p q : Node) : Prop :=
  ∃ v d n, AtRank u s b θ η M t x p q v d n

/-- The earlier signed keys, date and rank are chosen once. -/
def Fixed (u : ℝ → State) (s b θ η M : ℝ) (I : Set ℝ) (x p q : Node) : Prop :=
  ∃ v d n, ∀ t ∈ I, AtRank u s b θ η M t x p q v d n

/-- Each edge contributes its receiving row and both current inputs. -/
def triple (e : Order) : List Node := [(none,e.1), (none,e.2), (none,e.1-e.2)]

def Ready (G : Finset Order) (N : ℕ) (xs : List Node) : Prop :=
  ∃ es : List Order, es.length = N ∧ (∀ e ∈ es, e ∈ G) ∧ xs = es.flatMap triple

theorem name_sign (k : Lattice) : name k = k ∨ name k = -k := by
  have h : name k ∈ ({k,-k} : Set Lattice) :=
    Classical.choose_spec (show ∃ p, p ∈ ({k,-k} : Set Lattice) from ⟨k,by simp⟩)
  simpa using h

theorem name_neg (k : Lattice) : name (-k) = name k := by
  have eq : ({-k,- -k} : Set Lattice) = {k,-k} := by ext; simp [or_comm]
  unfold name
  congr 1

theorem name_iff {k j : Lattice} : name k = name j ↔ k = j ∨ k = -j := by
  constructor
  · intro h
    rcases name_sign k with hk|hk <;> rcases name_sign j with hj|hj <;> rw [hk,hj] at h
    · exact .inl h
    · exact .inr h
    · exact .inr (by rw [← h,neg_neg])
    · exact .inl (neg_injective h)
  rintro (rfl|rfl)
  · rfl
  exact name_neg _

theorem weight_name (k : Lattice) : RelayLoss.weight (name k) = RelayLoss.weight k := by
  rcases name_sign k with h|h
  · rw [h]
  · rw [h, RelayLoss.weight, RelayLoss.weight, MildState.length_neg]

theorem mark_of_mem {u : ℝ → State} {s b θ η M t : ℝ} {d : ℕ} {x : Node}
    (ht : date t x ∈ Ioo s b) (mem : x.2 ∈ marked u s θ η M d (date t x)) :
    ∃ j, Mark u s b θ η M t d j x := by
  cases d with
  | zero => exact ⟨0,ht,mem⟩
  | succ d => exact ⟨RelayRank.cap (length x.2),ht,le_rfl,mem⟩

end
end APulso.RelayNames
