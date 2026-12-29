import APulso.ResidueHistory

/-! A binary choice of two different unordered splits can be renewed
at each step through any prescribed finite depth. Both alternatives
use the same earlier date at their node. -/

namespace APulso.ResidueItinerary
open Toromi.Sobolev Toromi.SuccessorProcedure RelayRank Set
open ResidueHistory ResidueTree SquarePacking
open scoped Classical
noncomputable section

variable {b m n : ℕ} {T : Set Lattice} {k q : Lattice}

/-- At the next digit the alternative avoids both representatives
of the original unordered split. -/
def Different (b m : ℕ) (k q a : Lattice) : Prop :=
  residue b m (short (k,a)) = residue b m (short (k,q)) ∧
  residue b (m+1) (short (k,a)) ≠ residue b (m+1) q ∧
  residue b (m+1) (short (k,a)) ≠ residue b (m+1) (k-q)

theorem partner {a : Lattice} (k : Lattice) (h : residue b m a = residue b m q) :
    residue b m (k-a) = residue b m (k-q) := by
  have sub {x y : ℤ} (r : ℤ) (eq : x % (b : ℤ)^m = y % (b : ℤ)^m) :
      (r-x) % (b : ℤ)^m = (r-y) % (b : ℤ)^m := by
    rw [Int.sub_emod, Int.sub_emod r y, eq]
  simp only [residue, Prod.mk.injEq] at h
  exact Prod.ext (sub _ h.1) (Prod.ext (sub _ h.2.1) (sub _ h.2.2))

/-- Either side of one split differs at this resolution from either
side of the other. This still holds when a relay follows the longer key. -/
theorem Different.separated {a x y : Lattice} (h : Different b m k q a)
    (hx : x = a ∨ x = k-a) (hy : y = q ∨ y = k-q) :
    residue b (m+1) x ≠ residue b (m+1) y := by
  have ne (z : Lattice) (hz : z = q ∨ z = k-q) :
      residue b (m+1) (short (k,a)) ≠ residue b (m+1) z := by
    rcases hz with rfl | rfl
    · exact h.2.1
    · exact h.2.2
  have hy' : k-y = q ∨ k-y = k-q := by rcases hy with rfl|rfl <;> simp
  intro eq
  have same : short (k,a) = x ∨ short (k,a) = k-x := by
    rcases hx with hx|hx <;> rcases short_cases (k,a) with l|l <;> simp [hx,l.1]
  rcases same with left|right
  · exact ne y hy (left.symm ▸ eq)
  exact ne (k-y) hy' (right.symm ▸ partner k eq)

theorem Different.unordered {a : Lattice} (h : Different b m k q a) :
    a ≠ q ∧ a ≠ k-q := by
  have other : short (k,a) ≠ q ∧ short (k,a) ≠ k-q :=
    ⟨fun eq => h.2.1 (congrArg _ eq),fun eq => h.2.2 (congrArg _ eq)⟩
  rcases short_cases (k,a) with first|second
  · rw [first.1] at other
    exact other
  rw [second.1] at other
  exact ⟨fun eq => other.2 (congrArg (k-·) eq),
    fun eq => other.1 (by simp [eq])⟩

/-- Even on a tie at most two children arise from one split. -/
theorem alternative (hb : 2 ≤ b)
    (w : wide b 1 (ResidueMask.shorter T k) (short (k,q)) m) :
    ∃ a ∈ T, Different b m k q a := by
  let C := children b m (ResidueMask.shorter T k) (short (k,q))
  let U : Set Lattice := {residue b (m+1) q, residue b (m+1) (k-q)}
  have le : U.ncard ≤ 2 := by
    simpa [U] using Set.ncard_insert_le (residue b (m+1) q) {residue b (m+1) (k-q)}
  have more : 2 < C.ncard := hb.trans_lt (by simpa only [wide,pow_one] using w)
  have fail : ¬ C ⊆ U :=
    fun sub => more.not_ge ((Set.ncard_le_ncard sub (by unfold U; simp)).trans le)
  obtain ⟨i, hi, out⟩ := Set.not_subset.mp fail
  obtain ⟨p,⟨hp,eq⟩,rfl⟩ := hi
  obtain ⟨a, ha, rfl⟩ := hp
  exact ⟨a,ha,eq,fun h => out (Or.inl h),fun h => out (Or.inr h)⟩

theorem exists_level {S : Set Lattice} (h : ¬Sparse b 1 n S q) :
    ∃ m, wide b 1 S q m := by
  by_contra! none
  exact h fun i => by simp [none]

/-- At an actual branch follow both inputs. Along a relay continue on
the eligible side, which may be the partner of the shorter key. -/
def Next (A : ℕ → ℕ → ℝ → Lattice → Prop) (d j : ℕ) (v : ℝ) (k q : Lattice) : Prop :=
  (A d (cap (length (k-q))) v (k-q) ∧ A d (cap (length q)) v q) ∨
  ∃ y, (y = k-q ∨ y = q) ∧ A (d+1) (min j (cap (length y))) v y

/-- For the next r moves both choices must admit the remaining moves.
One may pick any passing date at this node and then any wide level.
Only the two choices at this node are required to use that same date. -/
def Choices (B : Finset ℕ) (b n : ℕ) (u : ℝ → State) (s θ η M : ℝ) :
    ℕ → ℕ → ℕ → ℝ → Lattice → Prop
  | 0 => Trail B n u s θ η M
  | r+1 => fun D J t k =>
    ∃ d j, D = d+1 ∧ J = j+1 ∧ Trail B n u s θ η M D J t k ∧
      ∀ v ∈ Ioo s t, Pass u s θ η M d j t k v →
        let T := fiber u s θ η M d j t k v
        let A := Choices B b n u s θ η M r
        ∃ q ∈ T, ¬Sparse b 1 n (ResidueMask.shorter T k) (short (k,q)) ∧
          Next A d j v k q ∧
          ∀ m, wide b 1 (ResidueMask.shorter T k) (short (k,q)) m →
            ∃ a ∈ T, Different b m k q a ∧ Next A d j v k a

variable {B : Finset ℕ} {u : ℝ → State} {s θ η M t : ℝ} {r d j : ℕ}

/-- A counted level can be used for a genuine choice at each of
the next r steps. No single modulus is assumed across these steps. -/
theorem renew (hb : 2 ≤ b) (mem : b ∈ B) (depth : r ≤ d)
    (trail : Trail B n u s θ η M d j t k) :
    Choices B b n u s θ η M r d j t k := by
  induction r generalizing d j t k with
  | zero => exact trail
  | succ r ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases j with
      | zero => cases trail
      | succ j =>
        refine ⟨d, j, rfl, rfl, trail, ?_⟩
        intro v hv pass
        obtain ⟨⟨q,hq,_,many⟩,all⟩ := step trail hv pass
        have again (a : Lattice) (ha : a ∈ fiber u s θ η M d j t k v) :
            Next (Choices B b n u s θ η M r) d j v k a := by
          cases all a ha with
          | both l h => exact Or.inl ⟨ih (by omega) l, ih (by omega) h⟩
          | relay side child => exact Or.inr ⟨_, side, ih (by omega) child⟩
        refine ⟨q,hq,many b mem,again q hq,?_⟩
        intro m wide
        obtain ⟨a,ha,diff⟩ := alternative hb wide
        exact ⟨a,ha,diff,again a ha⟩

end
end APulso.ResidueItinerary
