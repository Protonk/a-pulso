import APulso.TallyFinal

/-! Repeat the observation through a sequence of prescribed cutoffs.
The size requested at a step may depend on the entire retired list. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows TerminalJoin Set
noncomputable section

/-- One common split and list. -/
structure ReadingBlock where
  a : ℝ
  t : ℝ
  b : ℝ
  rows : Finset Lattice

/-- Choose the positive amounts once. At each step go past the previous
block and the prescribed cutoff, and exclude every retired row and its
reflection. For instance, ask for more classes than all prior names. -/
theorem missed_sequence {u g : ℝ → State} {s r T : ℝ}
    (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ η μ : ℝ, 0 < η ∧ 0 < μ ∧ ∀ H : Finset Lattice,
      ∀ c : ℕ → ℝ, (∀ n, c n < T) → ∀ ask : ℕ → Finset Lattice → ℕ,
      ∃ f : ℕ → ReadingBlock, ∃ retired : ℕ → Finset Lattice,
        retired 0 = H ∧ ∀ n,
          retired (n+1) = retired n ∪ (f n).rows ∧
          (f n).b < (f (n+1)).a ∧
          r < (f n).a ∧ c n < (f n).a ∧ (f n).a < (f n).t ∧ (f n).t < (f n).b ∧ (f n).b < T ∧
          Disjoint (f n).rows (retired n ∪ (retired n).image (fun p => -p)) ∧
          DoubleReading u g r T (f n).a (f n).t (f n).b η μ (f n).rows (ask n (retired n)) := by
  obtain ⟨η,μ,ep,mp,more⟩ := missed_two_tallies run hr miss
  refine ⟨η,μ,ep,mp,fun H c hc ask => ?_⟩
  let Stage := Ico r T × Finset Lattice
  have step (n : ℕ) (x : Stage) :
      ∃ z : ReadingBlock, (x.1 : ℝ) < z.a ∧ c n < z.a ∧ z.a < z.t ∧ z.t < z.b ∧ z.b < T ∧
        Disjoint z.rows (x.2 ∪ x.2.image (fun p => -p)) ∧
        DoubleReading u g r T z.a z.t z.b η μ z.rows (ask n x.2) := by
    obtain ⟨d,lo,dt⟩ := exists_between (max_lt x.1.property.2 (hc n))
    obtain ⟨xd,cd⟩ := max_lt_iff.mp lo
    obtain ⟨a,t,b,da,at',tb,bt,F,fresh,read⟩ :=
      more d ⟨x.1.property.1.trans xd.le,dt⟩ x.2 (ask n x.2)
    exact ⟨⟨a,t,b,F⟩,xd.trans_le da,cd.trans_le da,at',tb,bt,fresh,read⟩
  choose pick hp using step
  have inside (n : ℕ) (x : Stage) : (pick n x).b ∈ Ico r T := by
    obtain ⟨xa,_,at',tb,bt,_⟩ := hp n x
    exact ⟨x.1.property.1.trans (xa.trans (at'.trans tb)).le,bt⟩
  let stage : ℕ → Stage := Nat.rec (motive := fun _ => Stage) (⟨r,le_rfl,hr.2⟩,H)
    (fun n x => (⟨(pick n x).b,inside n x⟩,x.2 ∪ (pick n x).rows))
  refine ⟨fun n => pick n (stage n),fun n => (stage n).2,rfl,fun n => ?_⟩
  obtain ⟨xa,rest⟩ := hp n (stage n)
  exact ⟨rfl,(hp (n+1) (stage (n+1))).1,(stage n).1.property.1.trans_lt xa,rest⟩

end
end APulso.CutFlow
