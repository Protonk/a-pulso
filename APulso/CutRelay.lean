import APulso.CutTransfer
import APulso.ShearRelay

/-! The helper in §1.16.1 can relay an entire transfer with zero net
work. Resolving a cut by destination distinguishes the two transfers.
Even these resolved data can lose the next transfer on enlarging a cut. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open APulso.Interference Finset
noncomputable section

/-- The summand in `cross`, with its destination retained. -/
def landing (v : State) (F : Finset Lattice) (q : Lattice) :=
  if q ∈ F then (0:ℝ) else ∑ p ∈ F, edge v p q

/-- Adding a row changes the scalar by exactly its net loss. -/
theorem out_insert (v : State) {p : Lattice} {F : Finset Lattice} (hp : p ∉ F) :
    out v (insert p F) = out v F - LineWork.work v p := by
  rw [out, out, sum_insert hp]
  ring

/-- At every remaining destination, the update instead uses a single edge. -/
theorem landing_insert (v : State) {p : Lattice} {F : Finset Lattice} (hp : p ∉ F)
    {q : Lattice} (hq : q ∉ insert p F) :
    landing v (insert p F) q = edge v p q + landing v F q := by
  have off : q ∉ F := fun h => hq (mem_insert_of_mem h)
  rw [landing, if_neg hq, sum_insert hp, landing, if_neg off]

private theorem vertical (b : Launch) (i j : ℤ) :
    edge b.state (V i) (V j) = 2 * (star (b.c j) * b.term j i).re := by
  rw [edge_eq, Brocot.orderedWork, b.term_at, b.row, Z_inner]

private theorem away (b : Launch) {q : Lattice} (hq : q ∉ b.C.image V) (i : ℤ) :
    edge b.state (V i) q = 0 := by
  rw [reverse, edge_eq, Brocot.orderedWork, b.incoming_outside i q hq]
  simp

private theorem edges (full : Bool) (q : Lattice) :
    edge (Relay.u full) (V 0) q =
      (if q = V 1 then (if full then 256 else 128) else 0) ∧
    edge (Relay.u full) (V 1) q =
      (if q = V 0 then (if full then -256 else -128) else if q = V 2 then 256 else 0) ∧
    edge (Relay.u full) (V 2) q = (if q = V 1 then -256 else 0) := by
  by_cases hq : q ∈ (Relay.launch full).C.image V
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    simp only [Relay.launch, mem_insert, mem_singleton] at hi
    simp only [Relay.u, vertical]
    rcases hi with rfl | rfl | rfl <;> cases full <;>
      norm_num [Launch.term, Relay.launch, Relay.cargo, Relay.wind, V]
  have off := away (Relay.launch full) hq
  simp only [Relay.launch, image_insert, image_singleton, mem_insert, mem_singleton, not_or] at hq
  simp only [Relay.u, off, if_neg hq.1, if_neg hq.2.1, if_neg hq.2.2, and_self]

/-- In the full relay both cuts have the same scalar, yet the entire
transfer lands first at row 1 or at row 2 according to the cut. The
other launch changes only the first of these amounts. -/
theorem relay (full : Bool) :
    out (Relay.u full) {V 0} = (if full then 256 else 128) ∧
    out (Relay.u full) {V 0,V 1} = 256 ∧
    landing (Relay.u full) {V 0} =
      (fun q => if q = V 1 then (if full then 256 else 128) else 0) ∧
    landing (Relay.u full) {V 0,V 1} = (fun q => if q = V 2 then 256 else 0) := by
  obtain ⟨a,b,_⟩ := Relay.work full
  have diff : V 0 ≠ V 1 := by decide
  refine ⟨?_,?_,?_,?_⟩
  · rw [out,sum_singleton,work_eq,a]
    cases full <;> norm_num
  · rw [out,sum_pair diff,work_eq,work_eq,a,b]
    cases full <;> norm_num
  · funext q
    rw [landing, sum_singleton, (edges full q).1]
    by_cases h : q = V 0 <;> simp [h,diff]
  funext q
  obtain ⟨left,right,_⟩ := edges full q
  rw [landing,sum_pair diff,left,right]
  by_cases h : q = V 0
  · simp [h, V]
  by_cases j : q = V 1
  · simp [j, V]
  simp [h,j]

/-- The two starts agree on the scalar and on every landing for the
same cut. Insert the same helper. Its different upstream input now
distinguishes their new scalar readings. -/
theorem insert_helper (full : Bool) :
    out (Relay.u full) {V 2} = -256 ∧
    landing (Relay.u full) {V 2} = (fun q => if q = V 1 then -256 else 0) ∧
    out (Relay.u full) {V 1,V 2} = (if full then -256 else -128) := by
  obtain ⟨_,b,c⟩ := Relay.work full
  refine ⟨?_,?_,?_⟩
  · rw [out,sum_singleton,work_eq,c]
    norm_num
  · funext q
    rw [landing,sum_singleton,(edges full q).2.2]
    by_cases h : q = V 2 <;> simp [h,show V 2 ≠ V 1 by decide]
  rw [out,sum_pair (by decide : V 1 ≠ V 2),work_eq,work_eq,b,c]
  cases full <;> norm_num

/-- Even with both cuts fixed, the old scalar and the full map of
landings do not determine the new scalar on these two launches. -/
theorem no_restart :
    ¬ ∃ step : ℝ → (Lattice → ℝ) → ℝ, ∀ full : Bool,
      step (out (Relay.u full) {V 2}) (landing (Relay.u full) {V 2}) =
        out (Relay.u full) {V 1,V 2} := by
  rintro ⟨step,h⟩
  have test (b : Bool) := h b
  simp_rw [(insert_helper _).1, (insert_helper _).2.1, (insert_helper _).2.2] at test
  exact (by norm_num : (-128:ℝ) ≠ -256) ((test false).symm.trans (test true))

end
end APulso.CutFlow
