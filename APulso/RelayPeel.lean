import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Prune a finite set of splits using the current contribution at each
incident vertex. Every discarded split is charged once, even if removals
at other vertices make further splits eligible for removal. -/

namespace APulso.RelayPeel
open Finset
open scoped Classical
noncomputable section

variable {Edge Vertex : Type*}

/-- The total contribution on one vertex from the current set of edges. -/
def total (inc : Edge → Vertex → Prop) (c : Edge → ℝ) (S : Finset Edge) (v : Vertex) : ℝ :=
  ∑ e ∈ S.filter (fun e => inc e v), c e

/-- The charges partition the complement of the surviving set. Their
square bound applies to the full collection of charges at each vertex. -/
structure Result (inc : Edge → Vertex → Prop) (H c : Edge → ℝ) (T : ℝ) (S : Finset Edge) where
  good : Finset Edge
  charge : Vertex → Finset Edge
  subset : good ⊆ S
  cover : ∀ e, (∃ v, e ∈ charge v) ↔ e ∈ S ∧ e ∉ good
  separate : Pairwise fun v u => Disjoint (charge v) (charge u)
  incident : ∀ v, ∀ e ∈ charge v, inc e v
  survives : ∀ e ∈ good, ∀ v, inc e v → T * H e * c e < total inc c good v
  bound : ∀ v, (∑ e ∈ charge v, c e) ^ 2 ≤ 2 * T * ∑ e ∈ charge v, H e * c e ^ 2

/-- Erase an edge at a failing vertex, prune the smaller set, and
charge the erased edge to that vertex. The increase in the square of
its charged contribution is at most twice the pre-removal total times
the contribution of the erased edge. No degree assumption is needed. -/
theorem peel (inc : Edge → Vertex → Prop) (H c : Edge → ℝ) (T : ℝ)
    (S : Finset Edge) (hc : ∀ e ∈ S, 0 ≤ c e) : Nonempty (Result inc H c T S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ok : ∀ e ∈ S, ∀ v, inc e v → T * H e * c e < total inc c S v
    · exact ⟨⟨S, fun _ => ∅, Subset.rfl, by simp, fun _ _ _ => by simp, by simp, ok, by simp⟩⟩
    push Not at ok
    obtain ⟨e, he, v, ev, small⟩ := ok
    obtain ⟨r⟩ := ih (S.erase e) (erase_ssubset he) (fun f hf => hc f (mem_erase.mp hf).2)
    have fresh (u : Vertex) : e ∉ r.charge u :=
      fun h => notMem_erase _ _ ((r.cover e).mp ⟨u,h⟩).1
    let L (u : Vertex) := if u = v then insert e (r.charge u) else r.charge u
    have mem (u : Vertex) (f : Edge) : f ∈ L u ↔ (u = v ∧ f = e) ∨ f ∈ r.charge u := by
      by_cases h : u = v <;> simp [L, h]
    refine ⟨⟨r.good, L, r.subset.trans (erase_subset _ _), ?_, ?_, ?_, r.survives, ?_⟩⟩
    · intro f
      constructor
      · rintro ⟨u, h⟩
        rcases (mem u f).mp h with ⟨_,rfl⟩ | old
        · exact ⟨he, fun hg => notMem_erase _ _ (r.subset hg)⟩
        · obtain ⟨hs, ng⟩ := (r.cover f).mp ⟨u, old⟩
          exact ⟨(mem_erase.mp hs).2, ng⟩
      · rintro ⟨hs,ng⟩
        by_cases eq : f = e
        · exact ⟨v, (mem v f).mpr (.inl ⟨rfl,eq⟩)⟩
        obtain ⟨u, old⟩ := (r.cover f).mpr ⟨mem_erase.mpr ⟨eq,hs⟩,ng⟩
        exact ⟨u,(mem u f).mpr (.inr old)⟩
    · intro a b ne
      apply disjoint_left.mpr
      intro f ha hb
      rcases (mem a f).mp ha with ⟨av,rfl⟩ | old
      · rcases (mem b f).mp hb with ⟨bv,_⟩ | prev
        · exact ne (av.trans bv.symm)
        · exact fresh b prev
      rcases (mem b f).mp hb with ⟨_,rfl⟩ | prev
      · exact fresh a old
      · exact disjoint_left.mp (r.separate ne) old prev
    · intro u f h
      rcases (mem u f).mp h with ⟨rfl,rfl⟩ | old
      · exact ev
      · exact r.incident _ _ old
    · intro u
      by_cases eq : u = v
      · subst u
        have sub : insert e (r.charge v) ⊆ S.filter (fun f => inc f v) := by
          intro f hf
          rcases mem_insert.mp hf with rfl | old
          · exact mem_filter.mpr ⟨he,ev⟩
          have h := (r.cover f).mp ⟨v,old⟩
          exact mem_filter.mpr ⟨(mem_erase.mp h.1).2,r.incident v f old⟩
        have cap : (∑ f ∈ insert e (r.charge v), c f) ≤ T * H e * c e :=
          (sum_le_sum_of_subset_of_nonneg sub (fun f hf _ => hc f (mem_filter.mp hf).1)).trans small
        rw [sum_insert (fresh v)] at cap
        rw [show L v = insert e (r.charge v) by simp [L], sum_insert (fresh v), sum_insert (fresh v)]
        linarith only [r.bound v, mul_le_mul_of_nonneg_right cap (hc e he), sq_nonneg (c e)]
      · simpa [L,eq] using r.bound u

/-- Pay once for every discarded edge. The square roots in the hypothesis
use all original edges incident at each vertex, including surviving edges. -/
theorem deleted_bound [DecidableEq Edge] (inc : Edge → Vertex → Prop)
    (H c : Edge → ℝ) {T B : ℝ} (S : Finset Edge) (V : Finset Vertex)
    (hc : ∀ e ∈ S, 0 ≤ c e) (hH : ∀ e ∈ S, 0 ≤ H e) (hT : 0 ≤ T)
    (cover : ∀ e ∈ S, ∀ v, inc e v → v ∈ V)
    (budget : (∑ v ∈ V, Real.sqrt (total inc (fun e => H e * c e ^ 2) S v)) ≤ B) :
    ∃ G ⊆ S, (∀ e ∈ G, ∀ v, inc e v → T * H e * c e < total inc c G v) ∧
      (∑ e ∈ S \ G, c e) ≤ Real.sqrt (2 * T) * B := by
  obtain ⟨r⟩ := peel inc H c T S hc
  refine ⟨r.good, r.subset, r.survives, ?_⟩
  have part : S \ r.good = V.biUnion r.charge := by
    ext e
    rw [mem_sdiff, ← r.cover, mem_biUnion]
    exact ⟨fun ⟨v,h⟩ => ⟨v,cover e ((r.cover e).mp ⟨v,h⟩).1 v (r.incident v e h),h⟩,
      fun ⟨v,_,h⟩ => ⟨v,h⟩⟩
  rw [part, sum_biUnion (fun _ _ _ _ ne => r.separate ne)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left budget (Real.sqrt_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  have sub : r.charge v ⊆ S.filter (fun e => inc e v) := fun e h =>
    mem_filter.mpr ⟨((r.cover e).mp ⟨v,h⟩).1, r.incident v e h⟩
  have nn : 0 ≤ 2 * T := mul_nonneg zero_le_two hT
  rw [← Real.sqrt_mul nn]
  exact Real.le_sqrt_of_sq_le ((r.bound v).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun e he _ =>
      mul_nonneg (hH e (mem_filter.mp he).1) (sq_nonneg _))) nn))

end
end APulso.RelayPeel
