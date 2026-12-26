import APulso.CompactScale
import APulso.ScaleNecessity

/-! A common response scale for a whole family of schedules. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.GlobalControl Set Real

/-- Exactly the schedule families with compact closure inside the open
ordered region admit one calibration for every target in the unit cube.
The same wind is used throughout. -/
theorem scale_iff {m : ℕ} {B r : ℝ} {D : Set (Fin m → ℝ)}
    (budget : 0 < B) (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < allowance B)
    (ord : ∀ d ∈ D, StrictMono d) (pos : ∀ d ∈ D, ∀ i, 0 < d i) :
    (∃ c : ℝ, 0 < c ∧ ∀ d ∈ D, ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ 1) →
      ∃! b : Fin (m+1) → ℝ, FixedRecord B c d y (release r b)) ↔
    IsCompact (closure D) ∧ ∀ d ∈ closure D, StrictMono d ∧ ∀ i, 0 < d i := by
  constructor
  · rintro ⟨c,hc,fit⟩
    exact scale_necessary (r := r) budget hc ord pos
      (fun d hd y hy => (fit d hd y hy).exists)
  rintro ⟨comp,h⟩
  obtain ⟨c,hc,ok⟩ := scale_compact hr small cheap comp
    (fun d hd => (h d hd).1) (fun d hd => (h d hd).2)
  refine ⟨c,hc,fun d hd y hy => ?_⟩
  obtain ⟨b,hb⟩ := ok d (subset_closure hd) y hy
  refine ⟨b,hb,fun z hz => ?_⟩
  exact identify_exact hr small cheap (ord d hd) (pos d hd) ((exp_pos _).trans hz.floor)
    ((exp_pos _).trans hb.floor) (hz.zero.trans hb.zero.symm)
    (fun i => (hz.values i).trans (hb.values i).symm)

end APulso.Slice.Late
