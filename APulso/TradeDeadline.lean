import APulso.TradeLevel

/-! Take the latest of the individual last visits. At this date at
least one supplier is exactly at its level. Every nonempty sublist
stays strictly above its own level at every later date through the
start of the chosen delivery interval. -/

namespace APulso.CutFlow.Trade
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory Finset
noncomputable section

variable {u g : ℝ → State} {s T b₀ d e a b m : ℝ} {C : Lattice → ℝ}
    {L F U : Finset Lattice}

private theorem latest (ne : L.Nonempty) (ba : b₀ < a) {H : Lattice → ℝ → ℝ}
    {G : Lattice → Icc a b → ℝ} (cont : ∀ p ∈ L, ContinuousOn (H p) (Icc b₀ a))
    (inc : ∀ p ∈ L, StrictMono (G p))
    (bounds : ∀ p ∈ L, ∀ t, G p t ∈ Ioo (H p b₀) (H p a)) :
    ∃ w : Icc a b → ℝ, StrictMono w ∧ ∀ t, w t ∈ Ioo b₀ a ∧
      (∃ p ∈ L, H p (w t) = G p t) ∧
      ∀ p ∈ L, G p t ≤ H p (w t) ∧ ∀ q ∈ Ioc (w t) a, G p t < H p q := by
  have pick (t : Icc a b) (p) (hp : p ∈ L) :
      ∃ x ∈ Ioo b₀ a, H p x = G p t ∧ ∀ q ∈ Ioc x a, G p t < H p q := by
    obtain ⟨lo,hi⟩ := bounds p hp t
    obtain ⟨x,bx,xa,eq,last⟩ := strip_last ba.le (cont p hp) lo.le hi
    refine ⟨x,⟨bx.lt_of_ne (fun h => lo.ne (h.symm ▸ eq)),xa⟩,eq,fun q hq => ?_⟩
    rcases hq.2.eq_or_lt with rfl|lt
    · exact hi
    exact last q ⟨hq.1,lt⟩
  choose! f inside hit late using pick
  choose p hp top using fun t => exists_max_image L (f t) ne
  let w t := f t (p t)
  have mem (t) : w t ∈ Ioo b₀ a := inside t _ (hp t)
  have enough (t) (i) (hi : i ∈ L) (q) (hq : q ∈ Icc (w t) a) : G i t ≤ H i q := by
    rcases ((top t i hi).trans hq.1).eq_or_lt with rfl|lt
    · exact (hit t i hi).ge
    exact (late t i hi _ ⟨lt,hq.2⟩).le
  refine ⟨w,?_,fun t => ⟨mem t,⟨_,hp t,hit t _ (hp t)⟩,fun i hi =>
    ⟨enough t i hi _ ⟨le_rfl,(mem t).2.le⟩,fun q hq =>
      late t i hi q ⟨(top t i hi).trans_lt hq.1,hq.2⟩⟩⟩⟩
  intro t r tr
  apply lt_of_not_ge
  intro bad
  exact (inc _ (hp t) tr).not_ge
    ((enough r _ (hp t) _ ⟨bad,(mem t).2.le⟩).trans_eq (hit t _ (hp t)))

/-- One increasing deadline works for the entire list and for every
sublist. The supplier attaining equality can depend on the date. -/
theorem FixedSupply.deadline (h : FixedSupply u b₀ d e m C L F U) (run : Run u g s T)
    (sb : s ≤ b₀) (bd : b₀ ≤ d) (et : e ≤ T) (mp : 0 < m)
    (ab : a < b) (inside : Icc a b ⊆ Ioo d e) :
    ∃ w : Icc a b → ℝ, StrictMono w ∧ ∀ t, w t ∈ Ioo b₀ a ∧
      (∃ p ∈ L, receiptTo u b₀ (w t) {p} (F ∪ U) = level u b₀ a b m t {p} (F ∪ U)) ∧
      ∀ D ⊆ L, D.Nonempty →
        level u b₀ a b m t D (F ∪ U) ≤ receiptTo u b₀ (w t) D (F ∪ U) ∧
        ∀ q ∈ Ioc (w t) a, level u b₀ a b m t D (F ∪ U) < receiptTo u b₀ q D (F ∪ U) := by
  have ba := bd.trans_lt (inside (left_mem_Icc.mpr ab.le)).1
  have bt := (inside (right_mem_Icc.mpr ab.le)).2.trans_le et
  have ne : L.Nonempty := by
    by_contra! empty
    have many := h.many
    simp [empty] at many
  let H (p : Lattice) (y : ℝ) := receiptTo u b₀ y {p} (F ∪ U)
  let G (p : Lattice) (t : Icc a b) := level u b₀ a b m t {p} (F ∪ U)
  have cont (p) (hp : p ∈ L) : ContinuousOn (H p) (Icc b₀ a) := by
    have c := boundaryIn_cont run sb ba.le (ab.trans bt)
      (h.off.mono_left (singleton_subset_iff.mpr hp))
    rw [← uIcc_of_le ba.le]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le ba.le]
    exact c.integrableOn_Icc
  have inc (p) (hp : p ∈ L) : StrictMono (G p) := fun x y xy =>
    h.level_strictMonoOn run sb bd et mp (singleton_subset_iff.mpr hp) (singleton_nonempty p)
      ab inside x.property y.property xy
  have bounds (p) (hp : p ∈ L) (t) : G p t ∈ Ioo (H p b₀) (H p a) := by
    rw [show H p b₀ = 0 by simp [H,receiptTo]]
    exact h.level_pos_lt run sb bd et mp (singleton_subset_iff.mpr hp) (singleton_nonempty p)
      t.property inside
  obtain ⟨w,ord,mark⟩ := latest ne ba cont inc bounds
  refine ⟨w,ord,fun t => ?_⟩
  obtain ⟨wt,hit,paid⟩ := mark t
  refine ⟨wt,hit,fun D sub nonempty => ?_⟩
  have off := h.off.mono_left sub
  rw [level_sum run sb ba.le t.property bt off m]
  constructor
  · rw [receiptTo_sum run sb wt.1.le (wt.2.trans (ab.trans bt)) off]
    exact sum_le_sum fun p hp => (paid p (sub hp)).1
  intro q hq
  rw [receiptTo_sum run sb (wt.1.trans hq.1).le (hq.2.trans_lt (ab.trans bt)) off]
  exact sum_lt_sum_of_nonempty nonempty fun p hp => (paid p (sub hp)).2 q hq

end
end APulso.CutFlow.Trade
