import APulso.HistoryGuard
import APulso.HistorySelect
import APulso.TallyFinal

/-! The two smaller passages use the original normalizers.
Put the allowance and relative error tests inside the pair credit. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {u g : ℝ → State} {s r a t b T σ L C K α N Z D l : ℝ}
  {R : Lattice → ℝ → ℝ} {F : Finset Lattice} {U : Lattice → ℝ}

theorem GuardedBand.height (h : GuardedBand u g r a t b T σ L C K α N Z D R l F)
    (run : Run u g s T) (hr : r ∈ Ico s T) (p) (hp : p ∈ F) :
    0 < ‖(u t).val p‖^2 :=
  (h.rows p hp).height run hr (h.ra.trans h.early.le) h.late.le h.attained h.small

theorem GuardedBand.passages (h : GuardedBand u g r a t b T σ L C K α N Z D R l F)
    (run : Run u g s T) (hr : r ∈ Ico s T) (cost : BandError u s T R) (lp : 0 < l) :
    ∃ U, TwoPassages u g r a t b σ L F U ∧ ProtectedPassages u g r a t b σ L F U R l ∧
      (∑ p ∈ F, U p ^ 2 / ‖(u t).val p‖^2) ≤ (4*C^2 + 4*C*K^2)*L^2*N := by
  obtain ⟨U,pass,bill,_⟩ := strip_rectangle_bill_on run hr h.ra h.early h.late h.attained h.cap
    h.margin h.small h.np h.nk h.rows h.band (fun p hp => (h.rows p hp).low)
  exact ⟨U,pass,protected_passages run hr h.ra h.early h.late h.attained pass cost lp h.bills,bill⟩

theorem RectRates.pair_mono {A P : Lattice → ℝ → ℝ}
    (ha : RectRates F A U a t) (hp : RectRates F P U a t)
    (le : ∀ i x, A i x ≤ P i x) {i k} (hi : i ∈ F) (hk : k ∈ F) :
    (∫ x in a..t, A i x * A k x) ≤ (∫ x in a..t, P i x * P k x) :=
  intervalIntegral.integral_mono_on_of_le_Ioo ha.ordered (ha.integrable_product hi hk)
    (hp.integrable_product hi hk) fun x hx =>
      mul_le_mul (le i x) (le k x) (ha.nonneg k hk x hx) (hp.nonneg i hi x hx)

theorem ProtectedPassages.credit (safe : ProtectedPassages u g r a t b σ L F U R l)
    (run : Run u g s T) (hr : r ∈ Ico s T) (ra : r ≤ a)
    (at' : a < t) (tb : t < b) (bt : b < T) (pass : TwoPassages u g r a t b σ L F U)
    (j : ℕ) (μ ν : ℝ) :
    jointCredit F (protectedEarly u g r a t σ L R l)
      (protectedRate R l (upperStrip u g r t σ)) U a t b j μ ν ≤
      twoCredit F (fun p x => receiving u g r x p) (fun p y => matched u g r y p) a t b := by
  refine (jointCredit_le safe.early safe.late pass.pos j μ ν).trans
    (le_trans ?_ (stripCredit_le run hr ra at' tb bt pass.scale σ F))
  unfold twoCredit
  refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk => ?_
  split
  · exact le_rfl
  exact min_le_min (safe.early.pair_mono pass.early safe.early_le hp hk)
    (safe.late.pair_mono pass.late safe.late_le hp hk)

theorem ProtectedPassages.diagonal (safe : ProtectedPassages u g r a t b σ L F U R l)
    (pass : TwoPassages u g r a t b σ L F U) :
    (∫ y in t..b, ∑ p ∈ F, (protectedRate R l (upperStrip u g r t σ) p y)^2) ≤
      ∫ y in t..b, ∑ p ∈ F, (upperStrip u g r t σ p y)^2 :=
  intervalIntegral.integral_mono_on_of_le_Ioo safe.late.ordered safe.late.sumSquares
    pass.late.sumSquares (fun y _ => Finset.sum_le_sum fun p _ =>
      pow_le_pow_left₀ (protectedRate_nn ..) (safe.late_le p y) 2)

end
end APulso.CutFlow
