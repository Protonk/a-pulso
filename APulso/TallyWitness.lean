import APulso.TallyCost
import APulso.TallyEarlier
import APulso.TallyScale

/-! Keep the same frequency band, the same two intervals and the same
list throughout the lower bound on the rectangle. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

/-- The energy strips also certify net work between any two active
observations in the correct order. The weight stays with the first column. -/
structure TwoPassages (u g : ℝ → State) (r a t b σ L : ℝ) (F : Finset Lattice)
    (U : Lattice → ℝ) : Prop where
  scale : 0 < L
  margin : 0 < σ ∧ σ ≤ 1/4
  octave : ∃ N : ℝ, 1 ≤ N ∧ ∀ p ∈ F, N ≤ length p ∧ length p ≤ 2*N
  normalizer : ∀ p ∈ F, U p ^ 2 =
    (∫ x in a..t, (weightedStrip u g r a t σ L p x)^2) +
    (∫ y in t..b, (upperStrip u g r t σ p y)^2)
  receipts : ∀ p ∈ F, 0 < loss u t b p ∧
    σ*‖(u t).val p‖^2/5 ≤ (∫ x in a..t, lowerStrip u g r t σ p x) ∧
    σ * loss u t b p ≤ (∫ y in t..b, upperStrip u g r t σ p y)
  early : RectRates F (weightedStrip u g r a t σ L) U a t
  late : RectRates F (upperStrip u g r t σ) U t b
  pos : ∀ p ∈ F, 0 < U p
  net : ∀ p ∈ F, ∀ x ∈ Icc a t, ∀ y ∈ Icc t b, 0 < lowerStrip u g r t σ p x →
    0 < upperStrip u g r t σ p y →
    0 < gain u x y p ∧ 0 < ‖(u y).val p‖^2 - ‖(u x).val p‖^2

variable {u g : ℝ → State} {s r a₀ a t b T σ L C N K α : ℝ}

theorem strip_rectangle_bill_on (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (at' : a < t) (tb : t < b) (bt : b < T)
    {F : Finset Lattice} (cap : WindowBounds u a t b L C N F)
    (sp : 0 < σ) (small : σ ≤ 1/4)
    (np : 1 ≤ N) (nk : N^2*(b-t) ≤ K^2)
    (rows : ∀ p ∈ F, ReadyRow u g r a₀ t b T σ p)
    (band : ∀ p ∈ F, N ≤ length p ∧ length p ≤ 2*N)
    (low : ∀ p ∈ F, ‖(u a).val p‖^2 ≤ σ*‖(u t).val p‖^2/4) :
    ∃ U : Lattice → ℝ, TwoPassages u g r a t b σ L F U ∧
      (∑ p ∈ F, U p ^ 2 / ‖(u t).val p‖^2) ≤ (4*C^2 + 4*C*K^2)*L^2*N ∧
      (σ^2/5)^2 * (∑ p ∈ F, loss u t b p)^4 ≤
        rectMass F (weightedStrip u g r a t σ L) (upperStrip u g r t σ) U a t b *
        ((b-t)*((1+C)*(t-a))) * (lossMoment u t b F*((4*C^2 + 4*C*K^2)*L^2*N)) := by
  let A := weightedStrip u g r a t σ L
  let G := upperStrip u g r t σ
  let v (p : Lattice) := ‖(u t).val p‖^2
  let X (p) := ∫ x in a..t, (A p x)^2
  let Y (p) := ∫ y in t..b, (G p y)^2
  let U (p) := Real.sqrt (X p + Y p)
  have rt := ra.trans at'.le
  have cp := zero_lt_one.trans_le cap.one
  have lp := zero_lt_one.trans_le cap.scale
  have n := zero_lt_one.trans_le np
  have hp := sub_pos.mpr tb
  have d := sub_pos.mpr at'
  have pass (p) (mem : p ∈ F) := strip_passages run hr ra at' tb bt sp small
    (rows p mem).heat (rows p mem).lost (rows p mem).tiny (low p mem)
  have vp (p) (mem : p ∈ F) : 0 < v p := (rows p mem).height run hr rt tb.le bt small
  have xn (p) : 0 ≤ X p := intervalIntegral.integral_nonneg at'.le (fun _ _ => sq_nonneg _)
  have yn (p) : 0 ≤ Y p := intervalIntegral.integral_nonneg tb.le (fun _ _ => sq_nonneg _)
  have eq (p) : U p ^ 2 = X p + Y p := Real.sq_sqrt (add_nonneg (xn p) (yn p))
  have ai (p) := weightedStrip_sq_integrable run hr ra at'.le (tb.trans bt) σ lp p
  have gi (p) := on_part (upperStrip_sq_integrable run hr t σ p) rt tb.le bt.le
  have up (p) (mem : p ∈ F) : 0 < U p := by
    have price := (mul_pos sp (rows p mem).lost).trans_le (pass p mem).2.2.1
    have pay : 0 < Y p * (b-t) := (sq_pos_of_pos price).trans_le
      (time_square tb (on_part (upperStrip_integrable run hr t σ p) rt tb.le bt.le) (gi p))
    exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (xn p) (pos_of_mul_pos_left pay hp.le))
  have ha : RectRates F A U a t := ⟨at'.le,fun p _ x _ => (weightedStrip_le _ _ _ _ _ _ x lp p).1,
    fun p _ => ai p,fun p _ => (le_add_of_nonneg_right (yn p)).trans_eq (eq p).symm⟩
  have hg : RectRates F G U t b := ⟨tb.le,fun _ _ _ _ => upperStrip_nn ..,fun p _ => gi p,
    fun p _ => (le_add_of_nonneg_left (xn p)).trans_eq (eq p).symm⟩
  refine ⟨U,⟨lp,⟨sp,small⟩,⟨N,np,band⟩,fun p _ => eq p,fun p mem =>
    ⟨(rows p mem).lost,(pass p mem).2.1,(pass p mem).2.2.1⟩,ha,hg,up,
    fun p mem => (pass p mem).2.2.2⟩,?_⟩
  have bill : (∑ p ∈ F, U p ^ 2 / v p) ≤ (4*C^2 + 4*C*K^2)*L^2*N := by
    simp_rw [eq,add_div,Finset.sum_add_distrib]
    refine (add_le_add (receipt_cost_on run hr ra at' tb.le bt cap small np)
      (giving_cost_on run hr rt tb bt F cap.clock vp σ)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left nk (by positivity : 0 ≤ 4*C*L^2*N)]

  refine ⟨bill,?_⟩
  have cost := ((weight_cont run (hr.1.trans ra) at'.le (tb.trans bt) L).pow 2).intervalIntegrable
    (μ := volume)
  have raw (p) (_ : p ∈ F) := on_part (lowerStrip_integrable run hr t σ p) ra at'.le
    (tb.trans bt).le
  have factor (p) (_ : p ∈ F) (x) (_ : x ∈ Icc a t) :
      receiptWeight u a t L x * A p x = lowerStrip u g r t σ p x :=
    mul_div_cancel₀ _ (zero_lt_one.trans_le (receiptWeight_one u a t x lp)).ne'
  refine le_trans (rectangle_moment ha hg tb raw factor cost
    (by positivity : 0 < (1+C)*(t-a)) (weight_cost_of_diss run hr ra at' tb.le bt cap.scale cap.diss)
    (fun p _ => loss_nn u t b p) vp up sp (fun p mem => (pass p mem).2.1)
    (fun p mem => (pass p mem).2.2.1)) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bill
    (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg (rectMass_nonnegative _ _ _ _ at'.le tb.le) (by positivity))

theorem strip_rectangle_bill (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (at' : a < t) (tb : t < b) (bt : b < T)
    (cap : BandBounds u r b L C) (sp : 0 < σ) (small : σ ≤ 1/4)
    (np : 1 ≤ N) (nk : N^2*(b-t) ≤ K^2)
    (F : Finset Lattice) (rows : ∀ p ∈ F, ReadyRow u g r a₀ t b T σ p)
    (band : ∀ p ∈ F, N ≤ length p ∧ length p ≤ 2*N)
    (low : ∀ p ∈ F, ‖(u a).val p‖^2 ≤ σ*‖(u t).val p‖^2/4) :
    ∃ U : Lattice → ℝ, TwoPassages u g r a t b σ L F U ∧
      (∑ p ∈ F, U p ^ 2 / ‖(u t).val p‖^2) ≤ (4*C^2 + 4*C*K^2)*L^2*N ∧
      (σ^2/5)^2 * (∑ p ∈ F, loss u t b p)^4 ≤
        rectMass F (weightedStrip u g r a t σ L) (upperStrip u g r t σ) U a t b *
        ((b-t)*((1+C)*(t-a))) * (lossMoment u t b F*((4*C^2 + 4*C*K^2)*L^2*N)) :=
  strip_rectangle_bill_on run hr ra at' tb bt
    (cap.window ra at' tb.le np (fun p hp => (band p hp).2)) sp small np nk rows band low

theorem strip_rectangle (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (at' : a < t) (tb : t < b) (bt : b < T)
    (cap : BandBounds u r b L C) (sp : 0 < σ) (small : σ ≤ 1/4)
    (np : 1 ≤ N) (nk : N^2*(b-t) ≤ K^2)
    (F : Finset Lattice) (rows : ∀ p ∈ F, ReadyRow u g r a₀ t b T σ p)
    (band : ∀ p ∈ F, N ≤ length p ∧ length p ≤ 2*N)
    (low : ∀ p ∈ F, ‖(u a).val p‖^2 ≤ σ*‖(u t).val p‖^2/4) :
    ∃ U : Lattice → ℝ, TwoPassages u g r a t b σ L F U ∧
      (σ^2/5)^2 * (∑ p ∈ F, loss u t b p)^4 ≤
        rectMass F (weightedStrip u g r a t σ L) (upperStrip u g r t σ) U a t b *
        ((b-t)*((1+C)*(t-a))) * (lossMoment u t b F*((4*C^2 + 4*C*K^2)*L^2*N)) := by
  obtain ⟨U,pass,_,bound⟩ := strip_rectangle_bill run hr ra at' tb bt cap sp small np nk F
    rows band low
  exact ⟨U,pass,bound⟩

/-- An octave that pays at the chosen scale supplies one earlier interval
and a sublist for which the rectangle has a fixed positive lower bound. -/
theorem paying_rectangle (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra₀ : r ≤ a₀) (early : a₀ < t) (tb : t < b) (bt : b < T)
    (cap : BandBounds u r b L C) (sp : 0 < σ) (small : σ ≤ 1/4)
    (np : 1 ≤ N) (F : Finset Lattice) (rows : ∀ p ∈ F, ReadyRow u g r a₀ t b T σ p)
    (band : ∀ p ∈ F, N ≤ length p ∧ length p ≤ 2*N)
    (cut : ∀ p ∈ F, length p ^ 2 * (b-t) ≤ K^2)
    (zp : 0 < ∑ p ∈ F, loss u t b p) (ap : 0 < α)
    (pay : Paying α (L*Real.sqrt (b-t)) (b-t) N (∑ p ∈ F, loss u t b p)) :
    ∃ a ∈ Ico a₀ t, ∃ G ⊆ F, ∃ U, TwoPassages u g r a t b σ L G U ∧
      bandPrice α σ C K ≤
        rectMass G (weightedStrip u g r a t σ L) (upperStrip u g r t σ) U a t b := by
  have fne : F.Nonempty := Finset.nonempty_of_ne_empty (by
    intro empty
    rw [empty,Finset.sum_empty] at zp
    exact lt_irrefl _ zp)
  have vp (p) (mem : p ∈ F) := (rows p mem).height run hr (ra₀.trans early.le) tb.le bt small
  have dp : 0 < lossMoment u t b F := Finset.sum_pos
    (fun p mem => div_pos (sq_pos_of_pos (rows p mem).lost) (vp p mem)) fne
  have n := zero_lt_one.trans_le np
  have lp := zero_lt_one.trans_le cap.scale
  have cp := zero_lt_one.trans_le cap.one
  have hp := sub_pos.mpr tb
  have nk : N^2*(b-t) ≤ K^2 := by
    obtain ⟨p,hp'⟩ := fne
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n.le (band p hp').1 2)
      hp.le).trans (cut p hp')
  obtain ⟨coarse,fine⟩ := lossMoment_bounds run hr ra₀ early tb bt cap sp small np F rows
    (fun p mem => (band p mem).2)
  obtain ⟨a,ha,G,sub,ret,low,delay⟩ := earlier_list run hr ra₀ early tb bt cap.toClockEnergy
    sp small np F rows (fun p mem => (band p mem).1) zp
  obtain ⟨U,passes,le⟩ := strip_rectangle run hr (ra₀.trans ha.1) ha.2 tb bt cap sp small
    np nk G (fun p mem => rows p (sub mem)) (fun p mem => band p (sub mem)) low
  have mn := rectMass_nonnegative G (weightedStrip u g r a t σ L)
    (upperStrip u g r t σ) U ha.2.le tb.le
  refine ⟨a,ha,G,sub,U,passes,bandPrice_le ap sp cp hp lp n zp dp mn pay coarse fine delay ?_⟩
  have moment : lossMoment u t b G ≤ lossMoment u t b F := by
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
      div_nonneg (sq_nonneg _) (sq_nonneg _))
  have da := sub_pos.mpr ha.2
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos zp).le ret 4)
    (sq_nonneg _)).trans (le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right moment (by positivity)) (by positivity)))

end
end APulso.CutFlow
