import APulso.TallyWeight
import APulso.TallyStripPassage

/-! Charge both columns to a common multiple of L² N, with no restriction
on how much longer the first interval may be. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {u g : ℝ → State} {s r a₀ a t b T σ L C N K : ℝ} {F : Finset Lattice}

theorem cost_sum_le {a b : ℝ} {A : Lattice → ℝ → ℝ} (ab : a ≤ b) (F : Finset Lattice)
    (v : Lattice → ℝ) (int : ∀ p ∈ F, IntervalIntegrable (fun x => (A p x)^2) volume a b)
    {f : ℝ → ℝ} (major : IntervalIntegrable f volume a b)
    (cap : ∀ x ∈ Icc a b, (∑ p ∈ F, (A p x)^2 / v p) ≤ f x) :
    (∑ p ∈ F, (∫ x in a..b, (A p x)^2) / v p) ≤ ∫ x in a..b, f x := by
  have each (p) (hp : p ∈ F) := (int p hp).div_const (v p)
  have all : IntervalIntegrable (fun x => ∑ p ∈ F, (A p x)^2 / v p) volume a b := by
    let h (p : Lattice) (x : ℝ) := A p x ^ 2 / v p
    change IntervalIntegrable (fun x => ∑ p ∈ F, h p x) volume a b
    have hi (p) (hp : p ∈ F) : IntervalIntegrable (h p) volume a b := each p hp
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F hi
  have le := intervalIntegral.integral_mono_on ab all major cap
  rw [intervalIntegral.integral_finsetSum each] at le
  simpa only [intervalIntegral.integral_div] using le

theorem giving_cost_on (run : Run u g s T) (hr : r ∈ Ico s T) (rt : r ≤ t)
    (tb : t < b) (bt : b < T) (F : Finset Lattice)
    (clock : ∀ y ∈ Icc t b, (∑ p ∈ F, ‖bilinear (u y).val (u y).val p‖^2) ≤ C*L^2*N^3)
    (pos : ∀ p ∈ F, 0 < ‖(u t).val p‖^2) (σ : ℝ) :
    (∑ p ∈ F, (∫ y in t..b, (upperStrip u g r t σ p y)^2) / ‖(u t).val p‖^2) ≤
      (b-t)*(4*C*L^2*N^3) := by
  have i (p) (_ : p ∈ F) := on_part (upperStrip_sq_integrable run hr t σ p) rt tb.le bt.le
  refine (cost_sum_le tb.le F (fun p => ‖(u t).val p‖^2) i
    (intervalIntegrable_const (c := 4*C*L^2*N^3)) ?_).trans_eq ?_
  · intro y hy
    have bound := clock y hy
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by ring))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => (div_le_iff₀' (pos p hp)).mpr (upperStrip_work ..)
  · rw [intervalIntegral.integral_const,smul_eq_mul]

theorem giving_cost (run : Run u g s T) (hr : r ∈ Ico s T) (rt : r ≤ t)
    (tb : t < b) (bt : b < T) (cap : BandBounds u r b L C)
    (np : 1 ≤ N) (F : Finset Lattice) (band : ∀ p ∈ F, length p ≤ 2*N)
    (pos : ∀ p ∈ F, 0 < ‖(u t).val p‖^2) (σ : ℝ) :
    (∑ p ∈ F, (∫ y in t..b, (upperStrip u g r t σ p y)^2) / ‖(u t).val p‖^2) ≤
      (b-t)*(4*C*L^2*N^3) :=
  giving_cost_on run hr rt tb bt F (fun y hy => cap.clock y ⟨rt.trans hy.1,hy.2⟩ N np F band) pos σ

theorem receipt_cost_on (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (at' : a < t) (tb : t ≤ b) (bt : b < T)
    (cap : WindowBounds u a t b L C N F) (small : σ ≤ 1/4) (np : 1 ≤ N) :
    (∑ p ∈ F, (∫ x in a..t, (weightedStrip u g r a t σ L p x)^2) / ‖(u t).val p‖^2) ≤
      4*C^2*L^2*N := by
  have lp := zero_lt_one.trans_le cap.scale
  have cp := zero_lt_one.trans_le cap.one
  have n := zero_lt_one.trans_le np
  have dp := Real.sqrt_pos.mpr (sub_pos.mpr at')
  have yc := (run.arc t ⟨hr.1.trans (ra.trans at'.le),tb.trans_lt bt⟩).slope_cont.mono
    (Icc_subset_Icc_left (hr.1.trans ra))
  let B := 4*C*N*(L/Real.sqrt (t-a))
  have bn : 0 ≤ B := by unfold B; positivity
  have i (p) (_ : p ∈ F) := weightedStrip_sq_integrable run hr ra at'.le (tb.trans_lt bt) σ lp p
  refine (cost_sum_le at'.le F (fun p => ‖(u t).val p‖^2) i
    ((yc.intervalIntegrable_of_Icc at'.le).const_mul B) ?_).trans ?_
  · intro x hx
    have bound := cap.slope x hx
    refine (Finset.sum_le_sum fun p _ => weightedStrip_work u g r a t x small p lp).trans ?_
    rw [← Finset.sum_div,← Finset.mul_sum]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound
      (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg _)).trans ?_
    unfold B
    rw [show 4*(C*N*Brocot.slopeSize (u x)^2) = 4*C*N*Brocot.slopeSize (u x)^2 by ring,
      mul_div_assoc,mul_assoc (4*C*N)]
    exact mul_le_mul_of_nonneg_left (weight_slope u a t x at' lp) (by positivity)
  · rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left cap.diss bn).trans_eq ?_
    unfold B
    field_simp

theorem receipt_cost (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (at' : a < t) (tb : t ≤ b) (bt : b < T)
    (cap : BandBounds u r b L C) (small : σ ≤ 1/4)
    (np : 1 ≤ N) (F : Finset Lattice) (band : ∀ p ∈ F, length p ≤ 2*N) :
    (∑ p ∈ F, (∫ x in a..t, (weightedStrip u g r a t σ L p x)^2) / ‖(u t).val p‖^2) ≤
      4*C^2*L^2*N :=
  receipt_cost_on run hr ra at' tb bt (cap.window ra at' tb np band) small np

theorem lossMoment_bounds_on (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra₀ : r ≤ a₀) (early : a₀ < t) (tb : t < b) (bt : b < T)
    (sp : 0 < σ) (small : σ ≤ 1/4) (F : Finset Lattice)
    (clock : ∀ y ∈ Icc t b, (∑ p ∈ F, ‖bilinear (u y).val (u y).val p‖^2) ≤ C*L^2*N^3)
    (rows : ∀ p ∈ F, ReadyRow u g r a₀ t b T σ p) :
    lossMoment u t b F ≤ 2 * (∑ p ∈ F, loss u t b p) ∧
      σ^2 * lossMoment u t b F ≤ 4*C*L^2*N^3*(b-t)^2 := by
  have rt := ra₀.trans early.le
  have pos (p) (hp : p ∈ F) := (rows p hp).height run hr rt tb.le bt small
  constructor
  · rw [lossMoment,Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => (div_le_iff₀ (pos p hp)).mpr ?_
    have h := strip_loss_le run hr rt tb.le bt small (rows p hp).lost (rows p hp).tiny
    linarith only [mul_le_mul_of_nonneg_left h (rows p hp).lost.le]
  have bound := giving_cost_on run hr rt tb bt F clock pos σ
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr tb.le)).trans_eq (by ring))
  rw [lossMoment,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  have h := (rows p hp)
  have late := strip_gift run hr rt tb bt sp small h.heat h.lost h.tiny
  have cs := (pow_le_pow_left₀ (mul_nonneg sp.le h.lost.le) late 2).trans
    (time_square tb (on_part (upperStrip_integrable run hr t σ p) rt tb.le bt.le)
      (on_part (upperStrip_sq_integrable run hr t σ p) rt tb.le bt.le))
  rw [← mul_div_assoc,← mul_pow,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right cs (pos p hp).le

theorem lossMoment_bounds (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra₀ : r ≤ a₀) (early : a₀ < t) (tb : t < b) (bt : b < T)
    (cap : BandBounds u r b L C) (sp : 0 < σ) (small : σ ≤ 1/4)
    (np : 1 ≤ N) (F : Finset Lattice) (rows : ∀ p ∈ F, ReadyRow u g r a₀ t b T σ p)
    (band : ∀ p ∈ F, length p ≤ 2*N) :
    lossMoment u t b F ≤ 2 * (∑ p ∈ F, loss u t b p) ∧
      σ^2 * lossMoment u t b F ≤ 4*C*L^2*N^3*(b-t)^2 :=
  lossMoment_bounds_on run hr ra₀ early tb bt sp small F
    (fun y hy => cap.clock y ⟨ra₀.trans (early.le.trans hy.1),hy.2⟩ N np F band) rows

end
end APulso.CutFlow
