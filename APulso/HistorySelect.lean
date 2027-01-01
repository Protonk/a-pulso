import APulso.TallyBlock
import APulso.HistoryBudget
import APulso.HistoryPrune
import APulso.CompanyBand
import APulso.HistoryFloor

/-! After the old record, erasure budget and relative tolerance have
been fixed, choose a single band. Keep Z and D from before any deletions. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Real

/-- A selected band with estimates on its own window and both bills paid. -/
structure GuardedBand (u g : ℝ → State) (r a t b T σ L C K α N Z D : ℝ)
    (R : Lattice → ℝ → ℝ) (l : ℝ) (F : Finset Lattice) : Prop where
  ra : r ≤ a
  early : a < t
  late : t < b
  attained : b < T
  room : b-t ≤ T-b
  cap : WindowBounds u a t b L C N F
  margin : 0 < σ
  small : σ ≤ 1/4
  np : 1 ≤ N
  nk : N^2*(b-t) ≤ K^2
  zp : 0 < Z
  dp : 0 < D
  pay : Paying α (L*√(b-t)) (b-t) N Z
  narrow : α^16 * (N*√(b-t)) ≤ (Z/(L*√(b-t)))^16
  wide : 1 ≤ L*√(b-t)*(b-t)*N^3 → α^15 ≤ (Z/(L*√(b-t)))^15*(L*√(b-t)*(b-t)*N^3)
  zq : Z ≤ L*√(b-t)
  coarse : D ≤ 2*Z
  fine : σ^2*D ≤ 4*C*L^2*N^3*(b-t)^2
  delay : (t-a)*N^4*Z^4 ≤ (32*C*L*D/σ)^2
  mass : Z/4 ≤ ∑ p ∈ F, loss u t b p
  moment : lossMoment u t b F ≤ D
  rows : ∀ p ∈ F, ReadyRow u g r a t b T σ p
  band : ∀ p ∈ F, N ≤ length p ∧ length p ≤ 2*N
  bills : ∀ p ∈ F, (∫ x in a..t, R p x) ≤ l*σ/1000*‖(u t).val p‖^2 ∧
    (∫ y in t..b, R p y) ≤ l*σ/1000*loss u t b p

variable {u g : ℝ → State} {s r T : ℝ}

theorem missed_guarded_band (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ C K σ α κ : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ 0 < σ ∧ 0 < α ∧ 0 < κ ∧
      ∀ E : Lattice → ℝ, (∀ i, 0 ≤ E i) → Summable (fun i => length i * E i) →
      ∀ R, BandError u s T R → ∀ l : ℝ, 0 < l → ∀ a₀ ∈ Ico r T, ∀ H : Finset Lattice,
      ∃ a t b L N Z D, ∃ F : Finset Lattice, a₀ < a ∧ Disjoint F H ∧
        κ*(L*√(b-t)) ≤ score u t b ∧
        laterPrice α ((κ/4/C)^2/4) K ≤ N*Z ∧
        (∀ i ∈ F, E i ≤ σ*‖(u t).val i‖^2/4) ∧
        GuardedBand u g r a t b T σ L C K α N Z D R l F := by
  obtain ⟨κ,kp,clock⟩ := missed_clock run hr miss
  obtain ⟨B,bo,energy⟩ := clock_energy run hr
  obtain ⟨C,co,spectrum⟩ := band_bounds bo
  obtain ⟨K,σ,ko,sp,small,pick⟩ := selected_rows_range run hr co kp
  obtain ⟨α,ap,choose⟩ := company_band (half_pos kp) ko
  have cp := zero_lt_one.trans_le co
  refine ⟨C,K,σ,α,κ,co,ko,sp,ap,kp,?_⟩
  intro E en fin R cost l hl a₀ ha₀ H
  obtain ⟨I,test⟩ := history_floor en fin kp cp sp
  obtain ⟨w,wt,budget⟩ := cost.budgets run hr cp sp ap
    (by positivity : 0 < (κ/4/C)^2/4) (zero_lt_one.trans_le ko)
    (by positivity : 0 < l*σ/1000/64)
  obtain ⟨a₁,lt,aT⟩ := exists_between (max_lt ha₀.2 wt)
  obtain ⟨aa,wa⟩ := max_lt_iff.mp lt
  have ra₁ := ha₀.1.trans aa.le
  obtain ⟨z,zt,good⟩ := pick a₁ ⟨ra₁,aT⟩ (H ∪ I)
  obtain ⟨t,b,L,late,rt,tb,bt,room,lo,all,score⟩ := clock (max z a₁) (max_lt zt aT)
  obtain ⟨zt',early⟩ := max_lt_iff.mp late
  have cap := spectrum _ _ _ _ (energy b ⟨rt.trans tb,bt⟩ L lo all)
  obtain ⟨F,fresh,rows,cut,high,large⟩ := good t b L zt' early tb bt cap score
  have hp := sub_pos.mpr tb
  have lp := zero_lt_one.trans_le lo
  have bottom (i) (hi : i ∈ F) : κ/4/C ≤ L*√(b-t)*length i := by
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (norm_nonneg _))
    rw [mul_pow,mul_pow,sq_sqrt hp.le]
    exact (high i hi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_self_pow₀ lo (by decide : 2 ≠ 0)) hp.le)
      (sq_nonneg _))
  have height (i) (hi : i ∈ F) := strip_loss_le run hr rt.le tb.le bt small
    (rows i hi).lost (rows i hi).tiny
  obtain ⟨W,wf,highRow,losses⟩ := test (fresh.mono_right Finset.subset_union_right)
    (by positivity : 0 < L*√(b-t)) bottom height large
  obtain ⟨N,np,G,gw,band,zp,pay,narrow,wide⟩ :=
    choose _ _ hp lo W (loss u t b) (fun p mem => (rows p (wf mem)).key)
      (fun p mem => cut p (wf mem)) (loss_nn u t b) losses
  have sub := gw.trans wf
  let Z := ∑ p ∈ G, loss u t b p
  let D := lossMoment u t b G
  have n := zero_lt_one.trans_le np
  have vp (p) (mem : p ∈ G) := (rows p (sub mem)).height run hr rt.le tb.le bt small
  have ne := Finset.nonempty_of_sum_ne_zero zp.ne'
  have dp : 0 < D := Finset.sum_pos
    (fun p mem => div_pos (sq_pos_of_pos (rows p (sub mem)).lost) (vp p mem)) ne
  obtain ⟨p,pm⟩ := ne
  have nk : N^2*(b-t) ≤ K^2 := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ n.le (band p pm).1 2) hp.le).trans (cut p (sub pm))
  have edge : (κ/4/C)^2/4 ≤ L*(b-t)*N^2 := by
    have le := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (n.le.trans (band p pm).1) (band p pm).2 2) (mul_pos lp hp).le
    linarith only [le,high p (sub pm)]
  have sum := attained_losses run (hr.1.trans rt.le) tb bt
  have zq : Z ≤ L*√(b-t) := (sum.summable.sum_le_tsum G (fun i _ => loss_nn u t b i)).trans
    (sum.tsum_eq.le.trans (all t b rt.le tb le_rfl))
  have floor : laterPrice α ((κ/4/C)^2/4) K ≤ N*Z := by
    apply le_of_mul_le_mul_right _ zp
    have gp : 0 < (κ/4/C)^2/4 := by positivity
    have kk := zero_lt_one.trans_le ko
    exact (mul_le_mul_of_nonneg_left zq (laterPrice_pos ap gp kk).le).trans
      ((later_price ap gp kk hp lo n zp nk edge pay).trans_eq (by unfold Z; ring))
  obtain ⟨coarse,fine⟩ := lossMoment_bounds run hr ra₁ early tb bt cap sp small np G
    (fun i mem => rows i (sub mem)) (fun i mem => (band i mem).2)
  obtain ⟨a,ha,S,sg,ret,low,delay⟩ := earlier_list run hr ra₁ early tb bt cap.toClockEnergy
    sp small np G (fun i mem => rows i (sub mem)) (fun i mem => (band i mem).1) zp
  have ra := ra₁.trans ha.1
  obtain ⟨left,right⟩ := budget a t b L N Z D (wa.trans_le ha.1) ra ha.2 tb bt
    cap.toClockEnergy np zp dp nk edge zq pay coarse fine delay S (fun i mem => (band i (sg mem)).1)
  have sm : lossMoment u t b S ≤ D := Finset.sum_le_sum_of_subset_of_nonneg sg
    (fun _ _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨J,js,mass,bills⟩ := prune_bills (v := fun i => ‖(u t).val i‖^2)
    (X := fun i => ∫ x in a..t, R i x) (Y := fun i => ∫ y in t..b, R i y)
    (q := loss u t b) (by positivity : 0 < l*σ/1000) zp (fun i mem => vp i (sg mem))
    (fun i _ => intervalIntegral.integral_nonneg ha.2.le fun x _ => cost.nn i x)
    (fun i _ => intervalIntegral.integral_nonneg tb.le fun y _ => cost.nn i y) ret sm left right
  have jf := (js.trans sg).trans sub
  refine ⟨a,t,b,L,N,Z,D,J,aa.trans_le ha.1,(fresh.mono_left jf).mono_right Finset.subset_union_left,
    score,floor,fun i hi => highRow i (gw (sg (js hi))),ra,ha.2,tb,bt,room,
    cap.window ra ha.2 tb.le np (fun i mem => (band i (sg (js mem))).2),
    sp,small,np,nk,zp,dp,pay,narrow,wide,zq,coarse,fine,delay,mass,?_,?_,
    fun i mem => band i (sg (js mem)),bills⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg js
      (fun _ _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))).trans sm
  · exact fun i mem => { rows i (jf mem) with low := low i (js mem) }

end
end APulso.CutFlow
