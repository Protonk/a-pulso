import APulso.RelayMotion
import APulso.MovingExcess

/-! Choose a late start before choosing any receiving rows.
A bound on all attained prefix integrals replaces any integral beyond
a missing endpoint. Uniqueness identifies the common part of two arcs. -/

namespace APulso.RelayLate
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

open Brocot (slopeSize)
open RelayMotion

variable {b s t H K δ : ℝ} {a : State} {g u v : ℝ → State} {U : ℝ → ℝ}

structure Prefix (a : State) (g : ℝ → State) (b H t : ℝ) (u : ℝ → State) : Prop where
  date : t ∈ Icc b H
  init : u b = a
  arc : Arc u (fun x => (g x).val) b t

/-- Finiteness on the whole attained interval, stated without evaluating
a solution at a missing date. The time allowance is fixed across prefixes. -/
structure Budget (a : State) (g : ℝ → State) (b H : ℝ) (U : ℝ → ℝ) : Prop where
  nonneg : ∀ r ∈ Icc b H, 0 ≤ U r
  integrable : ∀ t u, Prefix a g b H t u → IntervalIntegrable (rate u U) volume b t
  bounded : ∃ C, ∀ t u, Prefix a g b H t u → bill u U b t ≤ C

theorem Prefix.restrict (p : Prefix a g b H t u) (hs : s ∈ Icc b t) :
    Prefix a g b H s u :=
  ⟨⟨hs.1,hs.2.trans p.date.2⟩, p.init, p.arc.restrict le_rfl hs.2⟩

theorem Prefix.bill_eq (p : Prefix a g b H t u) (q : Prefix a g b H s v)
    (st : s ≤ t) (U : ℝ → ℝ) : bill u U b s = bill v U b s := by
  have same := (p.arc.restrict le_rfl st).unique q.arc (p.init.trans q.init.symm)
  unfold bill
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le q.date.1]
  intro x hx
  unfold rate
  rw [same hx]

theorem Budget.tail_integrable (B : Budget a g b H U) (p : Prefix a g b H t u)
    (bs : b ≤ s) (st : s ≤ t) : IntervalIntegrable (rate u U) volume s t :=
  (B.integrable _ _ p).mono_set (by
    rw [uIcc_of_le st, uIcc_of_le p.date.1]
    exact Icc_subset_Icc_left bs)

/-- Start no earlier than an arbitrary already attained date. The
witness precedes the choices of both the later arc and its endpoint. -/
theorem Budget.late (B : Budget a g b H U) (p : Prefix a g b H s v) (hd : 0 < δ) :
    ∃ r w, s ≤ r ∧ Prefix a g b H r w ∧
      ∀ t u, Prefix a g b H t u → r ≤ t → bill u U r t < δ := by
  let D := {x : ℝ | ∃ r w, s ≤ r ∧ Prefix a g b H r w ∧ bill w U b r = x}
  have ne : D.Nonempty := ⟨_,s,v,le_rfl,p,rfl⟩
  obtain ⟨C,hC⟩ := B.bounded
  have bounded : BddAbove D := by
    refine ⟨C, ?_⟩
    rintro x ⟨r,w,_,hw,rfl⟩
    exact hC _ _ hw
  obtain ⟨_, ⟨r,w,sr,pr,rfl⟩,near⟩ := exists_lt_of_lt_csSup ne
    (sub_lt_self (sSup D) hd)
  refine ⟨r,w,sr,pr,fun t u pt rt => ?_⟩
  have cap : bill u U b t ≤ sSup D :=
    le_csSup bounded ⟨t,u,sr.trans rt,pt,rfl⟩
  have eq : bill u U b r + bill u U r t = bill u U b t :=
    intervalIntegral.integral_add_adjacent_intervals
      (B.integrable _ _ (pt.restrict ⟨pr.date.1, rt⟩)) (B.tail_integrable pt pr.date.1 rt)
  rw [pt.bill_eq pr rt] at eq
  linarith only [eq, cap, near]

theorem energy_cont {f : ℝ → Coeffs} (h : Arc u f b t) :
    ContinuousOn (fun r => energy (u r)) (Icc b t) := by
  have eq (x : State) : ‖lowerOperator 3 (hilbert3 x)‖ ^ 2 = energy x :=
    congrArg (· ^ 2) (PeriodicL2.unweight_norm x.property.1.1 (fun _ => rfl))
  exact (((lowerOperator 3).continuous.comp_continuousOn h.regular).norm.pow 2).congr
    (fun _ _ => (eq _).symm)

/-- The uniform bound from the prescribed force controls the value at
each attained date as well as the prefix integral of the squared slope. -/
def reserve (a : State) (g : ℝ → State) (b H : ℝ) :=
  energy a + ∫ r in b..H, ‖lowerOperator 4 (hilbert3 (g r))‖ ^ 2

theorem Prefix.energy_le (p : Prefix a g b H t u)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc b H)) :
    energy (u t) ≤ reserve a g b H := by
  have h := p.arc.slope_bound p.date.1 (cg.mono (Icc_subset_Icc_right p.date.2))
  rw [p.init] at h
  have nn : 0 ≤ ∫ r in b..t, slopeSize (u r) :=
    intervalIntegral.integral_nonneg p.date.1 fun _ _ => sq_nonneg _
  refine (le_add_of_nonneg_right nn).trans (h.trans (add_le_add_right ?_ _))
  exact intervalIntegral.integral_mono_interval le_rfl p.date.1 p.date.2
    (Eventually.of_forall fun _ => sq_nonneg _)
    ((((lowerOperator 4).continuous.comp_continuousOn cg).norm.pow 2).intervalIntegrable_of_Icc
      (p.date.1.trans p.date.2))

/-- Every nonnegative constant, in particular one, has finite cost
over all attained prefixes. This uses the forced energy balance. -/
theorem constant (a : State) (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc b H))
    (hk : 0 ≤ K) : Budget a g b H (fun _ => K) := by
  have integ (t) (u) (p : Prefix a g b H t u) :
      IntervalIntegrable (rate u (fun _ => K)) volume b t :=
    (((energy_cont p.arc).const_mul K).mul p.arc.slope_cont).intervalIntegrable_of_Icc p.date.1
  refine ⟨fun _ _ => hk, integ, (K * reserve a g b H) * reserve a g b H, ?_⟩
  intro t u p
  let M := reserve a g b H
  have nonneg : 0 ≤ M := (energy_nn _).trans (p.energy_le cg)
  have h := intervalIntegral.integral_mono_on p.date.1 (integ _ _ p)
    ((p.arc.slope_cont.intervalIntegrable_of_Icc p.date.1).const_mul (K*M))
    (fun r hr => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((p.restrict hr).energy_le cg) hk) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul] at h
  have slope := p.arc.slope_budget p.date.1 p.date.2 cg
  rw [p.init] at slope
  exact h.trans (mul_le_mul_of_nonneg_left slope (mul_nonneg hk nonneg))

theorem start (a : State) (g : ℝ → State) (bh : b ≤ H) :
    Prefix a g b H b (fun _ => a) :=
  ⟨⟨le_rfl,bh⟩, rfl, continuousOn_const, by simp⟩

/-- Every attained prefix on a miss admits a strictly later one.
This rules out a vacuous conclusion caused by choosing a last date. -/
theorem Prefix.advance (p : Prefix a g b H s u) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none) :
    ∃ t v, s < t ∧ Prefix a g b H t v := by
  have no : ¬ ∃ v, v s = u s ∧ Arc v (fun r => (g r).val) s H := by
    rintro ⟨v,i,hv⟩
    obtain ⟨w,ini,hw⟩ := p.arc.glue hv p.date.1 p.date.2 i.symm
    exact (forcedEndpoint_eq_none_iff (p.date.1.trans p.date.2)).mp miss
      ⟨w,ini.trans p.init,hw⟩
  obtain ⟨t,ht,v,i,hv,large⟩ := HeatCredit.large_action
    ⟨hb.trans p.date.1,p.date.2⟩ cg no 0
  obtain ⟨w,ii,hw⟩ := p.arc.glue hv p.date.1 ht.1 i.symm
  refine ⟨t,w,ht.1.lt_of_ne ?_,⟨p.date.1.trans ht.1,ht.2.le⟩,ii.trans p.init,hw⟩
  rintro rfl
  simp at large

/-- Small on every subsequent arc, including after choosing a completely
different set of orders and a different list of inputs for each endpoint. -/
theorem Budget.small (B : Budget a g b H U) (p : Prefix a g b H s v)
    {θ α ε : ℝ} (ht : 0 < θ) (ha : 0 < α) (he : 0 < ε) :
    ∃ r w, s ≤ r ∧ Prefix a g b H r w ∧
      ∀ t u, Prefix a g b H t u → r ≤ t →
      ∀ S, Selection S U r t → ∀ I, Current (u t) I α →
      ∀ J, (∀ k ∈ I, θ * ‖(u t).val k‖ ≤ J k) →
        0 < total (u t) I J ∧
        total (u t) I (received u S r t) / total (u t) I J < ε := by
  let C := 6 * Real.sqrt 312 / (θ * α)
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨r,w,sr,pr,late⟩ := B.late p (by positivity : 0 < (ε/C)^2)
  refine ⟨r,w,sr,pr,?_⟩
  intro t u pt rt S sel I large J passed
  have nn : ∀ z ∈ Icc r t, 0 ≤ U z := fun z hz =>
    B.nonneg z ⟨pr.date.1.trans hz.1,hz.2.trans pt.date.2⟩
  obtain ⟨pos,bound⟩ := ratio (pt.arc.restrict pr.date.1 le_rfl) rt ha ht sel nn
    (B.tail_integrable pt pr.date.1 rt) large passed
  refine ⟨pos,bound.trans_lt ?_⟩
  exact (lt_div_iff₀' cp).mp ((Real.sqrt_lt (bill_nn u rt nn) (div_pos he cp).le).mpr
    (late t u pt rt))

end
end APulso.RelayLate
