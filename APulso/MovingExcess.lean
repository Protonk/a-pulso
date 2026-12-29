import APulso.HeatExcess

/-! Omissions that cost less than a fixed fraction of the action. The
application uses a square-root bound for the positive excess omitted,
even in examples where the omitted current mass alone is large. -/

namespace APulso.HeatCredit
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Finset Filter MeasureTheory
noncomputable section

variable {u g : ℝ → State} {f : ℝ → Coeffs} {s b H c : ℝ}
  {U : Lists} {F : Finset Lattice} {a : State}

/-- Sum just the positive differences on the deleted pairs. This uses
one copy of the old product, even when the test subtracts more. -/
def lost (u : ℝ → State) (s : ℝ) (F : Finset Lattice) (U : Lists) (t : ℝ) :=
  ∑ p ∈ F, ∑ q ∈ F ∩ U t p,
    max (pair u p q t - carried (decay p q) s (pair u p q) t) 0

theorem account (hc : 1 ≤ c) (u : ℝ → State) (s : ℝ)
    (F : Finset Lattice) (U : Lists) (t : ℝ) :
    present u F t ≤ charge u s c F U t + lost u s F U t + c * earlier u s F t := by
  let d (p q : Lattice) := pair u p q t - c * carried (decay p q) s (pair u p q) t
  rw [← sub_le_iff_le_add, present_eq, earlier, mul_sum, ← sum_sub_distrib]
  have split (p : Lattice) :
      (∑ q ∈ F, pair u p q t) - c * (∑ q ∈ F, carried (decay p q) s (pair u p q) t) =
        (∑ q ∈ F \ U t p, d p q) + ∑ q ∈ F ∩ U t p, d p q := by
    rw [mul_sum, ← sum_sub_distrib, add_comm, sum_inter_add_sum_sdiff]
  simp_rw [split, sum_add_distrib]
  apply add_le_add (le_max_left _ _)
  refine sum_le_sum fun p _ => sum_le_sum fun q _ => le_trans ?_ (le_max_left _ _)
  exact sub_le_sub_left (le_mul_of_one_le_left
    (carried_nonneg (x := pair u p q) (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ _ _) hc) _

/-- Bound the sum of positive differences on the omitted pairs by any
integrable majorant. No regularity of the lists themselves is needed. -/
theorem moving_bound (hu : Arc u f s b) (sb : s ≤ b) (hc : 1 ≤ c)
    (cost : IntervalIntegrable (charge u s c F U) volume s b)
    {D : ℝ → ℝ} (iD : IntervalIntegrable D volume s b)
    (cap : ∀ t ∈ Icc s b, lost u s F U t ≤ D t) :
    (1 - c/2) * (∫ t in s..b, present u F t) ≤
      (∫ t in s..b, charge u s c F U t) + (∫ t in s..b, D t) +
        c * minusOne (u s).val ^ 2 / 4 := by
  have ip := (present_cont hu F).intervalIntegrable_of_Icc sb (μ := volume)
  have io := (earlier_cont hu F).intervalIntegrable_of_Icc sb (μ := volume)
  have le : (∫ t in s..b, present u F t) ≤
      ∫ t in s..b, charge u s c F U t + D t + c * earlier u s F t := by
    apply intervalIntegral.integral_mono_on sb ip ((cost.add iD).add (io.const_mul c))
    intro t ht
    exact (account hc u s F U t).trans (by gcongr; exact cap t ht)
  rw [intervalIntegral.integral_add (cost.add iD) (io.const_mul c),
      intervalIntegral.integral_add cost iD, intervalIntegral.integral_const_mul] at le
  linarith only [le, mul_le_mul_of_nonneg_left (earlier_bound hu sb F) (zero_le_one.trans hc)]

/-- A single finite set works against all lists with square-root losses.
Take the finite approximation on this attained prefix alone. -/
theorem one_set (hu : Arc u f s b) (sb : s ≤ b) (hc : 1 ≤ c) (lt : c < 2)
    (C : ℝ) {η : ℝ} (pos : 0 < η) :
    let I := ∫ t in s..b, wiener (u t).val ^ 2
    ∃ F : Finset Lattice, ∀ (U : Lists) (D : ℝ → ℝ),
      IntervalIntegrable (charge u s c F U) volume s b →
      IntervalIntegrable D volume s b →
      (∀ t ∈ Icc s b, lost u s F U t ≤ D t) →
      (∫ t in s..b, D t) ≤ C * (1 + Real.sqrt I) →
      (1-c/2) * I < (∫ t in s..b, charge u s c F U t) + C * (1 + Real.sqrt I) +
        c * minusOne (u s).val ^ 2 / 4 + η := by
  intro I
  have gap : 0 < 1 - c/2 := by linarith only [lt]
  have enough : ∀ᶠ F : Finset Lattice in atTop,
      I - η/(1-c/2) < ∫ t in s..b, present u F t :=
    (present_limit hu sb).eventually (lt_mem_nhds (sub_lt_self I (div_pos pos gap)))
  obtain ⟨F,hF⟩ := enough.exists
  refine ⟨F, fun U D cost iD cap bound => ?_⟩
  have e := moving_bound hu sb hc cost iD cap
  have close := (lt_div_iff₀' gap).mp (sub_lt_comm.mp hF)
  linarith only [close, e, bound]

/-- A missed horizon supplies prefixes of arbitrarily large action,
including when the motion stops strictly before H. -/
theorem large_action (hs : s ∈ Icc 0 H)
    (hg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (miss : ¬ ∃ u, u s = a ∧ Arc u (fun t => (g t).val) s H) (K : ℝ) :
    ∃ b ∈ Ico s H, ∃ u : ℝ → State, u s = a ∧ Arc u (fun t => (g t).val) s b ∧
      K < ∫ t in s..b, wiener (u t).val ^ 2 := by
  by_contra! cap
  apply miss
  apply forced_of_discount hs hg a (Real.exp_pos (-K))
  intro b hb v init hv
  have lt := hb.2.lt_of_ne (fun e => miss ⟨v,init,e ▸ hv⟩)
  rw [arcWeight, Real.exp_le_exp, neg_le_neg_iff]
  exact cap b ⟨hb.1,lt⟩ v init hv

/-- After any deletions satisfying the integral hypothesis, one finite
set retains more than any prescribed budget. The geometry establishing
a common C for particular deletions is a separate step. -/
theorem moving_cost (hs : s ∈ Icc 0 H)
    (hg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (miss : ¬ ∃ u, u s = a ∧ Arc u (fun t => (g t).val) s H)
    (hc : 1 ≤ c) (lt : c < 2) (K C : ℝ) :
    ∃ b ∈ Ico s H, ∃ u : ℝ → State, u s = a ∧ Arc u (fun t => (g t).val) s b ∧
      ∃ F : Finset Lattice, ∀ (U : Lists) (D : ℝ → ℝ),
        IntervalIntegrable (charge u s c F U) volume s b →
        IntervalIntegrable D volume s b →
        (∀ t ∈ Icc s b, lost u s F U t ≤ D t) →
        (∫ t in s..b, D t) ≤ C * (1 + Real.sqrt (∫ t in s..b, wiener (u t).val ^ 2)) →
        K < (∫ t in s..b, charge u s c F U t) := by
  let δ := 1 - c/2
  have pos : 0 < δ := by unfold δ; linarith only [lt]
  let A := K + C + c * minusOne a.val ^ 2 / 4 + 1
  obtain ⟨b,hb,v,init,hv,large⟩ := large_action hs hg miss ((2*δ*A+C^2)/δ^2)
  obtain ⟨F,all⟩ := one_set hv hb.1 hc lt C zero_lt_one
  refine ⟨b,hb,v,init,hv,F, fun U D cost iD cap bound => ?_⟩
  let I := ∫ t in s..b, wiener (v t).val ^ 2
  have nn : 0 ≤ I := intervalIntegral.integral_nonneg hb.1 fun _ _ => sq_nonneg _
  have small : A + C * Real.sqrt I < δ * I := by
    apply lt_of_mul_lt_mul_left _ pos.le
    have sq := sq_nonneg (δ * Real.sqrt I - C)
    rw [sub_sq, mul_pow, Real.sq_sqrt nn] at sq
    linarith only [sq, (div_lt_iff₀ (sq_pos_of_pos pos)).mp large]
  have e := all U D cost iD cap bound
  rw [init] at e
  unfold A δ I at small
  linarith only [e,small]

end
end APulso.HeatCredit
