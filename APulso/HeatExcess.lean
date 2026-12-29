import APulso.PairCarry
import APulso.SparsePartners
import APulso.Continuation
import APulso.ForcedValue

/-! A test for attaining a forced horizon. The partner lists can change
at every date and can be chosen separately for each row. Compare a pair
with its own earlier value before summing the signed differences. -/

namespace APulso.HeatCredit
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot SparsePartners
open Set Finset Filter MeasureTheory
noncomputable section

abbrev Lists := ℝ → Lattice → Finset Lattice

def permitted (U : Lists) (F : Finset Lattice) (s b R : ℝ) : Prop :=
  ∀ t ∈ Icc s b, ∀ p ∈ F, (∑ q ∈ U t p, (length q)⁻¹ ^ 2) ≤ R

/-- Only the current list decides which differences to keep. An earlier
list never changes the value carried by a retained pair. -/
def charge (u : ℝ → State) (s c : ℝ) (F : Finset Lattice) (U : Lists) (t : ℝ) :=
  excess (u t) F (U t) fun p q => c * carried (decay p q) s (pair u p q) t

variable {s b c R ε H K : ℝ} {u g : ℝ → State} {f : ℝ → Coeffs}
  {F : Finset Lattice} {U : Lists} {a : State}

theorem charge_le (hc : 0 ≤ c) (u : ℝ → State) (s : ℝ) (F : Finset Lattice)
    (U : Lists) (t : ℝ) : charge u s c F U t ≤ present u F t :=
  excess_le _ _ _ fun _ _ _ _ => mul_nonneg hc (carried_nonneg
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ _ _)

theorem empty_cont (hu : Arc u f s b) (F : Finset Lattice) (c : ℝ) :
    ContinuousOn (charge u s c F (fun _ _ => ∅)) (Icc s b) := by
  have eq : charge u s c F (fun _ _ => ∅) =
      fun t => max (present u F t - c * earlier u s F t) 0 := by
    funext t
    simp only [charge, excess, Finset.sdiff_empty, present_eq, pair, sum_sub_distrib,
      earlier, ← mul_sum]
  rw [eq]
  exact ((present_cont hu F).sub ((earlier_cont hu F).const_mul c)).sup continuousOn_const

/-- All terms are evaluated on this prefix. The estimate for the earlier
values uses the full square, even for pairs deleted at the present time. -/
theorem integrated (hu : Arc u f s b) (sb : s ≤ b) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (he : 0 < ε) (budget : permitted U F s b R)
    (paid : IntervalIntegrable (charge u s c F U) volume s b) :
    (1 - ε - c/2) * (∫ t in s..b, present u F t) ≤
      (∫ t in s..b, charge u s c F U t) + c * minusOne (u s).val ^ 2 / 4 +
        R / (4*ε) * ∫ t in s..b, slopeSize (u t) := by
  have ip := (present_cont hu F).intervalIntegrable_of_Icc sb (μ := volume)
  have io := (earlier_cont hu F).intervalIntegrable_of_Icc sb (μ := volume)
  have iy := hu.slope_cont.intervalIntegrable_of_Icc sb (μ := volume)
  have le : (∫ t in s..b, (1-ε) * present u F t) ≤
      ∫ t in s..b, charge u s c F U t + c * earlier u s F t + R / (4*ε) * slopeSize (u t) := by
    apply intervalIntegral.integral_mono_on sb (ip.const_mul _)
      ((paid.add (io.const_mul _)).add (iy.const_mul _))
    intro t ht
    have h := cover (u t) he hR (budget t ht)
      (old := fun p q => c * carried (decay p q) s (pair u p q) t)
      (fun p _ q _ => mul_nonneg hc (carried_nonneg (fun _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ _ _))
    simp only [← mul_sum] at h
    exact h
  rw [intervalIntegral.integral_add (paid.add (io.const_mul _)) (iy.const_mul _),
      intervalIntegral.integral_add paid (io.const_mul _)] at le
  simp only [intervalIntegral.integral_const_mul] at le
  linarith only [le, mul_le_mul_of_nonneg_left (earlier_bound hu sb F) hc]

/-- One bound for every finite set and every attained prefix.
The lists may depend on both, and on the whole given prefix. -/
def Budget (a : State) (g : ℝ → State) (s H c R K : ℝ) : Prop :=
  ∀ b ∈ Icc s H, ∀ u : ℝ → State, u s = a → Arc u (fun t => (g t).val) s b →
    ∀ F : Finset Lattice, ∃ U : Lists, permitted U F s b R ∧
      IntervalIntegrable (charge u s c F U) volume s b ∧
      (∫ t in s..b, charge u s c F U t) ≤ K

/-- Choose the empty lists on arrival. In fact every integrable choice
is bounded by the same action. -/
theorem budget_of_arrival (hu : Arc u (fun t => (g t).val) s H) (hs : u s = a)
    (hc : 0 ≤ c) (hR : 0 ≤ R) :
    Budget a g s H c R (∫ t in s..H, wiener (u t).val ^ 2) := by
  intro b hb v init hv F
  have same := hv.unique (hu.restrict le_rfl hb.2) (init.trans hs.symm)
  have int := (empty_cont hv F c).intervalIntegrable_of_Icc hb.1 (μ := volume)
  refine ⟨fun _ _ => ∅, fun t _ p _ => by simpa using hR, int, ?_⟩
  have cw := (path_masses hu.regular (fun x _ => (u x).property.1.1)
    (fun _ _ _ => rfl)).2.1.pow 2
  apply le_trans _ (intervalIntegral.integral_mono_interval le_rfl hb.1 hb.2
    (ae_of_all _ (fun _ => sq_nonneg _)) (cw.intervalIntegrable_of_Icc (hb.1.trans hb.2)))
  apply intervalIntegral.integral_mono_on hb.1 int
    ((cw.mono (Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc hb.1)
  intro t ht
  exact (charge_le hc v s F _ t).trans ((present_le v F t).trans (by simp only [same ht, Pi.pow_apply, le_refl]))

/-- The bound uses only the initial inverse mass, the data controlling
the integrated squared slope and the budget on the finite comparisons. -/
theorem Budget.action (h : Budget a g s H c R K)
    (hs : s ∈ Icc 0 H) (hg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (hc : 0 ≤ c) (hR : 0 ≤ R) (he : 0 < ε)
    (hb : b ∈ Icc s H) (init : u s = a) (hu : Arc u (fun t => (g t).val) s b) :
    (1 - ε - c/2) * (∫ t in s..b, wiener (u t).val ^ 2) ≤
      K + c * minusOne a.val ^ 2 / 4 + R / (4*ε) *
        (energy a + ∫ t in s..H, ‖lowerOperator 4 (hilbert3 (g t))‖ ^ 2) := by
  have slope := hu.slope_budget hb.1 hb.2
    ((Primitive.continuous3 hg).mono (Icc_subset_Icc_left hs.1))
  rw [init] at slope
  apply le_of_tendsto ((present_limit hu hb.1).const_mul (1 - ε - c/2))
  refine Eventually.of_forall fun F => ?_
  obtain ⟨U, allow, int, bound⟩ := h b hb u init hu F
  have le := integrated hu hb.1 hc hR he allow int
  rw [init] at le
  exact le.trans (add_le_add (add_le_add_left bound _)
    (mul_le_mul_of_nonneg_left slope (by positivity)))

/-- Constant one tests arrival. A global coast from there is a separate question. -/
theorem reached_iff (hs : s ∈ Icc 0 H)
    (hg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) (a : State)
    (hc : 0 ≤ c) (lt : c < 2) (hR : 0 ≤ R) :
    0 < forcedValue g s H (fun _ => 1) a ↔ ∃ K, Budget a g s H c R K := by
  rw [forcedValue_pos_iff hs.2]
  constructor
  · rintro ⟨v, init, hv⟩
    exact ⟨_, budget_of_arrival hv init hc hR⟩
  rintro ⟨K, h⟩
  let ε := (2 - c) / 4
  have he : 0 < ε := by unfold ε; linarith only [lt]
  have den : 0 < 1 - ε - c/2 := by unfold ε; linarith only [lt]
  let B := K + c * minusOne a.val ^ 2 / 4 + R / (4*ε) *
    (energy a + ∫ t in s..H, ‖lowerOperator 4 (hilbert3 (g t))‖ ^ 2)
  apply forced_of_discount hs hg a (Real.exp_pos (-(B / (1 - ε - c/2))))
  intro b hb u init hu
  rw [arcWeight, Real.exp_le_exp, neg_le_neg_iff]
  exact (le_div_iff₀' den).mpr (h.action hs hg hc hR he hb init hu)

/-- A single finite set defeats every choice of at most L decay rates
per source at each date. No prefix reaching H is used. -/
theorem costly_of_miss (hs : s ∈ Icc 0 H)
    (hg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (miss : ¬ ∃ u, u s = a ∧ Arc u (fun t => (g t).val) s H)
    (hc : 0 ≤ c) (lt : c < 2) (L : ℕ) (K : ℝ) :
    ∃ b ∈ Ico s H, ∃ u : ℝ → State, u s = a ∧ Arc u (fun t => (g t).val) s b ∧
      ∃ F : Finset Lattice, ∀ U : Lists,
        (∀ t ∈ Icc s b, ∀ p ∈ F, ∃ rates : Finset ℝ, rates.card ≤ L ∧
          ∀ q ∈ U t p, length p ^ 2 + length q ^ 2 ∈ rates) →
        IntervalIntegrable (charge u s c F U) volume s b →
        K < (∫ t in s..b, charge u s c F U t) := by
  have budget : ¬ Budget a g s H c (18*L) K := by
    intro h
    apply miss
    rw [← forcedValue_pos_iff hs.2, reached_iff hs hg a hc lt (show (0:ℝ) ≤ 18*L by positivity)]
    exact ⟨K, h⟩
  unfold Budget at budget
  push Not at budget
  obtain ⟨b, hb, u, init, hu, F, expensive⟩ := budget
  have before : b < H := hb.2.lt_of_ne (fun h => miss ⟨u,init,h ▸ hu⟩)
  refine ⟨b, ⟨hb.1,before⟩, u, init, hu, F, fun U lists => expensive U ?_⟩
  intro t ht p hp
  obtain ⟨rates, size, chosen⟩ := lists t ht p hp
  exact (rate_budget p (U t p) rates chosen).trans (by gcongr)

end
end APulso.HeatCredit
