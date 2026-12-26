import APulso.Budget
import APulso.Response

/-! A continuation has the same stability constant as immediate switch-off.
A zero extension at failure is useful for estimates. The public answer
continues to distinguish failure from an attained zero. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Toromi.Sobolev Set MeasureTheory
noncomputable section

/-- Terminal questions with the same range and stability constant as switch-off. -/
structure StableTest (φ : State → ℝ) : Prop where
  range : ∀ a, φ a ∈ Icc (0:ℝ) 1
  lip : ∀ a b : State, |φ a - φ b| ≤ 3 * minusOne (a.val - b.val)

open scoped Classical in
/-- The discounted terminal test on a coast. Zero at a missing endpoint
is an extension for estimates. -/
def coastValue (t : ℝ) (φ : State → ℝ) (a : State) : ℝ :=
  if t ∈ (flowPrefix a).attained then
    Real.exp (-flowAction a t) * φ (PeriodicIVP.flow.value a t)
  else 0

theorem coastValue_of_live (φ : State → ℝ) {a : State} {t : ℝ}
    (live : t ∈ (flowPrefix a).attained) :
    coastValue t φ a = Real.exp (-flowAction a t) * φ (PeriodicIVP.flow.value a t) := by
  rw [coastValue, if_pos live]

theorem coastValue_of_dead (φ : State → ℝ) {a : State} {t : ℝ}
    (dead : t ∉ (flowPrefix a).attained) : coastValue t φ a = 0 := by
  rw [coastValue, if_neg dead]

/-- Discounted switch-off value after a finite program, extended by zero
when a requested coast cannot be taken. -/
def payoff : List Instruction → State → ℝ
  | [], a => observable a
  | .kick d :: cs, a => payoff cs (addKick a d)
  | .coast t :: cs, a => coastValue t (payoff cs) a

@[simp] theorem payoff_kick (cs : List Instruction) (a d : State) :
    payoff (.kick d :: cs) a = payoff cs (addKick a d) := by rw [payoff]

theorem payoff_coast_of_live (cs : List Instruction) (a : State) {t : ℝ}
    (live : t ∈ (flowPrefix a).attained) :
    payoff (.coast t :: cs) a =
      Real.exp (-flowAction a t) * payoff cs (PeriodicIVP.flow.value a t) := by
  rw [payoff, coastValue_of_live _ live]

theorem payoff_coast_of_dead (cs : List Instruction) (a : State) {t : ℝ}
    (dead : t ∉ (flowPrefix a).attained) : payoff (.coast t :: cs) a = 0 := by
  rw [payoff, coastValue_of_dead _ dead]

theorem discount_le_one {a : State} {t : ℝ} (live : t ∈ (flowPrefix a).attained) :
    Real.exp (-flowAction a t) ≤ 1 := by
  have h := (flowPrefix a).mono (flowPrefix a).zero_mem live live.1
  rw [(flowPrefix a).action_zero] at h
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)

variable {φ : State → ℝ}

theorem StableTest.coast_range (test : StableTest φ) (t : ℝ) (a : State) :
    coastValue t φ a ∈ Icc (0:ℝ) 1 := by
  by_cases live : t ∈ (flowPrefix a).attained
  · rw [coastValue_of_live _ live]
    obtain ⟨lo,hi⟩ := test.range (PeriodicIVP.flow.value a t)
    exact ⟨mul_nonneg (Real.exp_pos _).le lo,
      (mul_le_of_le_one_right (Real.exp_pos _).le hi).trans (discount_le_one live)⟩
  rw [coastValue_of_dead _ live]
  exact ⟨le_rfl, zero_le_one⟩

/-- Stop at an attained horizon and assign any terminal value below the
available weight. Only the weights through the horizon enter comparison. -/
private def closeAt (Q : LifetimeWeight) {H z : ℝ} (hH : 0 ≤ H)
    (lo : 0 ≤ z) (hi : z ≤ 1) (hz : ∀ t ∈ Icc 0 H, z ≤ Q.weight t) :
    LifetimeWeight where
  live t := 0 ≤ t
  weight t := if t ≤ H then Q.weight t else z
  terminal := z
  nonneg := lo
  le_one := hi
  lower t ht := by
    split
    · exact hz t ⟨ht, by assumption⟩
    · exact le_rfl
  approximate ε hε := by
    refine ⟨H + 1, by linarith, by linarith, ?_⟩
    rw [if_neg (by linarith : ¬ H + 1 ≤ H)]
    linarith
  global_of_pos _ _ ht := ht
  live_prefix hs _ _ := hs

/-- Through H use the native weights. At an unattained H the native
terminal is already zero. -/
private theorem coast_weight (test : StableTest φ) (a : State) {H : ℝ} (hH : 0 ≤ H) :
    ∃ W : LifetimeWeight, W.terminal = coastValue H φ a ∧
      ∀ t ∈ Icc 0 H, W.live t →
        t ∈ (flowPrefix a).attained ∧ W.weight t = Real.exp (-flowAction a t) := by
  by_cases live : H ∈ (flowPrefix a).attained
  · have upper (t : ℝ) (ht : t ∈ Icc 0 H) : coastValue H φ a ≤ (exactWeight a).weight t := by
      rw [coastValue_of_live _ live]
      have lt := (exactWeight a).live_prefix ht.1 ht.2 live
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (test.range _).2).trans
        (Real.exp_le_exp.mpr (neg_le_neg ((flowPrefix a).mono lt live ht.2)))
    obtain ⟨lo,hi⟩ := test.coast_range H a
    refine ⟨closeAt (exactWeight a) hH lo hi upper,
      rfl, fun t ht _ => ⟨(exactWeight a).live_prefix ht.1 ht.2 live, ?_⟩⟩
    simp [closeAt, ht.2, exactWeight]
  · refine ⟨exactWeight a, ?_, fun _ _ ht => ⟨ht, rfl⟩⟩
    rw [coastValue_of_dead _ live]
    exact le_antisymm (le_of_not_gt (fun h => live ((exactWeight a).global_of_pos h H hH)))
      (exactWeight a).nonneg

/-- Compare a coast with a reference path for any stable terminal test.
Only the reference must be supplied through the horizon. -/
theorem StableTest.coast_residual (test : StableTest φ)
    (a : State) (v : ℝ → State) (ρ : ℝ → Coeffs) (r : ℝ → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (cv : ContinuousOn (fun t => hilbert3 (v t)) (Icc 0 H))
    (cr : ContinuousOn r (Icc 0 H)) (rn : ∀ t ∈ Icc 0 H, 0 ≤ r t)
    (dv : ∀ t ∈ Ico 0 H, ∀ k, HasDerivWithinAt (fun s => (v s).val k)
      (vectorField 1 (v t).val k + ρ t k) (Ici t) t)
    (price : ∀ t ∈ Ico 0 H, ∀ S : Finset Lattice, (∑ k ∈ S, negativeRow (ρ t) k) ≤ r t) :
    let p := pathWeight (fun t => wiener (v t).val)
    |coastValue H φ a - p H * φ (v H)| ≤
      3*minusOne (a.val-(v 0).val) + 3*∫ t in 0..H, p t*r t := by
  intro p
  obtain ⟨W, last, pre⟩ := coast_weight test a hH
  have cA := (path_masses cv (fun t _ => (v t).property.1.1) (fun _ _ _ => rfl)).2.1
  have mono := pathWeight_antitone cA
  have cp := (pathWeight_regular hH cA).1
  have nn (t : ℝ) (ht : t ∈ Icc 0 H) := mul_nonneg (pathWeight_pos (fun s => wiener (v s).val) t).le (rn t ht)
  have int0 := intervalIntegral.integral_nonneg (μ := volume) hH nn
  rw [← last]
  apply finite_comparison W (trajectoryDistance a v) p hH
  · simp only [trajectoryDistance, PeriodicIVP.flow.initial]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) int0)
  · exact fun _ _ => minusOne_nonneg _
  · exact (test.range _).1
  · exact (test.range _).2
  · exact (pathWeight_pos _ _).le
  · simpa only [pathWeight_zero] using mono (left_mem_Icc.mpr hH) (right_mem_Icc.mpr hH) hH
  · exact mono
  · intro t ht hw
    exact (difference_masses (PeriodicIVP.flow.continuous3 a t ht.1 (pre t ht hw).1.2)
      (cv.mono (Icc_subset_Icc_right ht.2))).1
  · intro T ht hw stop
    obtain ⟨live, wt⟩ := pre T ht hw
    rw [wt]
    have subI : Icc 0 T ⊆ Icc 0 H := Icc_subset_Icc_right ht.2
    have subR : Ico 0 T ⊆ Ico 0 H := fun j hj => ⟨hj.1,hj.2.trans_le ht.2⟩
    have h := trajectory_stopped a v ρ r ht.1 live.2 (cv.mono subI) (cr.mono subI)
      (fun t h => dv t (subR h)) (fun t h => price t (subR h)) stop
    have hi : (∫ t in 0..T, p t*r t) ≤ ∫ t in 0..H, p t*r t := by
      have add := intervalIntegral.integral_add_adjacent_intervals
        (((cp.mul cr).mono subI).intervalIntegrable_of_Icc (μ := volume) ht.1)
        (((cp.mul cr).mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
      exact add ▸ le_add_of_nonneg_right (intervalIntegral.integral_nonneg (μ := volume) ht.2
        (fun t h => nn t ⟨ht.1.trans h.1,h.2⟩))
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 3)))
  · intro hw
    obtain ⟨live, wt⟩ := pre H ⟨hH,le_rfl⟩ hw
    rw [last, coastValue_of_live _ live, wt]
    exact terminal_product_bound (pathWeight_pos _ _).le (test.range _).1
      (test.range _).2 (test.lip _ _)

private theorem compare_live (test : StableTest φ) (a b : State)
    {t : ℝ} (live : t ∈ (flowPrefix b).attained) :
    |coastValue t φ a - coastValue t φ b| ≤ 3 * minusOne (a.val - b.val) := by
  have h := test.coast_residual a (PeriodicIVP.flow.value b) (fun _ _ => 0) (fun _ => 0)
    live.1 (PeriodicIVP.flow.continuous3 b t live.1 live.2) continuousOn_const
    (fun _ _ => le_rfl) (by
      intro s hs k
      simpa only [add_zero] using OpeningWeight.coefficient_right PeriodicIVP.flow b k hs.1
        (fun n hn => hs.2.trans (live.2 n hn)))
    (fun _ _ _ => by simp [negativeRow])
  rw [coastValue_of_live _ live]
  simpa only [pathWeight,flowAction,flowDensity,mul_zero,intervalIntegral.integral_zero,add_zero,
    PeriodicIVP.flow.initial] using h

/-- The same stability constant works even when a coast fails. -/
theorem StableTest.coast (test : StableTest φ) (t : ℝ) : StableTest (coastValue t φ) := by
  refine ⟨test.coast_range t, fun a b => ?_⟩
  by_cases hb : t ∈ (flowPrefix b).attained
  · exact compare_live test a b hb
  by_cases ha : t ∈ (flowPrefix a).attained
  · have e : minusOne (a.val - b.val) = minusOne (b.val - a.val) := by
      apply tsum_congr
      intro k
      simp only [negativeRow, Pi.sub_apply, norm_sub_rev (a.val k) (b.val k)]
    rw [abs_sub_comm, e]
    exact compare_live test b a ha
  rw [coastValue_of_dead _ ha, coastValue_of_dead _ hb, sub_self, abs_zero]
  exact mul_nonneg (by norm_num) (minusOne_nonneg _)

theorem StableTest.kick (test : StableTest φ) (d : State) :
    StableTest (fun a => φ (addKick a d)) := by
  refine ⟨fun a => test.range _, fun a b => ?_⟩
  simpa only [addKick,add_sub_add_right_eq_sub] using test.lip (addKick a d) (addKick b d)

theorem stable_one : StableTest (fun _ => 1) :=
  ⟨fun _ => ⟨zero_le_one,le_rfl⟩, fun a b => by
    rw [sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (minusOne_nonneg _)⟩

theorem stable_observable : StableTest observable :=
  ⟨fun _ => ⟨G_nonneg _, G_le_one _⟩, observable_lipschitz⟩

theorem stable_payoff (tail : List Instruction) : StableTest (payoff tail) := by
  induction tail with
  | nil => exact stable_observable
  | cons c cs ih =>
    cases c with
    | kick d => exact ih.kick d
    | coast t => exact ih.coast t

theorem payoff_mem (cs : List Instruction) (a : State) : payoff cs a ∈ Icc (0:ℝ) 1 :=
  (stable_payoff cs).range a

theorem payoff_nonneg (cs : List Instruction) (a : State) : 0 ≤ payoff cs a :=
  (payoff_mem cs a).1

theorem payoff_le_one (cs : List Instruction) (a : State) : payoff cs a ≤ 1 :=
  (payoff_mem cs a).2

/-- One common continuation, however long, has the original constant three. -/
theorem payoff_lipschitz (cs : List Instruction) (a b : State) :
    |payoff cs a - payoff cs b| ≤ 3 * minusOne (a.val - b.val) :=
  (stable_payoff cs).lip a b

/-- Toromi's residual comparison with an arbitrary common program appended. -/
theorem payoff_residual (cs : List Instruction) (a : State) (v : ℝ → State)
    (ρ : ℝ → Coeffs) (r : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (cv : ContinuousOn (fun t => hilbert3 (v t)) (Icc 0 H))
    (cr : ContinuousOn r (Icc 0 H)) (rn : ∀ t ∈ Icc 0 H, 0 ≤ r t)
    (dv : ∀ t ∈ Ico 0 H, ∀ k, HasDerivWithinAt (fun s => (v s).val k)
      (vectorField 1 (v t).val k + ρ t k) (Ici t) t)
    (price : ∀ t ∈ Ico 0 H, ∀ S : Finset Lattice, (∑ k ∈ S, negativeRow (ρ t) k) ≤ r t) :
    let p := pathWeight (fun t => wiener (v t).val)
    |payoff (.coast H :: cs) a - p H * payoff cs (v H)| ≤
      3*minusOne (a.val-(v 0).val) + 3*∫ t in 0..H, p t*r t :=
  (stable_payoff cs).coast_residual a v ρ r hH cv cr rn dv price

end
end APulso
