import APulso.AcrossCut

/-! Keep the numerical replies at an old cut, with no right to refine
them later. A second coast can fit both records and spend arbitrarily
little action. The two coast lengths need not agree. -/

namespace APulso.FrozenReplies
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Real Set Filter
open scoped Topology
noncomputable section

/-- Only the discounted numerical reply is recorded, including the
zero extension for a missing endpoint. -/
structure Record (n : ℕ) where
  ask : Fin n → List Instruction
  reply : Fin n → ℝ
  tol : Fin n → ℝ

variable {n m : ℕ}

/-- The observed replies lie strictly within the allowed tolerances. -/
def Record.Fits (r : Record n) (u : State) (A : ℝ) : Prop :=
  ∀ i, |exp (-A) * payoff (r.ask i) u - r.reply i| < r.tol i

private theorem early (u : State) :
    Tendsto (flowAction u) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun t => minusOne ((PeriodicIVP.flow.value u t).val - u.val))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨h,live,pos⟩ := ((Brocot.early_attained u).and self_mem_nhdsWithin).exists
  have sub : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 h] 0 := nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT pos)
  have hv := PeriodicIVP.flow.continuous3 u h live.1 live.2
  have cw := (path_masses hv (fun t _ => (PeriodicIVP.flow.value u t).property.1.1)
    (fun _ _ _ => rfl)).2.1
  have ht := left_mem_Icc.mpr live.1
  constructor
  · have weight := (pathWeight_regular live.1 cw).1
    have cont : ContinuousOn (flowAction u) (Icc 0 h) := by
      apply (weight.log (fun t _ => (pathWeight_pos _ t).ne')).neg.congr
      intro t _
      simp [flowAction, flowDensity, pathWeight]
    have l := (cont 0 ht).tendsto.mono_left sub
    rwa [show flowAction u 0 = 0 from (flowPrefix u).action_zero] at l
  · have c := (path_masses (hv.sub (continuousOn_const (c := hilbert3 u)))
      (w := fun t => (PeriodicIVP.flow.value u t).val - u.val)
      (fun t _ => by simp [Pi.sub_apply, (PeriodicIVP.flow.value u t).property.1.1,
        u.property.1.1]) (fun t _ k => by
          change length k ^ 3 • (PeriodicIVP.flow.value u t).val k -
            length k ^ 3 • u.val k = length k ^ 3 • ((PeriodicIVP.flow.value u t).val k - u.val k)
          rw [smul_sub])).1
    have l := (c 0 ht).tendsto.mono_left sub
    simpa only [PeriodicIVP.flow.initial, sub_self, minusOne, negativeRow, Pi.zero_apply,
      norm_zero, mul_zero, tsum_zero] using l

/-- A short coast preserves the numerical transcript at its other end. -/
theorem Record.persist {r : Record n} {u : State} {A : ℝ} (ok : r.Fits u A) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), r.Fits (PeriodicIVP.flow.value u t) (A + flowAction u t) := by
  obtain ⟨ha,hx⟩ := early u
  apply eventually_all.mpr
  intro i
  have ans : Tendsto (fun t => payoff (r.ask i) (PeriodicIVP.flow.value u t))
      (𝓝[>] (0:ℝ)) (𝓝 (payoff (r.ask i) u)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun _ => payoff_lipschitz _ _ _) ?_
    simpa only [mul_zero] using hx.const_mul 3
  have price := (ha.const_add A).neg.rexp
  rw [add_zero] at price
  exact ((price.mul ans).sub_const (r.reply i)).abs.eventually_lt_const (ok i)


/-- Both records fit the same cut. Move its past action to a single
high shear and choose the new delay after both lists are fixed. -/
theorem short_coast {r : Record n} {w : Record m} {u : State} {A : ℝ}
    (ha : 0 < A) (first : r.Fits u A) (second : w.Fits u A)
    {δ : ℝ} (small : 0 < δ) :
    ∃ v : State, v.val ≠ 0 ∧ r.Fits v 0 ∧
      ∃ h ∈ Ioo (0:ℝ) δ, h ∈ (flowPrefix v).attained ∧ flowAction v h < δ ∧
        w.Fits (PeriodicIVP.flow.value v h) (flowAction v h) := by
  let a := Real.sqrt (2*A)
  have eq : -a^2/2 = -A := by
    unfold a
    rw [Real.sq_sqrt (by positivity)]
    ring
  have keep {k : ℕ} (b : Record k) (fits : b.Fits u A) :
      ∀ᶠ j : ℕ in atTop, b.Fits (addKick u (Shear.wave (Nat.succ_pos j) a)) 0 := by
    simp only [Record.Fits, neg_zero, exp_zero, one_mul]
    apply Shear.same_replies
    rw [eq]
    exact fits
  have falls : exp (-a^2/2) * payoff [] u < 1 := by
    rw [eq]
    exact (mul_le_of_le_one_right (exp_pos _).le (payoff_le_one _ _)).trans_lt
      (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  obtain ⟨j,old,new,lt⟩ := ((keep r first).and ((keep w second).and
    ((Shear.across_cut u a []).eventually_lt_const falls))).exists
  let v := addKick u (Shear.wave (Nat.succ_pos j) a)
  have ne : v.val ≠ 0 := by
    intro zero
    exact lt.ne (observable_at_zero v zero)
  have now : w.Fits v 0 := new
  obtain ⟨h,atH,live,cost,fit⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 δ from Ioo_mem_nhdsGT small).and
    ((Brocot.early_attained v).and (((early v).1.eventually_lt_const small).and
      (Record.persist now)))).exists
  exact ⟨v,ne,old,h,atH,live,cost,by simpa only [zero_add] using fit⟩

/-- For every sufficiently short actual delay, the alternative is
available for every subsequent finite transcript with strict slack.
Only the original answers need to be frozen before the delay. -/
theorem frozen {r : Record n} {u : State} {A : ℝ} (ha : 0 < A) (old : r.Fits u A) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ (flowPrefix u).attained ∧
      ∀ k (w : Record k), w.Fits (PeriodicIVP.flow.value u t) (A + flowAction u t) →
      ∀ δ : ℝ, 0 < δ →
      ∃ v : State, v.val ≠ 0 ∧ r.Fits v 0 ∧
        ∃ h ∈ Ioo (0:ℝ) δ, h ∈ (flowPrefix v).attained ∧ flowAction v h < δ ∧
          w.Fits (PeriodicIVP.flow.value v h) (flowAction v h) := by
  filter_upwards [Brocot.early_attained u, Record.persist old] with t live ok
  have nn : 0 ≤ flowAction u t :=
    (flowPrefix u).action_zero.ge.trans ((flowPrefix u).mono (flowPrefix u).zero_mem live live.1)
  exact ⟨live, fun _ _ fits _ hδ => short_coast (add_pos_of_pos_of_nonneg ha nn) ok fits hδ⟩

end
end APulso.FrozenReplies
