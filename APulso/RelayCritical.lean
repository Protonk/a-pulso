import APulso.RelayAbsorb
import APulso.RelayRejected
import APulso.RelayFirst
import APulso.RelayInterval

/-! The adjustable form of (50), obtained from actual forced motion
and the two integral bounds for omitted rows in (48). The restart
date can be any attained date, including the one chosen for (64). -/

namespace APulso.RelayCritical
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

open RelayRoots RelaySurplus RelayLate RelayFirst RelayMarks RelayAbsorb
open SupplyConvolution
open Brocot (slopeSize)

variable {a : State} {u v g : ℝ → State} {b s t H β θ η M : ℝ} {d : ℕ}

/-- The two integral bounds needed from (48). -/
def Omitted (a : State) (g : ℝ → State) (s H θ η M : ℝ) (d : ℕ) : Prop :=
  ∃ R : ℝ, ∀ t u, Prefix a g s H t u →
    (∫ r in s..t, Zout (u r) (marked u s θ η M d r)) ≤ R ∧
    (∫ r in s..t, rest (u r) (marked u s θ η M d r) ^ 2) ≤ R

theorem depth_one (a : State) (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s H))
    (hθ : θ < 1) (hM : 0 ≤ M) (hη : 0 < η) : Omitted a g s H θ η M 1 := by
  obtain ⟨R,cap⟩ := RelayFirst.uniform a cg hθ hM hη
  refine ⟨R, fun t u p => ?_⟩
  have h := cap t u p s (left_mem_Icc.mpr p.date.1)
  have iz := RelayCost.Zout_integrable p.arc p.date.1 hM θ η 1
  have iy := RelayCost.rest_integrable p.arc p.date.1 hM θ η 1
  rw [intervalIntegral.integral_add iz iy] at h
  have lo : 0 ≤ ∑' k, length k * SupplyBound.missing (u s) (marked u s θ η M 1 s) k ^ 2 :=
    tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  exact ⟨(le_add_of_nonneg_right (intervalIntegral.integral_nonneg p.date.1
      fun _ _ => sq_nonneg _)).trans ((le_add_of_nonneg_left lo).trans h),
    (le_add_of_nonneg_left (intervalIntegral.integral_nonneg p.date.1
      fun _ _ => Zout_nn ..)).trans ((le_add_of_nonneg_left lo).trans h)⟩

def cost (u g : ℝ → State) (s θ η M : ℝ) (d : ℕ) (β r : ℝ) :=
  2 * (critical u s θ η M d β r + charge ((1-β)/10) M (2/η * Real.sqrt 312)
    (Zout (u r) (marked u s θ η M d r)) (rest (u r) (marked u s θ η M d r) ^ 2)
    (energy (u r) * slopeSize (u r)) (energy (g r)))

theorem cost_nn (u g : ℝ → State) (s θ η M : ℝ) (d : ℕ) (hb : β < 1) (t : ℝ) :
    0 ≤ cost u g s θ η M d β t := by
  refine mul_nonneg (by norm_num) (add_nonneg ?_
    (charge_nn (div_pos (sub_pos.mpr hb) (by norm_num)) _ _ (Zout_nn ..)
      (sq_nonneg _) (mul_nonneg (energy_nn _) (sq_nonneg _)) (energy_nn _)))
  exact div_nonneg (le_max_right ..) (add_nonneg zero_le_one (X_nn _))

theorem point (u g : ℝ → State) (s θ : ℝ) (hη : 0 < η) (hM : 0 ≤ M)
    (d : ℕ) (hb : β < 1) (t : ℝ) :
    2 * ((∑' k, SupplyRoots.production (u t) k) + RelayBalanceX.work (u t) (g t) - Z (u t)) +
      (1-β) * Z (u t) ≤ cost u g s θ η M d β t * (1 + X (u t)) := by
  have h := RelayRejected.bound u s θ η M d t hη hM
  exact absorb M (2/η * Real.sqrt 312) hb (X_nn _) (sq_nonneg _) (Z_nn _) (Zout_nn ..)
    (tsum_nonneg fun _ => sq_nonneg _) (mul_nonneg (energy_nn _) (sq_nonneg _)) (energy_nn _)
    (RelayRejected.interpolate _) (add_le_add h ((le_abs_self _).trans (RelayBalanceX.work_bound ..)))

/-- Every term apart from (50) has one bound across all prefixes. -/
theorem cost_bound (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s H))
    (hM : 0 ≤ M) (hb : β < 1) (om : Omitted a g s H θ η M d) :
    ∃ C : ℝ, ∀ t u, Prefix a g s H t u →
      IntervalIntegrable (cost u g s θ η M d β) volume s t ∧
      (∫ r in s..t, cost u g s θ η M d β r) ≤
        2 * ((∫ r in s..t, critical u s θ η M d β r) + C) := by
  obtain ⟨R,cap⟩ := om
  obtain ⟨B,pay⟩ := (RelayLate.constant a cg zero_le_one).bounded
  let δ := (1-β)/10
  let A := 2/η * Real.sqrt 312
  have hd : 0 < δ := div_pos (sub_pos.mpr hb) (by norm_num)
  refine ⟨charge δ M A R R B (∫ r in s..H, energy (g r)),fun t u p => ?_⟩
  have st := p.date.1
  have sh := st.trans p.date.2
  have ic := RelayCost.critical_integrable p.arc st hM θ η d β
  have iz := (RelayCost.Zout_integrable p.arc st hM θ η d).const_mul (312/δ)
  have iw := (RelayCost.rest_integrable p.arc st hM θ η d).const_mul ((A^2/δ)^2/δ)
  have ey : (∫ r in s..t, energy (u r) * slopeSize (u r)) ≤ B := by
    simpa only [RelayMotion.bill, RelayMotion.rate, one_mul] using pay t u p
  have ie := (((RelayLate.energy_cont p.arc).mul p.arc.slope_cont).intervalIntegrable_of_Icc
    st (μ := volume)).const_mul (M^2/δ)
  simp only [Pi.mul_apply] at ie
  have ig := (RelayCost.energy_cont cg).intervalIntegrable_of_Icc sh (μ := volume)
  have gg := intervalIntegral.integral_mono_interval le_rfl st p.date.2
    (Eventually.of_forall fun _ => energy_nn _) ig
  have ij := (ig.mono_set (show uIcc s t ⊆ uIcc s H by
    rw [uIcc_of_le st, uIcc_of_le sh]; exact Icc_subset_Icc_right p.date.2)).const_mul (1/δ)
  have total := ((iz.add iw).add ie).add ij
  refine ⟨(ic.add total).const_mul 2, ?_⟩
  unfold cost charge
  erw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ic total,
    intervalIntegral.integral_add ((iz.add iw).add ie) ij, intervalIntegral.integral_add (iz.add iw) ie,
    intervalIntegral.integral_add iz iw]
  simp only [intervalIntegral.integral_const_mul]
  obtain ⟨h,j⟩ := cap t u p
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 312/δ))
      (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ (A^2/δ)^2/δ)))
      (mul_le_mul_of_nonneg_left ey (by positivity : 0 ≤ M^2/δ)))
      (mul_le_mul_of_nonneg_left gg (by positivity : 0 ≤ 1/δ)))) (by norm_num)

/-- At every attained start, a bounded integral in (50) would give
a uniform bound on ∫ Z. This contradicts the continuation criterion. -/
theorem unbounded (base : Prefix a g b H s v) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none) (hη : 0 < η) (hM : 0 ≤ M)
    (hβ : β < 1) (om : Omitted (v s) g s H θ η M d) :
    Unbounded a g b H s θ η M d β := by
  intro B
  have cg' := (Primitive.continuous3 cg).mono (Icc_subset_Icc_left (hb.trans base.date.1))
  obtain ⟨C,cap⟩ := cost_bound cg' hM hβ om
  obtain ⟨t,u,p,st,ini,high⟩ := large base hb cg miss
    ((1+X (v s)) * Real.exp (2*(B+C)) / (1-β))
  have q : Prefix (v s) g s H t u := ⟨⟨st,p.date.2⟩,ini,p.arc.restrict base.date.1 le_rfl⟩
  refine ⟨t,u,p,st,?_⟩
  by_contra! small
  obtain ⟨i,le⟩ := cap t u q
  have high' := (div_lt_iff₀' (sub_pos.mpr hβ)).mp high
  have up := integrated q.arc st (cg'.mono (Icc_subset_Icc_right p.date.2)) hβ i
    (fun t _ => cost_nn u g s θ η M d hβ t) (fun t _ => point u g s θ hη hM d hβ t)
  rw [ini] at up
  exact high'.not_ge (up.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (le.trans (mul_le_mul_of_nonneg_left (add_le_add_left small C) (by norm_num))))
    (add_nonneg zero_le_one (X_nn _))))

/-- A direct application at depth one, where the previous depth omits
no occupied velocity. There is no hypothesis on a current selection. -/
theorem first_window {U : ℝ → ℝ} {A L α V ε : ℝ}
    (base : Prefix a g b H s v) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none) (B : Budget a g b H U)
    (ht : θ ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ A) (hl : 0 ≤ L) (hv : 0 ≤ V)
    (hp : α ∈ Ioo (0 : ℝ) 1) (he : 0 < ε) (hm : 0 ≤ M) :
    RelayInterval.Window a g b H s θ M 1 A L α V ε U := by
  refine RelayInterval.application base hb cg miss B ht.1 ha hl hv hp he hm Nat.one_pos ?_
  intro r w _ p η β he' hβ
  exact unbounded p hb cg miss he'.1 hm hβ.2 (depth_one _
    ((Primitive.continuous3 cg).mono (Icc_subset_Icc_left (hb.trans p.date.1))) ht.2 hm he'.1)

end
end APulso.RelayCritical
