import APulso.SupplyEnergy

/-! Energy estimates for positive heat iterates. The same estimate
handles a previous partial sum bounded by the current one, and a
stopped array bounded by a heat majorant plus a remainder. -/

namespace APulso.RelayHeat
open MeasureTheory Set Real

variable {s b C M : ℝ}

/-- Heat in a single row with its energy weight already included.
The source in the equation is l times the quantity charged in L². -/
theorem row {w f : ℝ → ℝ} {l : ℝ}
    (sb : s ≤ b) (ac : AbsolutelyContinuousOnInterval w s b)
    (iF : IntervalIntegrable (fun t => f t ^ 2) volume s b)
    (ode : ∀ᵐ t ∂volume.restrict (Icc s b),
      deriv w t = l * f t - l^2 * w t) :
    w b ^ 2 + (∫ t in s..b, l^2 * w t ^ 2) ≤ w s ^ 2 + ∫ t in s..b, f t ^ 2 := by
  have iG : IntervalIntegrable (fun t => l^2 * w t ^ 2) volume s b :=
    ((ac.continuousOn.pow 2).intervalIntegrable (μ := volume)).const_mul (l^2)
  have iD := (ac.intervalIntegrable_deriv.mul_continuousOn ac.continuousOn).add
    (ac.intervalIntegrable_deriv.continuousOn_mul ac.continuousOn)
  have step : (fun t => deriv w t * w t + w t * deriv w t) ≤ᵐ[volume.restrict (Icc s b)]
      (fun t => f t ^ 2 - l^2 * w t ^ 2) := by
    filter_upwards [ode] with t ht
    rw [ht]
    nlinarith only [sq_nonneg (f t - l * w t)]
  have cost := intervalIntegral.integral_mono_ae_restrict sb iD (iF.sub iG) step
  rw [ac.integral_deriv_mul_eq_sub ac, intervalIntegral.integral_sub iF iG] at cost
  linarith only [cost]

/-- Sum on any finite set of frequencies, including a tail. -/
theorem finite {ι : Type*} {w f : ι → ℝ → ℝ} {l : ι → ℝ}
    (sb : s ≤ b) (S : Finset ι)
    (ac : ∀ k ∈ S, AbsolutelyContinuousOnInterval (w k) s b)
    (iF : ∀ k ∈ S, IntervalIntegrable (fun t => f k t ^ 2) volume s b)
    (ode : ∀ k ∈ S, ∀ᵐ t ∂volume.restrict (Icc s b),
      deriv (w k) t = l k * f k t - (l k)^2 * w k t) :
    (∑ k ∈ S, w k b ^ 2) + (∫ t in s..b, ∑ k ∈ S, (l k)^2 * w k t ^ 2) ≤
      (∑ k ∈ S, w k s ^ 2) + ∫ t in s..b, ∑ k ∈ S, f k t ^ 2 := by
  have iG k (hk : k ∈ S) : IntervalIntegrable (fun t => (l k)^2 * w k t ^ 2) volume s b :=
    (((ac k hk).continuousOn.pow 2).intervalIntegrable (μ := volume)).const_mul ((l k)^2)
  rw [intervalIntegral.integral_finsetSum iG, intervalIntegral.integral_finsetSum iF,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k hk => row sb (ac k hk) (iF k hk) (ode k hk)

/-- Interpolate the intermediate norm, then absorb half the dissipation.
Here V is a squared norm, possibly from an earlier iterate. -/
theorem absorb {X G A J V : ℝ} (x : 0 ≤ X) (g : 0 ≤ G) (v : V^2 ≤ X * G) :
    A * (J + V) ≤ A^2 + J^2 + (1/2) * G + A^2 * X := by
  have step : 2 * A * V ≤ A^2 * X + G := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      (2 * A * V)^2 = 4 * A^2 * V^2 := by ring
      _ ≤ 4 * A^2 * (X * G) := mul_le_mul_of_nonneg_left v (by positivity)
      _ ≤ _ := by nlinarith only [sq_nonneg (A^2 * X - G)]
  linarith only [step, sq_nonneg (A-J), sq_nonneg A, sq_nonneg J, mul_nonneg (sq_nonneg A) x]

/-- Uniform in the length of a positive partial sum. A is a constant
times the squared first-order norm of the omitted input. J pays once
for the squared intermediate norm of the common inhomogeneous term.
The source and interpolation estimates need only hold almost everywhere. -/
theorem bound {X G D A J V : ℝ → ℝ}
    (sb : s ≤ b) (hc : 0 ≤ C)
    (cX : ContinuousOn X (Icc s b))
    (iG : IntervalIntegrable G volume s b)
    (iD : IntervalIntegrable D volume s b)
    (iA : IntervalIntegrable (fun t => A t ^ 2) volume s b)
    (iJ : IntervalIntegrable (fun t => J t ^ 2) volume s b)
    (nX : ∀ t ∈ Icc s b, 0 ≤ X t)
    (nG : ∀ t ∈ Icc s b, 0 ≤ G t)
    (mass : (∫ t in s..b, A t ^ 2 + J t ^ 2) ≤ M)
    (interp : ∀ᵐ t ∂volume.restrict (Icc s b), V t ^ 2 ≤ X t * G t)
    (source : ∀ᵐ t ∂volume.restrict (Icc s b), D t ≤ A t * (J t + V t))
    (heat : ∀ t ∈ Icc s b, X t + (∫ v in s..t, G v) ≤ C + ∫ v in s..t, D v) :
    (∀ t ∈ Icc s b, X t ≤ (C+M) * exp M) ∧
      (∫ t in s..b, G t) ≤ 2 * ((C+M) * exp M) := by
  have iB := iA.add iJ
  have B t : (0 : ℝ) ≤ A t ^ 2 + J t ^ 2 := by positivity
  have nM : 0 ≤ M := (intervalIntegral.integral_nonneg sb (fun t _ => B t)).trans mass
  have small : (∫ t in s..b, A t ^ 2) ≤ M :=
    (intervalIntegral.integral_mono_on sb iA iB
      (fun t _ => le_add_of_nonneg_right (sq_nonneg (J t)))).trans mass
  have half := iG.const_mul (1/2 : ℝ)
  have iAX : IntervalIntegrable (fun t => A t ^ 2 * X t) volume s b :=
    iA.mul_continuousOn (by rwa [uIcc_of_le sb])
  have step : D ≤ᵐ[volume.restrict (Icc s b)]
      (fun t => A t ^ 2 + J t ^ 2 + (1/2) * G t + A t ^ 2 * X t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, interp, source] with t ht hv hd
    exact hd.trans (absorb (nX t ht) (nG t ht) hv)
  have reduced (t) (ht : t ∈ Icc s b) :
      X t + (∫ v in s..t, (1/2) * G v) ≤ C + M + ∫ v in s..t, A v ^ 2 * X v := by
    have incl : uIcc s t ⊆ uIcc s b := by
      rw [uIcc_of_le ht.1, uIcc_of_le sb]
      exact Icc_subset_Icc_right ht.2
    have paid : (∫ v in s..t, A v ^ 2 + J v ^ 2) ≤ M := by
      refine (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ iB).trans mass
      exact Filter.Eventually.of_forall B
    have cost := intervalIntegral.integral_mono_ae_restrict ht.1 (iD.mono_set incl)
      (((iB.add half).add iAX).mono_set incl)
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) step)
    rw [intervalIntegral.integral_add ((iB.add half).mono_set incl) (iAX.mono_set incl),
      intervalIntegral.integral_add (iB.mono_set incl) (half.mono_set incl),
      intervalIntegral.integral_const_mul] at cost
    rw [intervalIntegral.integral_const_mul]
    linarith only [heat t ht, cost, paid]
  obtain ⟨sup, total⟩ := SupplyEnergy.uniform sb (add_nonneg hc nM) cX iA
    (fun t _ => sq_nonneg (A t)) half (fun t ht => mul_nonneg (by norm_num) (nG t ht))
    nX small reduced
  rw [intervalIntegral.integral_const_mul] at total
  exact ⟨sup, by linarith only [total]⟩

end APulso.RelayHeat
