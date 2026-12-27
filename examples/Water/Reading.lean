import Water.Column

/-! The two signed pairs have disjoint support. Their absolute masses add
before squaring, so the remaining action includes a mixed term. -/

namespace APulso.Column
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Real Filter
open scoped Topology
noncomputable section

private theorem separated (a b : ℝ) (w : Lattice → ℝ) :
    (∑' k, w k * ‖(profile a b).val k‖) =
      (∑' k, w k * ‖(Wave.cosine Nine.xMode a).val k‖) +
      (∑' k, w k * ‖(Wave.cosine third b).val k‖) := by
  have sum (p : Wave.Mode) (x : ℝ) :
      Summable (fun k => w k * ‖(Wave.cosine p x).val k‖) := by
    apply summable_of_ne_finset_zero (s := {p.k, -p.k})
    intro k hk
    simp [Wave.cosine, Wave.harmonic, Wave.rows_off p _ hk]
  rw [← (sum _ _).tsum_add (sum _ _)]
  apply tsum_congr
  intro k
  change w k * ‖(Wave.cosine Nine.xMode a).val k + (Wave.cosine third b).val k‖ = _
  by_cases h : k ∈ ({Nine.xMode.k, -Nine.xMode.k} : Finset Lattice)
  · have off : (Wave.cosine third b).val k = 0 := by
      apply Wave.rows_off
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> decide
    simp [off]
  have off : (Wave.cosine Nine.xMode a).val k = 0 := Wave.rows_off _ _ h
  simp [off]

theorem profile_size (a b : ℝ) :
    minusOne (profile a b).val = |a| + |b| / 3 := by
  have len : length third.k = 3 := by
    rw [← sq_eq_sq₀ (show 0 ≤ length third.k from norm_nonneg _) (by norm_num)]
    norm_num [third,length,vector,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    rfl
  have e : minusOne (profile a b).val = minusOne (Wave.cosine Nine.xMode a).val +
      minusOne (Wave.cosine third b).val := separated a b (fun k => (length k)⁻¹)
  rw [e, Wave.cosine_size, Wave.cosine_size, Nine.xLength, len,
    show ‖third.v‖ = 1 from Nine.xNorm, Nine.xNorm]
  ring

theorem profile_mass (a b : ℝ) : wiener (profile a b).val = |a| + |b| := by
  have e := separated a b (fun _ => 1)
  simp only [one_mul] at e
  change wiener (profile a b).val = wiener (Wave.cosine Nine.xMode a).val +
    wiener (Wave.cosine third b).val at e
  rw [e, Wave.cosine_wiener, Wave.cosine_wiener, show ‖third.v‖ = 1 from Nine.xNorm,
    Nine.xNorm, mul_one, mul_one]

def tailFormula {R : Type} [Add R] [Mul R] [Div R] [Pow R ℕ] [OfNat R 2] [OfNat R 5]
    [OfNat R 18] (absolute : R → R) (a b : R) :=
  a^(2 : ℕ)/2 + absolute (a*b)/5 + b^(2 : ℕ)/18

def tail (a b : ℝ) := tailFormula abs a b

private theorem remaining (a b t : ℝ) :
    tail (a * exp (-t)) (b * exp (-9*t)) =
      a^2/2 * exp (-2*t) + |a*b|/5 * exp (-10*t) + b^2/18 * exp (-18*t) := by
  rw [tail, tailFormula, mul_mul_mul_comm a _ b _, abs_mul, abs_of_pos (mul_pos (exp_pos _) (exp_pos _)),
    mul_pow, mul_pow, sq (exp _), sq (exp _), ← exp_add, ← exp_add, ← exp_add]
  ring_nf

theorem profile_action (a b t : ℝ) (ht : 0 ≤ t) :
    flowAction (profile a b) t = tail a b - tail (a * exp (-t)) (b * exp (-9*t)) := by
  have row (s : ℝ) (hs : 0 ≤ s) :
      flowDensity (profile a b) s = (|a| * exp (-s) + |b| * exp (-9*s))^2 := by
    rw [flowDensity, (coast a b s hs).2, profile_mass, abs_mul, abs_mul,
      abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
  rw [flowAction, intervalIntegral.integral_congr (g := fun s =>
    (|a| * exp (-s) + |b| * exp (-9*s))^2) (fun s hs => row s ((Set.uIcc_of_le ht ▸ hs :
      s ∈ Set.Icc 0 t).1)), remaining]
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := t)
    (f := fun s => -(a^2/2 * exp (-2*s) + |a*b|/5 * exp (-10*s) + b^2/18 * exp (-18*s)))
    (f' := fun s => (|a| * exp (-s) + |b| * exp (-9*s))^2)
  rw [integral]
  · simp only [mul_zero, exp_zero, mul_one, tail, tailFormula]
    ring
  · intro s _
    have d (c x : ℝ) := (((hasDerivAt_id' s).const_mul c).exp.const_mul x)
    convert (((d (-2) (a^2/2)).add (d (-10) (|a*b|/5))).add (d (-18) (b^2/18))).neg using 1
    · rfl
    rw [abs_mul, add_sq, mul_pow, mul_pow, sq_abs, sq_abs, sq (exp _), sq (exp _),
      show 2 * (|a| * exp (-s)) * (|b| * exp (-9*s)) =
        2 * |a| * |b| * (exp (-s) * exp (-9*s)) by ring,
      ← exp_add, ← exp_add, ← exp_add]
    ring_nf
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Switch off at the current amplitudes, with a fresh action clock. -/
theorem profile_reading (a b : ℝ) :
    observable (profile a b) = exp (-(tail a b)) := by
  let v := fun t => profile (a * exp (-t)) (b * exp (-9*t))
  have decay (c : ℝ) (hc : 0 < c) :
      Tendsto (fun t : ℝ => exp (-c*t)) atTop (𝓝 0) := by
    simp only [neg_mul]
    exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have da : Tendsto (fun t : ℝ => a * exp (-t)) atTop (𝓝 0) := by
    simpa using (decay 1 one_pos).const_mul a
  have db : Tendsto (fun t : ℝ => b * exp (-9*t)) atTop (𝓝 0) := by
    simpa using (decay 9 (by norm_num)).const_mul b
  have dg : Tendsto (fun t => observable (v t)) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg)
      (g := fun t => 3 * (|a * exp (-t)| + |b * exp (-9*t)| / 3))
    · intro t
      have h := observable_lipschitz (v t) (profile 0 0)
      have zero : (profile 0 0).val = 0 := by
        simp [profile, addKick, Wave.cosine_scaled Nine.xMode 0, Wave.cosine_scaled third 0]
      rw [observable_at_zero _ zero, zero, sub_zero, profile_size] at h
      rw [Real.dist_eq]
      exact h
    · simpa using (da.abs.add (db.abs.div_const 3)).const_mul 3
  have df := (((da.pow 2).div_const 2).add ((da.mul db).abs.div_const 5)).add
    ((db.pow 2).div_const 18)
  have lim := ((df.sub_const (tail a b)).rexp).mul dg
  simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div,
    zero_mul, abs_zero, zero_add, zero_sub, mul_one] at lim
  refine tendsto_nhds_unique tendsto_const_nhds (lim.congr' ?_)
  refine eventually_atTop.2 ⟨0, fun t ht => ?_⟩
  have e := (observable_restart _ (coast a b t ht).1).symm
  rw [(coast a b t ht).2, profile_action a b t ht, neg_sub] at e
  exact e

end
end APulso.Column
