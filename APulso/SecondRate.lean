import APulso.CoastSign

/-! A first-shell reading with zero leading amplitude also vanishes
at the second exponential scale. The proof uses the lattice and the
energy identity on a global unforced coast. -/

namespace APulso.SlowMode
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set Filter Real
open scoped Topology
noncomputable section

private def shell (p : Lattice) : ℤ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

private theorem length_shell (p : Lattice) : length p ^ 2 = (shell p : ℝ) := by
  simp [shell,length,EuclideanSpace.real_norm_sq_eq,vector,Fin.sum_univ_three]

/-- Two first-shell inputs have an even squared output frequency.
Every active pair feeding a unit output therefore has a higher input. -/
theorem high_input {p r : Lattice} (hp : p ≠ 0) (hr : r ≠ 0)
    (unit : length (p+r) = 1) : 2 ≤ length p ^ 2 ∨ 2 ≤ length r ^ 2 := by
  have low (k : Lattice) (hk : k ≠ 0) : 1 ≤ shell k := by
    have h : 1 ≤ length k ^ 2 := one_le_pow₀ (frequency_gap hk)
    rw [length_shell] at h
    exact_mod_cast h
  have key : shell (p+r) = 1 := by
    have h := length_shell (p+r)
    rw [unit,one_pow] at h
    exact_mod_cast h.symm
  have parity : shell (p+r) = shell p + shell r +
      2 * (p.1*r.1 + p.2.1*r.2.1 + p.2.2*r.2.2) := by
    simp only [shell,Prod.fst_add,Prod.snd_add]
    ring
  have a := low p hp
  have b := low r hr
  rw [length_shell,length_shell]
  exact_mod_cast (show 2 ≤ shell p ∨ 2 ≤ shell r by omega)

/-- Charge the higher input to dissipation above the first-shell cost.
The parameter can be chosen afresh at any observation time. -/
theorem feedback_excess (q : SlowMode) (v : State) {δ : ℝ} (pos : 0 < δ) :
    δ * |q.read (bilinear v.val v.val q.k)| ≤
      δ ^ 2 * energy v + (sizeAt 1 v.val ^ 2 - energy v) := by
  let g (p : Lattice) := ‖v.val p‖ ^ 2
  let d (p : Lattice) := profile 1 v.val p ^ 2
  let w (p : Lattice) := δ ^ 2 * g p + (d p - g p)
  have base := lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
  have gs : Summable g := by simpa [g,regular,profile] using base
  have ds : Summable d := lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2
  have ws : Summable w := (gs.mul_left (δ^2)).add (ds.sub gs)
  have total : ∑' p, w p = δ ^ 2 * energy v + (sizeAt 1 v.val ^ 2 - energy v) := by
    unfold w
    rw [(gs.mul_left (δ^2)).tsum_add (ds.sub gs),tsum_mul_left,ds.tsum_sub gs,
      l2,sizeAt,totalSize,Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  have excess (p : Lattice) : 0 ≤ d p - g p := by
    by_cases hp : p = 0
    · simp [hp,d,g,profile,v.property.1.1]
    simp only [d,g,profile,pow_one,mul_pow]
    exact sub_nonneg.mpr (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (frequency_gap hp)))
  have charge (p : Lattice) (h : 2 ≤ length p ^ 2) : g p ≤ d p - g p := by
    simp only [d,g,profile,pow_one,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖v.val p‖)]
  have pair (p : Lattice) : 2 * δ * (‖v.val p‖ * ‖v.val (q.k-p)‖) ≤ w p + w (q.k-p) := by
    let r := q.k-p
    have nn (k : Lattice) : 0 ≤ w k := add_nonneg (by unfold g; positivity) (excess k)
    by_cases hp : p = 0
    · rw [hp,v.property.1.1,norm_zero,zero_mul,mul_zero]
      exact add_nonneg (nn _) (nn _)
    by_cases hr : q.k-p = 0
    · rw [hr,v.property.1.1,norm_zero,mul_zero,mul_zero]
      exact add_nonneg (nn _) (nn _)
    have unit : length (p+r) = 1 := by rw [show p+r = q.k by unfold r; abel,q.unit]
    have spare (k : Lattice) : 0 ≤ δ ^ 2 * g k := by unfold g; positivity
    change 2 * δ * (‖v.val p‖ * ‖v.val r‖) ≤ w p + w r
    unfold w
    rcases high_input hp hr unit with high | high
    · nlinarith only [charge p high,spare p,excess r,sq_nonneg (‖v.val p‖ - δ * ‖v.val r‖)]
    nlinarith only [charge r high,spare r,excess p,sq_nonneg (δ * ‖v.val p‖ - ‖v.val r‖)]
  have shift : Summable (fun p => w (q.k-p)) := (Equiv.subLeft q.k).summable_iff.mpr ws
  have sum := Summable.of_nonneg_of_le (fun _ => by positivity) pair (ws.add shift)
  have h := sum.tsum_le_tsum pair (ws.add shift)
  have e : ∑' p, w (q.k-p) = ∑' p, w p := (Equiv.subLeft q.k).tsum_eq w
  rw [tsum_mul_left,ws.tsum_add shift,e,total] at h
  apply le_trans (mul_le_mul_of_nonneg_left ((q.bound _).trans
    (LocalH3.pointwise base base v.property.1.2.2 _)) pos.le)
  rw [q.unit,one_mul,LocalH3.envelope]
  linarith only [h]

/-- Energy after removing the first shell's heat decay. -/
def scaledEnergy (x : State) (t : ℝ) := exp (2*t) * stock x t

variable {x : State} {s t δ : ℝ}

private theorem drift (q : SlowMode) (live : t ∈ (flowPrefix x).attained)
    (hs : 0 ≤ s) (st : s ≤ t) (pos : 0 < δ) :
    2 * δ * exp s * (q.center x t - q.center x s) ≤
      scaledEnergy x s - scaledEnergy x t + 2 * δ ^ 2 * scaledEnergy x s := by
  let u := PeriodicIVP.flow.value x
  let f (r : ℝ) := 2 * δ * exp s * q.center x r + scaledEnergy x r +
    2 * δ ^ 2 * exp s * radius x r
  have cmp : f t ≤ f s := by
    apply decrease st (d := fun r =>
      2 * δ * exp s * (exp r * q.read (bilinear (u r).val (u r).val q.k)) +
      exp (2*r) * (2 * stock x r - 2 * sizeAt 1 (u r).val ^ 2) +
      2 * δ ^ 2 * exp s * (exp r * (stock x r - 2 * sizeAt 1 (u r).val ^ 2)))
    · have a := (q.signal_cont live).mono (Icc_subset_Icc_left hs)
      have b := (stock_cont live).mono (Icc_subset_Icc_left hs)
      unfold f center scaledEnergy radius
      fun_prop
    · intro r hr
      have mem : r ∈ Ico 0 t := ⟨hs.trans hr.1,hr.2⟩
      have rate := stock_rate live mem
      have ex := (Real.hasDerivAt_exp r).hasDerivWithinAt (s := Ici r)
      apply ((((ex.mul (q.signal_rate live mem)).const_mul _).add
        (((hasDerivAt_id' r).const_mul 2).exp.hasDerivWithinAt.mul rate)).add
        ((ex.mul rate).const_mul _)).congr_deriv
      unfold u
      ring
    intro r hr
    let D := sizeAt 1 (u r).val ^ 2
    have surplus : 0 ≤ D - stock x r := sub_nonneg.mpr (loss (u r))
    have cost : δ * q.read (bilinear (u r).val (u r).val q.k) ≤
        δ ^ 2 * stock x r + (D - stock x r) :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) pos.le).trans (q.feedback_excess (u r) pos)
    have later : exp s * exp r ≤ exp (2*r) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith only [hr.1])
    have h := mul_le_mul_of_nonneg_left cost (show 0 ≤ exp s * exp r by positivity)
    have spare := mul_nonneg (show 0 ≤ δ ^ 2 * (exp s * exp r) by positivity) surplus
    change 2 * δ * exp s * (exp r * _) + exp (2*r) * (2 * stock x r - 2 * D) +
      2 * δ ^ 2 * exp s * (exp r * (stock x r - 2 * D)) ≤ 0
    linarith only [h,spare,mul_le_mul_of_nonneg_right later surplus]
  have nn := mul_nonneg (show 0 ≤ 2 * δ ^ 2 * exp s by positivity) (radius_nn x t)
  have same : exp s * radius x s = scaledEnergy x s := by
    rw [radius,scaledEnergy,← mul_assoc,← exp_add,two_mul]
  unfold f at cmp
  linarith only [cmp,nn,congrArg (fun c => 2 * δ ^ 2 * c) same]

private theorem optimize {Y A D : ℝ} (yn : 0 ≤ Y) (an : 0 ≤ A) (dn : 0 ≤ D)
    (h : ∀ δ : ℝ, 0 < δ → 2 * δ * Y ≤ D + 2 * δ ^ 2 * A) : Y ^ 2 ≤ 2 * A * D := by
  rcases yn.eq_or_lt with e | yp
  · rw [← e,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  rcases an.eq_or_lt with e | ap
  · have step := h ((D+1)/Y) (by positivity)
    rw [mul_assoc,div_mul_cancel₀ _ yp.ne',← e,mul_zero] at step
    linarith only [step,dn]
  have step := h (Y/(2*A)) (by positivity)
  field_simp at step
  linarith only [step]

/-- A finite-interval control on drift of the rescaled reading by
the actual drop in rescaled energy. Only attainment through `t` is used. -/
theorem center_variation (q : SlowMode) (live : t ∈ (flowPrefix x).attained)
    (hs : 0 ≤ s) (st : s ≤ t) :
    (exp s * (q.center x s - q.center x t)) ^ 2 ≤
      2 * scaledEnergy x s * (scaledEnergy x s - scaledEnergy x t) := by
  rw [← sq_abs]
  apply optimize (A := scaledEnergy x s) (D := scaledEnergy x s - scaledEnergy x t)
    (abs_nonneg _) (mul_nonneg (exp_pos _).le (energy_nn _))
    (sub_nonneg.mpr (energy_decay live hs st))
  intro δ pos
  rw [← abs_of_pos (show 0 < 2 * δ by positivity),← abs_mul,abs_le]
  have forward := q.drift live hs st pos
  have other := q.opposite.drift live hs st pos
  have eq (r : ℝ) : q.opposite.center x r = -q.center x r := by
    simp [opposite,center,signal,sample]
  rw [eq,eq] at other
  constructor <;> linarith only [forward,other]

theorem scaledEnergy_limit (live : Global x) :
    ∃ A : ℝ, Tendsto (scaledEnergy x) atTop (𝓝 A) := by
  let g (t : ℝ) := scaledEnergy x (max 0 t)
  have anti : Antitone g := fun _ _ h =>
    energy_decay (live _ (le_max_left _ _)) (le_max_left _ _) (max_le_max le_rfl h)
  have bdd : BddBelow (range g) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,rfl⟩
    exact mul_nonneg (exp_pos _).le (energy_nn _)
  refine ⟨_,(tendsto_atTop_ciInf anti bdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [g,max_eq_right ht]

/-- The error after the leading amplitude is little-o of the second
exponential, with no asymptotic expansion or analyticity assumption. -/
theorem second_remainder (q : SlowMode) (live : Global x) :
    Tendsto (fun t => exp t * (q.center x t - q.amplitude x)) atTop (𝓝 0) := by
  obtain ⟨A,lim⟩ := scaledEnergy_limit live
  have upper := ((lim.const_mul 2).mul (lim.sub_const A)).sqrt
  rw [sub_self,mul_zero,sqrt_zero] at upper
  apply squeeze_zero_norm' _ upper
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [Real.norm_eq_abs,← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  refine le_of_tendsto_of_tendsto
    ((((q.center_limit live).const_sub (q.center x s)).const_mul (exp s)).pow 2)
    ((lim.const_sub (scaledEnergy x s)).const_mul (2 * scaledEnergy x s)) ?_
  filter_upwards [eventually_ge_atTop s] with t st
  exact q.center_variation (live t (hs.trans st)) hs st

theorem second_rate (q : SlowMode) (live : Global x) (zero : q.amplitude x = 0) :
    Tendsto (fun t => exp t ^ 2 * q.signal x t) atTop (𝓝 0) := by
  apply (q.second_remainder live).congr
  intro t
  rw [zero,sub_zero,center,sq,mul_assoc]

end
end APulso.SlowMode
