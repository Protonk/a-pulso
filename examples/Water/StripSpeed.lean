import Water.Strip
import Water.StripDepth

/-! A high vertical mode starting at rest is forced only by the surface
coefficient. The energy bounds that coefficient at every intermediate time.
For the odd cosines this gives an inverse cube bound on each speed. -/

namespace Water.StripSpeed
open Real Set Finset Strip
noncomputable section

private theorem upper {u f : ℝ → ℝ} {T d C : ℝ} (ht : 0 ≤ T) (hd : 0 < d)
    (hC : 0 ≤ C) (zero : u 0 = 0)
    (ode : ∀ s ∈ Icc (0:ℝ) T, HasDerivAt u (f s - d * u s) s)
    (cap : ∀ s ∈ Icc (0:ℝ) T, f s ≤ C) : u T ≤ C / d := by
  let w (s : ℝ) := exp (d*s) * (u s - C/d)
  have diff (s) (hs : s ∈ Icc (0:ℝ) T) :
      HasDerivAt w (exp (d*s) * (f s - C)) s := by
    apply (((hasDerivAt_id' s).const_mul d).exp.mul ((ode s hs).sub_const (C/d))).congr_deriv
    field_simp
    ring
  have dec : AntitoneOn w (Icc (0:ℝ) T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun s hs => (diff s hs).continuousAt.continuousWithinAt)
      (fun s hs => (diff s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (sub_nonpos.mpr (cap s (interior_subset hs))))
  have start : w 0 ≤ 0 := by
    simp only [w, zero, mul_zero, exp_zero, one_mul]
    exact sub_nonpos.mpr (div_nonneg hC hd.le)
  have stop := (dec (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht).trans start
  exact le_of_not_gt fun big => stop.not_gt (mul_pos (exp_pos _) (sub_pos.mpr big))

/-- A single damped component starting at zero. No sign condition is
imposed on the driving term. -/
theorem forced_bound {u f : ℝ → ℝ} {T d C : ℝ} (ht : 0 ≤ T) (hd : 0 < d)
    (zero : u 0 = 0)
    (ode : ∀ s ∈ Icc (0:ℝ) T, HasDerivAt u (f s - d * u s) s)
    (cap : ∀ s ∈ Icc (0:ℝ) T, |f s| ≤ C) : |u T| ≤ C / d := by
  have hC := (abs_nonneg _).trans (cap 0 (left_mem_Icc.mpr ht))
  refine abs_le.mpr ⟨?_, upper ht hd hC zero ode fun s hs => le_of_abs_le (cap s hs)⟩
  have h := upper (u := fun s => -u s) (f := fun s => -f s) ht hd hC (by simp [zero])
    (fun s hs => (ode s hs).fun_neg.congr_deriv (by ring))
    (fun s hs => (neg_le_abs _).trans (cap s hs))
  exact neg_le.mp h

section Rows
variable {ι : Type*} [Fintype ι] {H g k T A : ℝ} {b d : ι → ℝ}

/-- Other rows may start in motion, provided their energy enters the
bound on the surface coefficient. -/
theorem speed_of_energy (hH : 0 ≤ H) (hg : 0 < g) (hd : ∀ j, 0 ≤ d j)
    (ht : 0 ≤ T) {v : State ι} (cap : energy H g v ≤ g * A^2 / 2)
    {i : ι} (hi : 0 < d i) (zero : v.2 i = 0) :
    |(flow H g k b d T v).2 i| ≤ 2*g * |k*b i| * |A| / d i := by
  let X := fun s => flow H g k b d s v
  refine forced_bound (u := fun s => (X s).2 i) (f := fun s => 2*g*k*b i * (X s).1)
    ht hi (by simp [X, zero]) (fun s _ => (rows (flow_deriv H g k b d s v)).2 i) ?_
  intro s hs
  have h := (elevation_le hH g (X s)).trans ((energy_le hH hd hs.1 v).trans cap)
  have height : |(X s).1| ≤ |A| := sq_le_sq.mp
    ((mul_le_mul_iff_right₀ hg).mp ((div_le_div_iff_of_pos_right (by norm_num)).mp h))
  rw [mul_assoc (2*g), abs_mul, abs_mul (2*g), abs_of_pos (by positivity : 0 < 2*g)]
  exact mul_le_mul_of_nonneg_left height (by positivity)

/-- For an elevation launch with all velocities zero, A is the actual
initial coefficient. -/
theorem speed (hH : 0 ≤ H) (hg : 0 < g) (hd : ∀ j, 0 < d j)
    (ht : 0 ≤ T) (k A : ℝ) (b : ι → ℝ) (i : ι) :
    |(flow H g k b d T (A, 0)).2 i| ≤ 2*g * |k*b i| * |A| / d i :=
  speed_of_energy hH hg (fun j => (hd j).le) ht (by simp [energy]) (hd i) rfl

end Rows

/-- The horizontal frequency cancels the π in the vertical average.
The first row has index zero and odd label one. -/
theorem odd_coupling {W : ℝ} (hW : 0 < W) (i : ℕ) :
    π/W * StripDepth.weight sin ((2*i+1)*π/2) 1 =
      2 * (-1:ℝ)^i / ((2*i+1)*W) := by
  rw [StripDepth.odd_weight]
  field_simp

variable {N n m : ℕ} {H g W r T A : ℝ}

/-- Full-depth average for the odd label 2i+1. -/
def depthMean (i : Fin N) : ℝ :=
  StripDepth.weight sin ((2*(i.val:ℝ)+1)*π/2) 1

def modeDecay (r : ℝ) (i : Fin N) : ℝ :=
  StripDepth.resistance r (2*(i.val:ℝ)+1)

theorem modeDecay_pos (hr : 0 < r) (i : Fin N) : 0 < modeDecay r i := by
  unfold modeDecay StripDepth.resistance
  positivity

theorem coupling_abs (hW : 0 < W) (i : Fin N) :
    |π/W * depthMean i| = 2 / ((2*(i.val:ℝ)+1)*W) := by
  rw [depthMean, odd_coupling hW, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    mul_one, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by positivity)]

theorem odd_speed (hH : 0 ≤ H) (hg : 0 < g) (hW : 0 < W) (hr : 0 < r)
    (ht : 0 ≤ T) {v : State (Fin N)} (cap : energy H g v ≤ g * A^2 / 2)
    {i : Fin N} (zero : v.2 i = 0) :
    |(flow H g (π/W) depthMean (modeDecay r) T v).2 i| ≤
      4*g * |A| / (W*r) * (1/(2*(i.val:ℝ)+1)^3) := by
  refine (speed_of_energy hH hg (fun j => (modeDecay_pos hr j).le) ht cap
    (modeDecay_pos hr i) zero).trans_eq ?_
  rw [coupling_abs hW, modeDecay, StripDepth.resistance]
  field_simp
  ring

/-- Sum of the omitted absolute speeds over any finite extension by
m additional modes. The original n velocities can be nonzero. -/
theorem omitted_speeds (hH : 0 ≤ H) (hg : 0 < g) (hW : 0 < W) (hr : 0 < r)
    (ht : 0 ≤ T) (hn : 0 < n) {v : State (Fin (n+m))}
    (cap : energy H g v ≤ g * A^2 / 2) (zero : ∀ i : Fin m, v.2 (Fin.natAdd n i) = 0) :
    (∑ i : Fin m, |(flow H g (π/W) depthMean (modeDecay r) T v).2 (Fin.natAdd n i)|) ≤
      g * |A| / (W*r * (2*(n:ℝ))^2) := by
  have bound := StripDepth.third_tail n m hn
  rw [← Fin.sum_univ_eq_sum_range] at bound
  refine (sum_le_sum fun i _ => odd_speed hH hg hW hr ht cap (zero i)).trans ?_
  simp only [Fin.val_natAdd, Nat.cast_add, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq (by ring)

theorem omitted_at_rest (hH : 0 ≤ H) (hg : 0 < g) (hW : 0 < W) (hr : 0 < r)
    (ht : 0 ≤ T) (hn : 0 < n) (m : ℕ) (A : ℝ) :
    (∑ i : Fin m, |(flow H g (π/W) depthMean (modeDecay r) T (A, 0)).2 (Fin.natAdd n i)|) ≤
      g * |A| / (W*r * (2*(n:ℝ))^2) :=
  omitted_speeds hH hg hW hr ht hn (by simp [energy]) (fun _ => rfl)

/-- Project a longer state, keeping its elevation and its first n speeds. -/
def retained (n m : ℕ) (v : State (Fin (n+m))) : State (Fin n) :=
  (v.1, fun i => v.2 (Fin.castAdd m i))

/-- Contribution of the extra modes to the time derivative of elevation. -/
def feedback (n m : ℕ) (H W : ℝ) (v : State (Fin (n+m))) : ℝ :=
  -H * (π/W) * ∑ i : Fin m, depthMean (Fin.natAdd n i) * v.2 (Fin.natAdd n i)

theorem feedback_bound (hH : 0 ≤ H) (hg : 0 < g) (hW : 0 < W) (hr : 0 < r)
    (ht : 0 ≤ T) (hn : 0 < n) {v : State (Fin (n+m))}
    (cap : energy H g v ≤ g * A^2 / 2) (zero : ∀ i : Fin m, v.2 (Fin.natAdd n i) = 0) :
    |feedback n m H W (flow H g (π/W) depthMean (modeDecay r) T v)| ≤
      8*H*g * |A| / (W^2*r) * (1/(6*(2*(n:ℝ))^3)) := by
  have bound := StripDepth.fourth_tail n m hn
  rw [← Fin.sum_univ_eq_sum_range] at bound
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (by positivity))
  rw [feedback, mul_sum, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_assoc, mul_assoc (-H), abs_mul, abs_mul, abs_neg, abs_of_nonneg hH,
    coupling_abs hW]
  refine (mul_le_mul_of_nonneg_left (odd_speed hH hg hW hr ht cap (zero i))
    (by positivity)).trans_eq ?_
  rw [Fin.val_natAdd, Nat.cast_add]
  field_simp
  ring

theorem retained_deriv (n m : ℕ) (H g W r T : ℝ) (v : State (Fin (n+m))) :
    let X := fun s => flow H g (π/W) depthMean (modeDecay r) s v
    HasDerivAt (fun s => retained n m (X s))
      (generator H g (π/W) depthMean (modeDecay r) (retained n m (X T)) +
        (feedback n m H W (X T), 0)) T := by
  intro X
  have deriv : HasDerivAt (fun s => retained n m (X s))
      (retained n m (generator H g (π/W) depthMean (modeDecay r) (X T))) T := by
    obtain ⟨ha, hu⟩ := rows (flow_deriv H g (π/W) depthMean (modeDecay r) T v)
    exact ha.prodMk (hasDerivAt_pi.mpr fun i => hu (Fin.castAdd m i))
  apply deriv.congr_deriv
  ext i
  · simp only [generator_apply, retained, Prod.fst_add, feedback]
    rw [Fin.sum_univ_add, mul_add]
    rfl
  · simp only [generator_apply, retained, Prod.snd_add, Pi.add_apply, Pi.zero_apply, add_zero]
    rfl

/-- Comparing the first n rows costs only the integrated feedback of
the extra modes. The bound decays like the inverse cube of n. -/
theorem retained_error (hH : 0 ≤ H) (hg : 0 < g) (hW : 0 < W) (hr : 0 < r)
    (ht : 0 ≤ T) (hn : 0 < n) {v : State (Fin (n+m))}
    (cap : energy H g v ≤ g * A^2 / 2) (zero : ∀ i : Fin m, v.2 (Fin.natAdd n i) = 0) :
    let full := flow H g (π/W) depthMean (modeDecay r) T v
    let short := flow H g (π/W) depthMean (modeDecay r) T (retained n m v)
    √(energy H g (retained n m full - short)) ≤
      √(g/2) * (8*H*g * |A| / (W^2*r) * (1/(6*(2*(n:ℝ))^3))) * T := by
  let X := fun s => flow H g (π/W) depthMean (modeDecay r) s v
  let L := 8*H*g * |A| / (W^2*r) * (1/(6*(2*(n:ℝ))^3))
  have hL : 0 ≤ L := by unfold L; positivity
  have force (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      energy H g ((feedback n m H W (X s), 0) : State (Fin n)) ≤ (√(g/2) * L)^2 := by
    have h : |feedback n m H W (X s)| ≤ L := feedback_bound hH hg hW hr hs.1 hn cap zero
    have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at sq
    rw [mul_pow, sq_sqrt (by positivity)]
    simp only [energy, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero, mul_zero, zero_div, add_zero]
    linarith only [mul_le_mul_of_nonneg_left sq hg.le]
  have err := evaluator_error hH hg.le (fun i => (modeDecay_pos hr i).le) ht
    (by positivity : 0 ≤ √(g/2) * L)
    (fun s _ => retained_deriv n m H g W r s v) force (retained n m v)
  simpa only [flow_zero, sub_self, show energy H g (0 : State (Fin n)) = 0 by simp [energy],
    sqrt_zero, zero_add] using err

/-- At either end of the strip this bounds the change in surface level.
The estimate applies at every time up to the first contact with a rim. -/
theorem elevation_error (hH : 0 ≤ H) (hg : 0 < g) (hW : 0 < W) (hr : 0 < r)
    (ht : 0 ≤ T) (hn : 0 < n) {v : State (Fin (n+m))}
    (cap : energy H g v ≤ g * A^2 / 2) (zero : ∀ i : Fin m, v.2 (Fin.natAdd n i) = 0) :
    let full := flow H g (π/W) depthMean (modeDecay r) T v
    let short := flow H g (π/W) depthMean (modeDecay r) T (retained n m v)
    |full.1 - short.1| ≤ 8*H*g * |A| / (W^2*r) * (1/(6*(2*(n:ℝ))^3)) * T := by
  intro full short
  have h := (sqrt_le_sqrt (elevation_le hH g (retained n m full - short))).trans
    (retained_error hH hg hW hr ht hn cap zero)
  rw [show ∀ x : ℝ, g*x^2/2 = g/2*x^2 by intro x; ring,
    sqrt_mul (by positivity), sqrt_sq_eq_abs, mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < √(g/2))).mp h

end
end Water.StripSpeed
