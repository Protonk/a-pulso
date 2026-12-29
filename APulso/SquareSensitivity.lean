import APulso.SquareCompletion
import APulso.SquareErrors
import APulso.SquarePacking

/-! Two states may agree on the three rows of a split and differ elsewhere.
A larger common ball and a bound on both third moments control how much
the two instantaneous rates can differ. -/

namespace APulso.SquareSensitivity
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot FourierProducts RelayOrders RelayRoots
open RelayPositive SupplyBound SquareRate SquareRemainder SquarePacking Set
open scoped InnerProductSpace
noncomputable section

variable {u v : State} {D T l M η : ℝ} {k p : Lattice}

private theorem triple (k p : Lattice) (x y z : CVec) :
    |along x (interaction k p y z)| ≤ ‖x‖ * (length p * ‖y‖ * ‖z‖) := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖(-Complex.I * inner ℂ (freq p) y) • projection k z‖ ≤ _
  rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have size : ‖freq p‖ = length p := by
    simp [length, EuclideanSpace.norm_eq, vector, freq, Fin.sum_univ_three, Complex.norm_intCast]
  rw [← size]
  exact mul_le_mul (norm_inner_le_norm ..) (LocalH3.projection_norm ..)
    (norm_nonneg _) (by positivity)

/-- One replacement at a time. The three products each retain two
of the original coefficients. -/
theorem ordered (u : State) (d : Coeffs) (hp : length p ≤ l)
    (hk' : ‖d k‖ ≤ M) (hp' : ‖d p‖ ≤ M) (hq' : ‖d (k-p)‖ ≤ M) :
    |variation u d k p| ≤ l * M *
      (‖u.val (k-p)‖ * ‖u.val p‖ + ‖u.val (k-p)‖ * ‖u.val k‖ +
       ‖u.val p‖ * ‖u.val k‖) := by
  have hp0 : 0 ≤ length p := norm_nonneg _
  have hl : 0 ≤ l := (norm_nonneg _).trans hp
  have hm : 0 ≤ M := (norm_nonneg _).trans hk'
  have add (x y z : CVec) : along x (y + z) = along x y + along x z := by
    simp [along, inner_add_right]
  rw [variation, incoming_eq, add]
  refine (abs_add_le ..).trans ((add_le_add (triple ..)
    ((abs_add_le ..).trans (add_le_add (triple ..) (triple ..)))).trans ?_)
  calc
    _ ≤ M * (l * ‖u.val (k-p)‖ * ‖u.val p‖) +
        (‖u.val k‖ * (l * ‖u.val (k-p)‖ * M) + ‖u.val k‖ * (l * M * ‖u.val p‖)) := by
          gcongr
    _ = _ := by ring

private theorem half (ht : 2 ≤ T) (hl : 1 ≤ l) : l ≤ T * l^2 / 2 := by
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg l)]

private theorem add_back (u v : State) : addKick u (stateDifference v u) = v := by
  apply Subtype.ext
  change u.val + (v.val - u.val) = v.val
  abel

private theorem supply_eq (u v : State) (j : Lattice) :
    supply u (stateDifference v u) j = bilinear v.val v.val j - bilinear u.val u.val j := by
  have eq := congrFun (drive_add u (stateDifference v u) 0) j
  rw [add_back, drive, drive, add_zero, add_zero, Pi.add_apply] at eq
  rw [eq]
  abel

/-- Each changed nonlinear row of a split uses this same bound on its norm. -/
theorem supply_le (ht : 2 ≤ T) (hl : 1 ≤ l) (hu : Z u ≤ D) (hv : Z v ≤ D)
    (same : ∀ j, length j ≤ T * l^2 → u.val j = v.val j)
    (j : Lattice) (hj : length j ≤ l) :
    ‖supply u (stateDifference v u) j‖ ≤ 16 * D / (T^3 * l^5) := by
  have ht' : 0 < T := by linarith
  have hl' := zero_lt_one.trans_le hl
  have hd := (Z_nn u).trans hu
  have lo : T * l^2 / 2 ≤ T * l^2 - length j := by linarith [half ht hl]
  have inside : length j < T * l^2 := sub_pos.mp ((by positivity : 0 < T * l^2 / 2).trans_le lo)
  rw [supply_eq, norm_sub_rev]
  refine (SquareCompletion.diameter inside hu hv same).trans ?_
  calc
    _ ≤ 2 * l * D / (T * l^2 / 2)^3 := by
      have nj : 0 ≤ length j := norm_nonneg _
      gcongr
    _ = _ := by field_simp; ring

private theorem off (ht : 2 ≤ T) (hl : 1 ≤ longest (k,p))
    (same : ∀ j, length j ≤ T * longest (k,p)^2 → u.val j = v.val j) :
    Off (stateDifference v u) k p := by
  have row (j) (hj : length j ≤ longest (k,p)) : (stateDifference v u).val j = 0 := by
    have h : length j ≤ T * longest (k,p)^2 := by linarith [half ht hl]
    change v.val j - u.val j = 0
    rw [same j h, sub_self]
  exact ⟨row _ (le_max_left ..), row _ ((le_max_right ..).trans (le_max_right ..)),
    row _ ((le_max_left ..).trans (le_max_right ..))⟩

/-- Both orders of a single split are charged together. The common force
is arbitrary. -/
theorem edge (g : Coeffs) (ht : 2 ≤ T) (hl : 1 ≤ longest (k,p))
    (hu : Z u ≤ D) (hv : Z v ≤ D)
    (same : ∀ j, length j ≤ T * longest (k,p)^2 → u.val j = v.val j) :
    |adjustment u g k p - adjustment v g k p| ≤
      32 * D / T^3 * SquareErrors.weight u (k,p) := by
  have eq := adjustment_add u g (off ht hl same)
  rw [add_back] at eq
  rw [eq, sub_add_cancel_left, abs_neg, change, abs_mul,
    abs_of_nonneg (show 0 ≤ length k from norm_nonneg _)]
  have hk : length k ≤ longest (k,p) := le_max_left ..
  have hp : length p ≤ longest (k,p) := (le_max_right ..).trans (le_max_right ..)
  have hq : length (k-p) ≤ longest (k,p) := (le_max_left ..).trans (le_max_right ..)
  have h := supply_le ht hl hu hv same
  have a := ordered u _ hp (h _ hk) (h _ hp) (h _ hq)
  have b := ordered u _ hq (h _ hk) (h _ hq) (by rw [sub_sub_cancel]; exact h _ hp)
  rw [sub_sub_cancel] at b
  refine (mul_le_mul hk ((abs_add_le ..).trans (add_le_add a b))
    (abs_nonneg _) (zero_le_one.trans hl)).trans ?_
  have ht' : 0 < T := by linarith
  have hl' := zero_lt_one.trans_le hl
  unfold SquareErrors.weight
  dsimp only
  field_simp
  ring_nf
  exact le_rfl

theorem same_c (ht : 2 ≤ T) (hl : 1 ≤ longest (k,p))
    (same : ∀ j, length j ≤ T * longest (k,p)^2 → u.val j = v.val j) :
    c u (k,p) = c v (k,p) := by
  have eq := contribution_add u (off ht hl same)
  rw [add_back] at eq
  exact eq.symm

/-- The denominator and heat rate are unchanged. A strict score test
therefore controls the split's relative rate. -/
theorem relative (g : Coeffs) (ht : 2 ≤ T) (hl : 1 ≤ longest (k,p))
    (hu : Z u ≤ D) (hv : Z v ≤ D)
    (same : ∀ j, length j ≤ T * longest (k,p)^2 → u.val j = v.val j)
    (pos : 0 < c u (k,p)) (score : 32 * D / T^3 * SquareErrors.weight u (k,p) < η * c u (k,p)) :
    |adjustment u g k p / c u (k,p) - adjustment v g k p / c v (k,p)| < η := by
  rw [← same_c ht hl same, ← sub_div, abs_div, abs_of_pos pos]
  exact (div_lt_iff₀ pos).mpr ((edge g ht hl hu hv same).trans_lt score)

/-- The logarithmic rate of one positive contribution along two motions.
The estimate does not assume that the finite records agree at nearby dates. -/
theorem single {U V : ℝ → State} {f g : ℝ → Coeffs} {a b a' b' t : ℝ}
    (arc : Arc U f a b) (arc' : Arc V g a' b')
    (date : t ∈ Ico a b) (date' : t ∈ Ico a' b') (force : f t = g t)
    (ht : 2 ≤ T) (hl : 1 ≤ longest (k,p)) (hu : Z (U t) ≤ D) (hv : Z (V t) ≤ D)
    (same : ∀ j, length j ≤ T * longest (k,p)^2 → (U t).val j = (V t).val j)
    (pos : 0 < c (U t) (k,p))
    (score : 32 * D / T^3 * SquareErrors.weight (U t) (k,p) < η * c (U t) (k,p)) :
    |derivWithin (fun r => Real.log (c (U r) (k,p))) (Ici t) t -
      derivWithin (fun r => Real.log (c (V r) (k,p))) (Ici t) t| < η := by
  have pos' : 0 < c (V t) (k,p) := (same_c ht hl same) ▸ pos
  have du := (contribution_rate arc date k p).log pos.ne'
  have dv := (contribution_rate arc' date' k p).log pos'.ne'
  rw [du.derivWithin (uniqueDiffWithinAt_Ici t), dv.derivWithin (uniqueDiffWithinAt_Ici t),
    ← force, sub_div, sub_div, mul_div_cancel_right₀ _ pos.ne', mul_div_cancel_right₀ _ pos'.ne',
    sub_sub_sub_cancel_right]
  exact relative (f t) ht hl hu hv same pos score

private theorem shorten {e : Order} (g : Coeffs)
    (ends : short e = p ∧ e.1 = k) (ht : 2 ≤ T) (hl : 1 ≤ longest e)
    (hu : Z u ≤ D) (hv : Z v ≤ D)
    (same : ∀ j, length j ≤ T * longest e^2 → u.val j = v.val j)
    (pos : 0 < c u e) (score : 32 * D / T^3 * SquareErrors.weight u e < η * c u e) :
    0 < c u (k,p) ∧ 0 < c v (k,p) ∧
      |adjustment u g k p / c u (k,p) - adjustment v g k p / c v (k,p)| < η := by
  have eq (a : State) : adjustment a g k p = adjustment a g e.1 e.2 := by
    rw [← ends.1, ← ends.2]
    rcases short_cases e with h|h <;> simp [adjustment, h.1, add_comm]
  have ce (a : State) : c a (k,p) = c a e := by
    rw [← ends.1, ← ends.2, ← c_short]
  rw [eq, eq, ce, ce]
  exact ⟨pos, (same_c ht hl same) ▸ pos, relative g ht hl hu hv same pos score⟩

private theorem alternate {a b c d a' b' c' d' : ℝ}
    (ha : |a - a'| < η) (hb : |b - b'| < η)
    (hc : |c - c'| < η) (hd : |d - d'| < η) :
    |(a+b-c-d) - (a'+b'-c'-d')| < 4 * η := by
  simp only [abs_lt] at *
  constructor <;> linarith

/-- Compare the four corrections at a pair of states, before requiring
any motion. Positivity transfers to both shorter-input representations. -/
theorem four_states (s : Square) (g : Coeffs)
    (ht : 2 ≤ T) (hu : Z u ≤ D) (hv : Z v ≤ D)
    (hl : ∀ e ∈ s.edges, 1 ≤ longest e)
    (same : ∀ e ∈ s.edges, ∀ j, length j ≤ T * longest e^2 → u.val j = v.val j)
    (pos : ∀ e ∈ s.edges, 0 < c u e)
    (score : ∀ e ∈ s.edges, 32 * D / T^3 * SquareErrors.weight u e < η * c u e) :
    (∀ {e p k}, short e = p ∧ e.1 = k → e ∈ s.edges → 0 < c u (k,p) ∧ 0 < c v (k,p)) ∧
      |balance u g s.p₁ s.p₂ s.k₁ s.k₂ - balance v g s.p₁ s.p₂ s.k₁ s.k₂| < 4 * η := by
  have step {e p k} (ends : short e = p ∧ e.1 = k) (he : e ∈ s.edges) :=
    shorten g ends ht (hl e he) hu hv (same e he) (pos e he) (score e he)
  refine ⟨fun ends he => ⟨(step ends he).1,(step ends he).2.1⟩, ?_⟩
  exact alternate (step s.h₁₁ (by simp [Square.edges])).2.2 (step s.h₂₂ (by simp [Square.edges])).2.2
    (step s.h₁₂ (by simp [Square.edges])).2.2 (step s.h₂₁ (by simp [Square.edges])).2.2

/-- The two motions need only have the same force *at* the comparison date.
The heat term in (68) is the same integer, and the four contributions stay
positive on both sides. -/
theorem four {U V : ℝ → State} {f g : ℝ → Coeffs} {a b a' b' t : ℝ}
    (s : Square) (arc : Arc U f a b) (arc' : Arc V g a' b')
    (date : t ∈ Ico a b) (date' : t ∈ Ico a' b') (force : f t = g t)
    (ht : 2 ≤ T) (hu : Z (U t) ≤ D) (hv : Z (V t) ≤ D)
    (hl : ∀ e ∈ s.edges, 1 ≤ longest e)
    (same : ∀ e ∈ s.edges, ∀ j, length j ≤ T * longest e^2 → (U t).val j = (V t).val j)
    (pos : ∀ e ∈ s.edges, 0 < c (U t) e)
    (score : ∀ e ∈ s.edges, 32 * D / T^3 * SquareErrors.weight (U t) e < η * c (U t) e) :
    |derivWithin (fun r => Real.log (ratio (U r) s.p₁ s.p₂ s.k₁ s.k₂)) (Ici t) t -
      derivWithin (fun r => Real.log (ratio (V r) s.p₁ s.p₂ s.k₁ s.k₂)) (Ici t) t| < 4 * η := by
  obtain ⟨step, bound⟩ := four_states s (f t) ht hu hv hl same pos score
  have h11 := step s.h₁₁ (by simp [Square.edges])
  have h22 := step s.h₂₂ (by simp [Square.edges])
  have h12 := step s.h₁₂ (by simp [Square.edges])
  have h21 := step s.h₂₁ (by simp [Square.edges])
  have du := log_ratio_rate arc date h11.1 h22.1 h12.1 h21.1
  have dv := log_ratio_rate arc' date' h11.2 h22.2 h12.2 h21.2
  rw [du.derivWithin (uniqueDiffWithinAt_Ici t), dv.derivWithin (uniqueDiffWithinAt_Ici t),
    ← force, add_sub_add_left_eq_sub]
  exact bound

end
end APulso.SquareSensitivity
