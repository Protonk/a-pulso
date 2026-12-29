import APulso.SquarePacking

/-! Weights for a block of actual splits in (59). The shorter input
uses the first moment. Its partner and the output use the third. -/

namespace APulso.SquareWeights
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime RelayOrders RelayPositive RelayRoots RelayInterval SquarePacking
noncomputable section

def y (x : State) (k : Lattice) := Real.sqrt (length k) * ‖x.val k‖

def w (x : State) (k : Lattice) := Real.sqrt (length k ^ 3) * ‖x.val k‖

theorem y_nonneg (x : State) (k : Lattice) : 0 ≤ y x k :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

theorem w_nonneg (x : State) (k : Lattice) : 0 ≤ w x k :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

theorem y_sq (x : State) (k : Lattice) : y x k ^ 2 = length k * ‖x.val k‖ ^ 2 := by
  rw [y, mul_pow, Real.sq_sqrt (show 0 ≤ length k from norm_nonneg _)]

theorem w_sq (x : State) (k : Lattice) : w x k ^ 2 = length k ^ 3 * ‖x.val k‖ ^ 2 := by
  rw [w, mul_pow, Real.sq_sqrt (pow_nonneg (show 0 ≤ length k from norm_nonneg _) _)]

theorem y_sum (x : State) (F : Finset Lattice) : (∑ k ∈ F, y x k ^ 2) ≤ X x := by
  simp only [y_sq]
  exact ((X_sum x).summable.sum_le_tsum F
    (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))).trans_eq (X_sum x).tsum_eq

theorem w_sum (x : State) (F : Finset Lattice) : (∑ k ∈ F, w x k ^ 2) ≤ Z x := by
  simp only [w_sq]
  exact ((Z_sum x).summable.sum_le_tsum F
    (fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (sq_nonneg _))).trans_eq
      (Z_sum x).tsum_eq

variable {x : State} {Q : Set Lattice} {G : Finset Order} {e : Order} {L α r P : ℝ}

theorem short_one (h : Kept x Q G L α) (he : e ∈ G) : 1 ≤ length (short e) := by
  have pos := h.positive e he
  rw [c_short] at pos
  exact frequency_gap (RelayPositive.distinct pos).2.1

theorem longest_one (h : Kept x Q G L α) (he : e ∈ G) : 1 ≤ longest e :=
  (frequency_gap (RelayPositive.distinct (h.positive e he)).1).trans (le_max_left _ _)

/-- The longer input is at least half the longest length. -/
theorem longest_le_other (e : Order) : longest e ≤ 2 * length (other e) := by
  have eq : vector e.1 = vector (short e) + vector (other e) := by
    ext i
    fin_cases i <;> simp [vector, other]
  have out : length e.1 ≤ length (short e) + length (other e) := by
    unfold length
    rw [eq]
    exact norm_add_le _ _
  rw [two_mul]
  refine max_le (out.trans (add_le_add (short_le e) le_rfl)) ?_
  have le := le_add_of_nonneg_right (a := length (other e))
    (show 0 ≤ length (other e) from norm_nonneg _)
  rcases short_cases e with a|a
  · rw [← a.2, ← a.1]
    exact max_le le ((short_le e).trans le)
  rw [← a.1, ← a.2]
  exact max_le ((short_le e).trans le) le

private theorem scalar {k q : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (upper : k ≤ 2*r) (lower : r ≤ 2*q) :
    r * (2*k^2) ≤ 8 * Real.sqrt (k^3) * Real.sqrt (q^3) := by
  have h : r^2*k ≤ 16*q^3 := by
    calc
      _ ≤ r^2 * (2*r) := mul_le_mul_of_nonneg_left upper (sq_nonneg _)
      _ = 2*r^3 := by ring
      _ ≤ 2*(2*q)^3 := by gcongr
      _ = _ := by ring
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, Real.sq_sqrt (pow_nonneg hk 3),
    Real.sq_sqrt (pow_nonneg hq 3)]
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hk 3)]

private theorem both_orders (x : State) (e : Order) : |c x e| ≤
    2 * length e.1 ^ 2 * (‖x.val (short e)‖ * ‖x.val e.1‖ * ‖x.val (other e)‖) := by
  rw [c_short]
  apply (RelayVertices.contribution_le x (e.1,short e)).trans
  have h := add_le_add (ReturnQuota.at_output x e.1 (short e))
    (ReturnQuota.at_output x e.1 (e.1-short e))
  rw [sub_sub_cancel] at h
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg
    (show 0 ≤ length e.1 from norm_nonneg _) (norm_nonneg (x.val e.1)))).trans_eq ?_
  unfold other
  ring

/-- Use each ordered term's bound at the output. The two factors w
are unnormalized, so no division by Z is required. -/
theorem block (h : Kept x Q G L α) (he : e ∈ G) (hr : 0 ≤ r) (hp : 0 ≤ P)
    (lower : r ≤ longest e) (upper : longest e < 2*r) (small : P ≤ length (short e)) :
    r * Real.sqrt P * c x e ≤ 8 * y x (short e) * w x e.1 * w x (other e) := by
  have cost := both_orders x e
  rw [abs_of_pos (h.positive e he)] at cost
  have size := scalar hr (show 0 ≤ length e.1 from norm_nonneg _)
    (show 0 ≤ length (other e) from norm_nonneg _)
    ((le_max_left _ _).trans upper.le) (lower.trans (longest_le_other e))
  have magnitude := (Real.sqrt_le_sqrt_iff (hp.trans small)).mpr small
  have le := mul_le_mul size magnitude (Real.sqrt_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ r * Real.sqrt P)).trans ?_
  let a := ‖x.val (short e)‖ * ‖x.val e.1‖ * ‖x.val (other e)‖
  calc
    _ = r * (2 * length e.1 ^ 2) * Real.sqrt P * a := by unfold a; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right le (by unfold a; positivity : 0 ≤ a)).trans_eq
      (by unfold a y w; ring)

end
end APulso.SquareWeights
