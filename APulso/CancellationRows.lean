import APulso.CancellationOrder

/-! Cancellation at any positive row. Fix the row n+1. Each successive
vanishing order fixes one higher row as a linear expression in rows
zero through n. The expressions use only the values at a single point. -/

namespace APulso.Agreement
open OddPair Set
open scoped ContDiff
noncomputable section

variable {a b : ℕ → ℝ → ℝ} {s H t : ℝ} {n : ℕ}

private theorem reversed_head (h : Rows a step 0 s H) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (reversed a 0)
      (-reversed a 0 t + 2 * step t * reversed a 1 t) (Ici t) t := by
  simpa [show reversed a 0 = a 0 from funext (reversed_zero a), sub_eq_add_neg] using h.head t ht

private theorem reversed_tail (h : Rows a step 0 s H) (i : ℕ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (reversed a (i+1))
      (-rate (i+1) * reversed a (i+1) t +
        step t * (reversed a (i+2) t - reversed a i t)) (Ici t) t := by
  apply ((h.tail i t ht).const_mul ((-1:ℝ)^(i+1))).congr_deriv
  simp only [reversed, Pi.zero_apply]
  ring

private theorem smooth_step : ContDiff ℝ ∞ step := by unfold step; fun_prop

/-- Linear expressions in the lower rows with smooth coefficients. -/
private inductive Block (n : ℕ) where
  | zero
  | row (i : ℕ) (hi : i ≤ n)
  | add (u v : Block n)
  | mul (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (u : Block n)

namespace Block

private def eval : Block n → (ℕ → ℝ → ℝ) → ℝ → ℝ
  | .zero, _, _ => 0
  | .row i _, a, t => reversed a i t
  | .add u v, a, t => u.eval a t + v.eval a t
  | .mul f _ u, a, t => f t * u.eval a t

private theorem eval_congr (u : Block n) (same : ∀ i ≤ n, a i t = b i t) :
    u.eval a t = u.eval b t := by
  induction u with
  | zero => rfl
  | row i hi => simp only [eval, reversed, same i hi]
  | add _ _ x y => simp only [eval, x, y]
  | mul _ _ _ x => simp only [eval, x]

private theorem eval_cont (u : Block n) (ca : ∀ i, ContinuousOn (a i) (Ico s H)) :
    ContinuousOn (u.eval a) (Ico s H) := by
  induction u with
  | zero => exact continuousOn_const
  | row i hi => exact (ca i).const_mul _
  | add _ _ x y => exact x.add y
  | mul _ hf _ x => exact hf.continuous.continuousOn.mul x

private def upper (n i : ℕ) : Block n :=
  if hi : i+1 ≤ n then .row (i+1) hi else .zero

private def edge (n i : ℕ) : ℝ := if i = n then 1 else 0

private theorem split_upper {i : ℕ} (hi : i ≤ n) :
    reversed a (i+1) t = (upper n i).eval a t + edge n i * reversed a (n+1) t := by
  rcases lt_or_eq_of_le hi with h | rfl
  · simp [upper, edge, eval, h.ne, show i+1 ≤ n from h]
  · simp [upper, edge, eval]

/-- Differentiate with the term from row n+1 set aside. The central
equation accounts for reflection even when n=0. -/
private def advance : Block n → Block n
  | .zero => .zero
  | .row 0 hi => .add (.mul (fun _ => -1) contDiff_const (.row 0 hi))
      (.mul (fun t => 2 * step t) (contDiff_const.mul smooth_step) (upper n 0))
  | .row (i+1) hi => .add (.mul (fun _ => -rate (i+1)) contDiff_const (.row (i+1) hi))
      (.mul step smooth_step (.add (upper n (i+1))
        (.mul (fun _ => -1) contDiff_const (.row i (by omega)))))
  | .add u v => .add u.advance v.advance
  | .mul f hf u => .add (.mul (deriv f) (ContDiff.deriv' (by simpa using hf)) u)
      (.mul f hf u.advance)

/-- Coefficient of row n+1 in the derivative. -/
private def omitted : Block n → ℝ → ℝ
  | .zero, _ => 0
  | .row 0 _, t => 2 * step t * edge n 0
  | .row (i+1) _, t => step t * edge n (i+1)
  | .add u v, t => u.omitted t + v.omitted t
  | .mul f _ u, t => f t * u.omitted t

private theorem omitted_smooth (u : Block n) : ContDiff ℝ ∞ u.omitted := by
  induction u with
  | zero => exact contDiff_const
  | row i hi =>
    cases i with
    | zero => exact (contDiff_const.mul smooth_step).mul contDiff_const
    | succ i => exact smooth_step.mul contDiff_const
  | add _ _ x y => exact x.add y
  | mul _ hf _ x => exact hf.mul x

private theorem law (u : Block n) (h : Rows a step 0 s H) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (u.eval a)
      (u.advance.eval a t + u.omitted t * reversed a (n+1) t) (Ici t) t := by
  induction u with
  | zero => simpa [advance, omitted, eval] using hasDerivWithinAt_const t (Ici t) (0:ℝ)
  | row i hi =>
    cases i with
    | zero =>
      apply (reversed_head h ht).congr_deriv
      simp only [advance, omitted, eval]
      rw [split_upper hi]
      ring
    | succ i =>
      apply (reversed_tail h i ht).congr_deriv
      simp only [advance, omitted, eval]
      rw [split_upper hi]
      ring
  | add _ _ x y =>
    apply (x.add y).congr_deriv
    simp only [advance, omitted, eval]
    ring
  | mul f hf u x =>
    apply (((hf.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt).mul x).congr_deriv
    simp only [advance, omitted, eval]
    ring

end Block

/-- Start below the target, set the target to zero, then solve each
successive row equation for the upper neighbor using the lower block. -/
private def predict (n : ℕ) : ℕ → Block n
  | 0 => .row n le_rfl
  | 1 => .zero
  | j+2 => .add (predict n j) (.mul (fun t => 4 * Real.exp t)
      (contDiff_const.mul Real.contDiff_exp) (.add (predict n (j+1)).advance
        (.mul (fun _ => rate (n+j+1)) contDiff_const (predict n (j+1)))))

/-- Predicted signed row n+j when the target is n+1. Only the rows
zero through n at the given point enter this value. -/
def prediction (n j : ℕ) (a : ℕ → ℝ → ℝ) (t : ℝ) := (predict n j).eval a t

theorem prediction_congr (n j : ℕ) (same : ∀ i ≤ n, a i t = b i t) :
    prediction n j a t = prediction n j b t := (predict n j).eval_congr same

@[simp] theorem prediction_zero (n : ℕ) (a : ℕ → ℝ → ℝ) (t : ℝ) :
    prediction n 0 a t = reversed a n t := rfl

@[simp] theorem prediction_one (n : ℕ) (a : ℕ → ℝ → ℝ) (t : ℝ) :
    prediction n 1 a t = 0 := rfl

@[simp] theorem prediction_two (n : ℕ) (a : ℕ → ℝ → ℝ) (t : ℝ) :
    prediction n 2 a t = reversed a n t := by
  simp [prediction, predict, Block.eval, Block.advance]

private theorem prediction_step (n j : ℕ) (a : ℕ → ℝ → ℝ) (t : ℝ) :
    step t * (prediction n (j+2) a t - prediction n j a t) =
      (predict n (j+1)).advance.eval a t + rate (n+j+1) * prediction n (j+1) a t := by
  simp only [prediction, predict, Block.eval, step, Real.exp_neg]
  field_simp
  ring

/-- The lower block at the first target consists of the single central row. -/
private theorem Block.center_mul (u : Block 0) (a : ℕ → ℝ → ℝ) (t : ℝ) :
    u.eval a t = u.eval 1 t * a 0 t := by
  induction u with
  | zero => simp [Block.eval]
  | row i hi => simp [Block.eval, show i = 0 by omega]
  | add _ _ x y => simp only [Block.eval, x, y, add_mul]
  | mul _ _ _ x => simp only [Block.eval, x, mul_assoc]

private theorem Block.center_law (u : Block 0) (t : ℝ) :
    HasDerivAt (u.eval 1) (u.advance.eval 1 t + u.eval 1 t) t := by
  induction u with
  | zero => simpa [Block.eval, Block.advance] using hasDerivAt_const t (0:ℝ)
  | row i hi =>
    obtain rfl : i = 0 := by omega
    apply (hasDerivAt_const t (reversed 1 0 t)).congr_deriv
    simp [Block.eval, Block.advance, Block.upper]
  | add _ _ x y =>
    apply (x.add y).congr_deriv
    simp only [Block.eval, Block.advance]
    ring
  | mul _ hf _ x =>
    apply (((hf.differentiable (by simp) t).hasDerivAt).mul x).congr_deriv
    simp only [Block.eval, Block.advance]
    ring

private theorem prediction_center (j : ℕ) : prediction 0 j 1 = delay j := by
  induction j using Nat.twoStepInduction with
  | zero => ext t; simp
  | one => ext t; simp
  | more j ih ih' =>
    ext t
    have ht := ((predict 0 (j+1)).center_law t).deriv
    change deriv (prediction 0 (j+1) 1) t =
      (predict 0 (j+1)).advance.eval 1 t + prediction 0 (j+1) 1 t at ht
    rw [ih'] at ht
    have h := prediction_step 0 j 1 t
    rw [ih, ih', Nat.zero_add, rate] at h
    push_cast at h
    apply mul_left_cancel₀ (show step t ≠ 0 by unfold step; positivity)
    linear_combination h + (delay_law j t).deriv - ht

theorem prediction_first (j : ℕ) (a : ℕ → ℝ → ℝ) (t : ℝ) :
    prediction 0 j a t = delay j t * a 0 t := by
  rw [← prediction_center]
  exact (predict 0 j).center_mul a t

/-- At higher targets, the second rate also reads the row two below. -/
theorem prediction_three (n : ℕ) (a : ℕ → ℝ → ℝ) (t : ℝ) :
    prediction (n+1) 3 a t =
      4 * Real.exp t * (4 * ((n:ℝ)+2) * reversed a (n+1) t) - reversed a n t := by
  simp [prediction, predict, Block.advance, Block.eval, Block.upper, rate, step, Real.exp_neg]
  field_simp
  ring

private theorem prediction_law (h : Rows a step 0 s H) (n j : ℕ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (prediction n (j+1) a)
      (-rate (n+j+1) * prediction n (j+1) a t +
        step t * (prediction n (j+2) a t - prediction n j a t) +
        (predict n (j+1)).omitted t * reversed a (n+1) t) (Ici t) t := by
  apply ((predict n (j+1)).law h ht).congr_deriv
  rw [prediction_step]
  ring

private def discrepancy (n : ℕ) (a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  reversed a (n+j) t - prediction n j a t

private theorem discrepancy_one (n : ℕ) (a : ℕ → ℝ → ℝ) :
    discrepancy n a 1 = reversed a (n+1) := by
  ext t
  simp only [discrepancy, prediction_one, sub_zero]

private theorem Rows.discrepancies (h : Rows a step 0 s H) (n : ℕ) :
    Triangular (discrepancy n a) step (fun j => -(predict n j).omitted) s H n := by
  refine ⟨smooth_step, fun j => (predict n j).omitted_smooth.neg, ?_, ?_⟩
  · ext t
    simp [discrepancy]
  · intro j x hx
    apply ((reversed_tail h (n+j) hx).sub (prediction_law h n j hx)).congr_deriv
    simp only [discrepancy, Pi.neg_apply, prediction_one, sub_zero, Nat.add_comm (j+1) n,
      Nat.add_assoc]
    ring

/-- Every order of the signed target row is an actual right derivative. -/
theorem Rows.predict_jet (h : Rows a step 0 s H) (n m : ℕ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (jet m (reversed a (n+1)))
      (jet (m+1) (reversed a (n+1)) t) (Ici t) t := by
  rw [← discrepancy_one]
  exact (h.discrepancies n).jet_rate m 1 t ht

theorem Rows.predict_jet_cont (h : Rows a step 0 s H)
    (ca : ∀ j, ContinuousOn (a j) (Ico s H)) (n m : ℕ) :
    ContinuousOn (jet m (reversed a (n+1))) (Ico s H) := by
  rw [← discrepancy_one]
  exact (h.discrepancies n).jet_cont (fun j =>
    ((ca (n+j)).const_mul _).sub ((predict n j).eval_cont ca)) m 1

/-- Vanishing through order m−1 at row n+1 is equivalent to matching
each predicted value through row n+m, including the target when m≥1. -/
theorem Rows.predict_iff (h : Rows a step 0 s H) (n m : ℕ) (ht : t ∈ Ico s H) :
    (∀ k < m, jet k (reversed a (n+1)) t = 0) ↔
      ∀ j ≤ m, reversed a (n+j) t = prediction n j a t := by
  rw [← discrepancy_one, (h.discrepancies n).iff_zero m ht (by unfold step; positivity)]
  simp only [discrepancy, sub_eq_zero]

/-- The discrepancy at row n+m+1 enters order m with coefficient d^m. -/
theorem Rows.predict_rate (h : Rows a step 0 s H) (n m : ℕ) (ht : t ∈ Ico s H)
    (vanish : ∀ k < m, jet k (reversed a (n+1)) t = 0) :
    jet m (reversed a (n+1)) t = step t ^ m *
      (reversed a (n+m+1) t - prediction n (m+1) a t) := by
  rw [← discrepancy_one]
  exact (h.discrepancies n).leading ht fun j _ hj =>
    sub_eq_zero.mpr ((h.predict_iff n m ht).mp vanish j hj)

theorem Rows.predict_exact (h : Rows a step 0 s H) (n m : ℕ) (ht : t ∈ Ico s H) :
    ((∀ k < m, jet k (reversed a (n+1)) t = 0) ∧ jet m (reversed a (n+1)) t ≠ 0) ↔
    ((∀ j ≤ m, reversed a (n+j) t = prediction n j a t) ∧
      reversed a (n+m+1) t ≠ prediction n (m+1) a t) := by
  rw [← h.predict_iff n m ht]
  apply and_congr_right
  intro vanish
  have hd : step t ≠ 0 := by unfold step; positivity
  rw [h.predict_rate n m ht vanish]
  simp [hd, sub_eq_zero]

end
end APulso.Agreement
