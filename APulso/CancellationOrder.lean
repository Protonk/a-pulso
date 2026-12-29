import APulso.AgreementComparison
import APulso.Cancellation
import APulso.CancellationRate

/-! At the first odd row, each additional vanishing right derivative
fixes one more row at the same point. The difference from the required
value in the next row gives the first surviving derivative. -/

namespace APulso.Agreement
open OddPair Set
open scoped ContDiff
noncomputable section

/-- The sign reversal passes through every order of differentiation. -/
@[simp] theorem jet_neg (m : ℕ) (f : ℝ → ℝ) : jet m (-f) = -jet m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [jet_succ, ih, jet_succ]
    exact funext fun _ => derivWithin.neg

/-- At a point with nonzero upward coefficient, every additional
cancellation is equivalent to one more zero in the rows. -/
theorem Triangular.iff_zero {e c : ℕ → ℝ → ℝ} {d : ℝ → ℝ} {s H t : ℝ}
    {offset : ℕ} (h : Triangular e d c s H offset) (m : ℕ) (ht : t ∈ Ico s H) (hd : d t ≠ 0) :
    (∀ k < m, jet k (e 1) t = 0) ↔ ∀ j ≤ m, e j t = 0 := by
  induction m with
  | zero => simp [h.center]
  | succ m ih =>
    constructor
    · intro vanish
      have lower := ih.mp fun k hk => vanish k (by omega)
      intro j hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · exact lower j (by omega)
      · have last := vanish m (by omega)
        rw [h.leading ht (fun j _ hj => lower j hj)] at last
        exact (mul_eq_zero.mp last).resolve_left (pow_ne_zero _ hd)
    · intro zero k hk
      rw [h.leading ht (fun j _ hj => zero j (by omega)), zero (k+1) hk, mul_zero]

/-- Reverse the sign of every odd row, so the higher neighbor enters
each equation with a positive coefficient. -/
def reversed (a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) := (-1:ℝ)^j * a j t

@[simp] theorem reversed_zero (a : ℕ → ℝ → ℝ) (t : ℝ) :
    reversed a 0 t = a 0 t := by simp [reversed]

@[simp] theorem reversed_one (a : ℕ → ℝ → ℝ) :
    reversed a 1 = -a 1 := by
  ext t
  simp [reversed]

private def gap (a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  reversed a j t - delay j t * a 0 t

private def feedback (j : ℕ) (t : ℝ) := -2 * step t * delay j t

variable {a : ℕ → ℝ → ℝ} {s H t : ℝ}

private theorem gap_zero (a : ℕ → ℝ → ℝ) : gap a 0 = 0 := by
  ext t
  simp [gap]

private theorem gap_one (a : ℕ → ℝ → ℝ) : gap a 1 = reversed a 1 := by
  ext t
  simp [gap]

/-- Differentiating the central factor contributes a multiple of the
first gap, because the central rate is −a₀ + 2d z₁. -/
private theorem gap_law (h : Rows a step 0 s H) (j : ℕ) (x : ℝ) (hx : x ∈ Ico s H) :
    HasDerivWithinAt (gap a (j+1))
      (-rate (j+1) * gap a (j+1) x + step x * (gap a (j+2) x - gap a j x) +
        feedback (j+1) x * gap a 1 x) (Ici x) x := by
  have law := (delay_law j x).hasDerivWithinAt (s := Ici x)
  apply (((h.tail j x hx).const_mul ((-1:ℝ)^(j+1))).sub
    (law.mul (h.head x hx))).congr_deriv
  simp only [gap, reversed, feedback, delay_one, Pi.zero_apply, rate]
  push_cast
  ring

private theorem Rows.gaps (h : Rows a step 0 s H) : Triangular (gap a) step feedback s H := by
  have hd : ContDiff ℝ ∞ step := by unfold step; fun_prop
  exact ⟨hd, fun j => (contDiff_const.mul hd).mul (delay_smooth j), gap_zero a, gap_law h⟩

/-- Each order used below is an actual right derivative. -/
theorem Rows.delay_jet (h : Rows a step 0 s H) (m : ℕ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (jet m (reversed a 1)) (jet (m+1) (reversed a 1) t) (Ici t) t := by
  rw [← gap_one]
  exact h.gaps.jet_rate m 1 t ht

/-- Continuous rows give continuous rates of every finite order. -/
theorem Rows.delay_jet_cont (h : Rows a step 0 s H)
    (ca : ∀ j, ContinuousOn (a j) (Ico s H)) (m : ℕ) :
    ContinuousOn (jet m (reversed a 1)) (Ico s H) := by
  rw [← gap_one]
  exact h.gaps.jet_cont (fun j => ((ca j).const_mul _).sub
    ((delay_smooth j).continuous.continuousOn.mul (ca 0))) m 1

/-- Orders zero through m−1 vanish at the first odd row exactly when
the rows through m take the prescribed multiples of the central value.
The central value may itself be zero. -/
theorem Rows.delay_iff (h : Rows a step 0 s H) (m : ℕ) (ht : t ∈ Ico s H) :
    (∀ k < m, jet k (reversed a 1) t = 0) ↔
      ∀ j ≤ m, reversed a j t = delay j t * a 0 t := by
  rw [← gap_one, h.gaps.iff_zero m ht (by unfold step; positivity)]
  simp only [gap, sub_eq_zero]

/-- After m cancellations, the next discrepancy enters with coefficient d^m. -/
theorem Rows.delay_rate (h : Rows a step 0 s H) (m : ℕ) (ht : t ∈ Ico s H)
    (vanish : ∀ k < m, jet k (reversed a 1) t = 0) :
    jet m (reversed a 1) t = step t ^ m *
      (reversed a (m+1) t - delay (m+1) t * a 0 t) := by
  rw [← gap_one]
  exact h.gaps.leading ht fun j _ hj => sub_eq_zero.mpr ((h.delay_iff m ht).mp vanish j hj)

/-- The first disagreement with the prescribed multiples locates the
exact order of the first nonzero derivative, with order zero included. -/
theorem Rows.delay_exact (h : Rows a step 0 s H) (m : ℕ) (ht : t ∈ Ico s H) :
    ((∀ k < m, jet k (reversed a 1) t = 0) ∧ jet m (reversed a 1) t ≠ 0) ↔
    ((∀ j ≤ m, reversed a j t = delay j t * a 0 t) ∧
      reversed a (m+1) t ≠ delay (m+1) t * a 0 t) := by
  rw [← h.delay_iff m ht]
  apply and_congr_right
  intro vanish
  have hd : step t ≠ 0 := by unfold step; positivity
  rw [h.delay_rate m ht vanish]
  simp [hd, sub_eq_zero]

end
end APulso.Agreement
