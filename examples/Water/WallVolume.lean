import Water.Wall

/-!
# Volume under the reflected surface

Let V be the time integral of a continuous discharge, zero before launch.
At a fixed date, shift each copy of V by the travel time aℓ and k time
steps. Differentiate the sum of the transported copies with respect to
the path length ℓ. Only the instantaneous contribution multiplies q.
The other coefficients multiply averages over a time step.

The coefficient relation in `transport_deriv` is a hypothesis. It can
be read from the generating function in the lab edition at 30e34ed, examples/freeboard/wall.md.
The last retained lag must reach back to or before launch.
-/

open Finset Set
noncomputable section
namespace Water.WallVolume

variable {V q : ℝ → ℝ} {t a Δ ℓ : ℝ} {n : ℕ}

/-- The date seen by the kth coefficient at distance ℓ. -/
def date (t a Δ ℓ : ℝ) (k : ℕ) := t - a*ℓ - k*Δ

/-- The past-step mean when V is a primitive of discharge. -/
def mean (V : ℝ → ℝ) (Δ s : ℝ) := (V s - V (s-Δ)) / Δ

/-- G(0)=0, G(k+1) is the kth coefficient of the memory factor. -/
theorem summation (G v : ℕ → ℝ) (start : G 0 = 0) (stop : v n = 0) (Δ : ℝ) :
    (∑ k ∈ range n, (G k - G (k+1)) / Δ * v k) =
    -∑ k ∈ range n, G (k+1) * ((v k - v (k+1)) / Δ) := by
  have s := sum_range_sub' (fun k => G k * v k / Δ) n
  simp only [stop, start, mul_zero, zero_mul, zero_div, sub_zero] at s
  rw [eq_neg_iff_add_eq_zero, ← sum_add_distrib, ← s]
  exact sum_congr rfl fun k _ => by ring

def transport (n : ℕ) (V : ℝ → ℝ) (P : ℕ → ℝ → ℝ) (t a Δ ℓ : ℝ) :=
  ∑ k ∈ range n, P k ℓ * V (date t a Δ ℓ k)

def drop (n : ℕ) (q V : ℝ → ℝ) (P G : ℕ → ℝ → ℝ) (t a Δ ℓ : ℝ) :=
  ∑ k ∈ range n, (a * P k ℓ * q (date t a Δ ℓ k) +
    G (k+1) ℓ * mean V Δ (date t a Δ ℓ k))

theorem transport_deriv {P G : ℕ → ℝ → ℝ}
    (primitive : ∀ s, HasDerivAt V (q s) s)
    (coeff : ∀ k < n, HasDerivAt (P k) ((G k ℓ - G (k+1) ℓ) / Δ) ℓ)
    (start : G 0 ℓ = 0) (stop : V (date t a Δ ℓ n) = 0) :
    HasDerivAt (transport n V P t a Δ) (-(drop n q V P G t a Δ ℓ)) ℓ := by
  have d (k : ℕ) : HasDerivAt (fun x => date t a Δ x k) (-a) ℓ := by
    unfold date
    simpa using (((hasDerivAt_id' ℓ).const_mul a).const_sub t).sub_const (k*Δ)
  have p (k) (hk : k ∈ range n) := (coeff k (mem_range.mp hk)).fun_mul
    ((primitive _).comp ℓ (d k))
  apply (HasDerivAt.fun_sum p).congr_deriv
  simp only [Function.comp_apply, drop, sum_add_distrib]
  rw [summation (fun k => G k ℓ) (fun k => V (date t a Δ ℓ k)) start stop Δ]
  rw [neg_add, add_comm, ← sum_neg_distrib, ← sum_neg_distrib,
    ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [mean, show date t a Δ ℓ (k+1) = date t a Δ ℓ k - Δ by
    simp only [date, Nat.cast_add, Nat.cast_one]
    ring]
  ring

/-- Two distances from the outlet, with even reflections at the
sealed wall and odd-numbered half trips as centres. -/
def pair (D : ℝ → ℝ) (W : ℝ) (m : ℕ) (x : ℝ) :=
  D ((2*m+1)*W - x) + D ((2*m+1)*W + x)

theorem pair_volume {F D : ℝ → ℝ} {W : ℝ} (hW : 0 ≤ W) (m : ℕ)
    (der : ∀ l ≥ 0, HasDerivAt F (-(D l)) l)
    (cont : Continuous D) :
    (∫ x in (0:ℝ)..W, pair D W m x) = F (2*m*W) - F (2*(↑(m+1) : ℝ)*W) := by
  let L := (2*(m : ℝ)+1)*W
  let f := fun x => F (L-x) - F (L+x)
  have df (x : ℝ) (hx : x ∈ Icc 0 W) : HasDerivAt f (pair D W m x) x := by
    have h : W ≤ L := by unfold L; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hW]
    have left := (der (L-x) (sub_nonneg.mpr (hx.2.trans h))).comp x ((hasDerivAt_id' x).const_sub L)
    have right := (der (L+x) (add_nonneg (hW.trans h) hx.1)).comp x ((hasDerivAt_id' x).const_add L)
    apply (left.fun_sub right).congr_deriv
    unfold pair L
    ring
  have cp : Continuous (pair D W m) :=
    (cont.comp (continuous_const.sub continuous_id')).add
      (cont.comp (continuous_const.add continuous_id'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hW
    (fun x hx => (df x hx).continuousAt.continuousWithinAt)
    (fun x hx => df x (Ioo_subset_Icc_self hx)) (cp.intervalIntegrable _ _)]
  simp only [f, L, sub_zero, add_zero, sub_self, Nat.cast_add, Nat.cast_one]
  congr 2 <;> ring

/-- With the last round trip still beyond the release, integrating
the drops counts the entire released volume exactly once. -/
theorem volume {F D : ℝ → ℝ} {W : ℝ} (hW : 0 ≤ W)
    (der : ∀ l ≥ 0, HasDerivAt F (-(D l)) l)
    (cont : Continuous D) (stop : F (2*n*W) = 0) :
    (∑ m ∈ range n, ∫ x in (0:ℝ)..W, pair D W m x) = F 0 := by
  simp_rw [pair_volume hW _ der cont]
  rw [sum_range_sub' (fun m : ℕ => F (2*m*W))]
  simp [stop]

end Water.WallVolume
