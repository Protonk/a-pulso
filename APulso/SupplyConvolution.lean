import APulso.BrocotLattice
import APulso.SupplyBound

/-! A half-derivative estimate for the two residual amplitudes.
The lattice bound uses cube shells for the shorter input. -/

namespace APulso.SupplyConvolution
open Toromi Toromi.Sobolev Toromi.PeriodicStability Brocot Finset Filter
noncomputable section

private def cover (K : ℝ) (N : ℕ) (p : Lattice) : ℝ :=
  if p ∈ cube N then (length p)⁻¹ ^ 2 * (4 / K ^ 2) else 1 / length p ^ 4

private theorem cover_nn (K : ℝ) (N : ℕ) (p : Lattice) : 0 ≤ cover K N p := by
  unfold cover
  split <;> positivity

private theorem cover_sum {K : ℝ} (hk : 1 ≤ K) (S : Finset Lattice) :
    ∑ p ∈ S, cover K ⌊K⌋₊ p ≤ 156 / K := by
  let N := ⌊K⌋₊
  have pos : 0 < K := zero_lt_one.trans_le hk
  have np : 1 ≤ N := Nat.le_floor (by simpa using hk)
  have nr : 1 ≤ (N : ℝ) := by exact_mod_cast np
  have nn : 0 < (N : ℝ) := zero_lt_one.trans_le nr
  have nl : (N : ℝ) ≤ K := Nat.floor_le pos.le
  have nh : K ≤ 2 * (N : ℝ) := by
    have : K < (N : ℝ) + 1 := Nat.lt_floor_add_one K
    linarith
  rw [← sum_inter_add_sum_sdiff S (cube N)]
  have lo : (∑ p ∈ S ∩ cube N, cover K N p) ≤ 104 / K := by
    refine (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun p _ _ => cover_nn K N p)).trans ?_
    rw [sum_congr rfl (fun p hp => show cover K N p = (length p)⁻¹ ^ 2 * (4 / K ^ 2)
      from if_pos hp), ← sum_mul]
    refine (mul_le_mul_of_nonneg_right (low_sum N) (by positivity : 0 ≤ 4 / K ^ 2)).trans ?_
    field_simp
    linarith
  have hi : (∑ p ∈ S \ cube N, cover K N p) ≤ 52 / K := by
    have out (p) (hp : p ∈ S \ cube N) : p ∉ cube N := (mem_sdiff.mp hp).2
    rw [sum_congr rfl (fun p hp => show cover K N p = 1 / length p ^ 4 from if_neg (out p hp))]
    refine (high_sum N np _ out).trans ?_
    field_simp
    linarith
  exact (add_le_add lo hi).trans_eq (by ring)

private theorem shorter {K : ℝ} (hk : 0 < K) (N : ℕ) {p q : Lattice}
    (le : length p ≤ length q) (tri : K ≤ length p + length q) :
    (length p)⁻¹ ^ 2 * (length q)⁻¹ ^ 2 ≤ cover K N p := by
  have qp : 0 < length q := by linarith
  unfold cover
  split
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [inv_pow, ← one_div]
    field_simp
    nlinarith [pow_le_pow_left₀ hk.le (show K ≤ 2 * length q by linarith) 2]
  · by_cases z : length p = 0
    · simp [z]
    have pp : 0 < length p := lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)
    rw [inv_pow, inv_pow, ← one_div, ← one_div (length q ^ 2)]
    field_simp
    exact pow_le_pow_left₀ pp.le le 2

/-- The zero-frequency summands in the kernel use the real inverse of zero. -/
theorem kernel {k : Lattice} (hk : k ≠ 0) (S : Finset Lattice) :
    (∑ q ∈ S, (length q)⁻¹ ^ 2 * (length (k-q))⁻¹ ^ 2) ≤ 312 / length k := by
  have gap := frequency_gap hk
  let f := cover (length k) ⌊length k⌋₊
  have term (q) : (length q)⁻¹ ^ 2 * (length (k-q))⁻¹ ^ 2 ≤ f q + f (k-q) := by
    have vec : vector k = vector q + vector (k-q) := by
      ext i
      fin_cases i <;> simp [vector]
    have tri : length k ≤ length q + length (k-q) := by
      unfold length
      rw [vec]
      exact norm_add_le _ _
    rcases le_total (length q) (length (k-q)) with h|h
    · exact (shorter (zero_lt_one.trans_le gap) _ h tri).trans
        (le_add_of_nonneg_right (cover_nn _ _ _))
    rw [mul_comm,add_comm]
    exact (shorter (zero_lt_one.trans_le gap) _ h (by linarith only [tri])).trans
      (le_add_of_nonneg_right (cover_nn _ _ _))
  refine (sum_le_sum (s := S) (fun q _ => term q)).trans ?_
  rw [sum_add_distrib]
  have rev := cover_sum gap (S.image (Equiv.subLeft k))
  rw [sum_image (Equiv.subLeft k).injective.injOn] at rev
  exact (add_le_add (cover_sum gap S) rev).trans_eq (by ring)

theorem kernel_series {k : Lattice} (hk : k ≠ 0) :
    Summable (fun q => (length q)⁻¹ ^ 2 * (length (k-q))⁻¹ ^ 2) ∧
    (∑' q, (length q)⁻¹ ^ 2 * (length (k-q))⁻¹ ^ 2) ≤ 312 / length k := by
  have nn (q : Lattice) : 0 ≤ (length q)⁻¹ ^ 2 * (length (k-q))⁻¹ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨summable_of_sum_le nn (kernel hk), Real.tsum_le_of_sum_le nn (kernel hk)⟩

/-- At each output the finite list of ordered splits is arbitrary. -/
theorem row {a b : Lattice → ℝ} (za : a 0 = 0) (zb : b 0 = 0)
    {k : Lattice} (hk : k ≠ 0) (S : Finset Lattice) :
    (∑ q ∈ S, a q * b (k-q)) ^ 2 ≤ 312 / length k *
      ∑ q ∈ S, (length q * a q) ^ 2 * (length (k-q) * b (k-q)) ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (kernel hk S)
    (sum_nonneg fun q _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  intro q _
  by_cases hq : q = 0
  · simp [hq, za]
  by_cases hp : k-q = 0
  · simp [hp, zb]
  have nq := (zero_lt_one.trans_le (frequency_gap hq)).ne'
  have np := (zero_lt_one.trans_le (frequency_gap hp)).ne'
  exact le_of_eq (by field_simp)

variable {a b : Lattice → ℝ}

private theorem unweighted (za : a 0 = 0)
    (ha : Summable (fun q => (length q * a q) ^ 2)) :
    Summable (fun q => a q ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ ha
  intro q
  by_cases h : q = 0
  · simp [h, za]
  rw [mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (frequency_gap h))

theorem converges (za : a 0 = 0) (zb : b 0 = 0)
    (ha : Summable (fun q => (length q * a q) ^ 2))
    (hb : Summable (fun q => (length q * b q) ^ 2)) (k : Lattice) :
    Summable (fun q => a q * b (k-q)) := by
  have rev : Summable (fun q => b (k-q) ^ 2) :=
    (Equiv.subLeft k).summable_iff.mpr (unweighted zb hb)
  apply Summable.of_norm_bounded ((unweighted za ha).add rev)
  intro q
  change ‖a q * b (k-q)‖ ≤ a q ^ 2 + b (k-q) ^ 2
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|a q| - |b (k-q)|), sq_abs (a q), sq_abs (b (k-q))]

/-- All ordered pairs enter exactly once when summed over outputs. -/
theorem pairs {A B : ℝ}
    (ha : HasSum (fun q => (length q * a q) ^ 2) A)
    (hb : HasSum (fun q => (length q * b q) ^ 2) B) :
    HasSum (fun z : Lattice × Lattice =>
        (length z.2 * a z.2) ^ 2 * (length (z.1-z.2) * b (z.1-z.2)) ^ 2) (A * B) := by
  rw [← ha.tsum_eq, ← hb.tsum_eq,
    tsum_mul_tsum_of_summable_norm ha.summable.norm hb.summable.norm]
  exact TorusSeries.routes.hasSum_iff.mpr
    (summable_mul_of_summable_norm ha.summable.norm hb.summable.norm).hasSum

/-- Squared homogeneous H⁻¹ᐟ² cost of |k| times the convolution, for real
inputs of either sign. The constants A and B are the squared H¹ costs. -/
theorem bound (za : a 0 = 0) (zb : b 0 = 0) {A B : ℝ}
    (ha : HasSum (fun q => (length q * a q) ^ 2) A)
    (hb : HasSum (fun q => (length q * b q) ^ 2) B) :
    Summable (fun k => (length k * ∑' q, a q * b (k-q)) ^ 2 / length k) ∧
    (∑' k, (length k * ∑' q, a q * b (k-q)) ^ 2 / length k) ≤ 312 * (A * B) := by
  let f (k q : Lattice) := (length q * a q) ^ 2 * (length (k-q) * b (k-q)) ^ 2
  have fn (k q) : 0 ≤ f k q := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have fs (k) : Summable (f k) := (pairs ha hb).summable.prod_factor k
  have h : HasSum (fun k => 312 * ∑' q, f k q) (312 * (A * B)) :=
    ((pairs ha hb).prod_fiberwise fun k => (fs k).hasSum).mul_left 312
  have le (k) : (length k * ∑' q, a q * b (k-q)) ^ 2 / length k ≤ 312 * ∑' q, f k q := by
    by_cases hk : k = 0
    · rw [hk, show length 0 = 0 by simp [length, vector], div_zero]
      exact mul_nonneg (by norm_num) (tsum_nonneg (fn _))
    have pos := zero_lt_one.trans_le (frequency_gap hk)
    have sq : (∑' q, a q * b (k-q)) ^ 2 ≤ 312 / length k * ∑' q, f k q := by
      apply le_of_tendsto ((converges za zb ha.summable hb.summable k).hasSum.pow 2)
      exact Eventually.of_forall fun S => (row za zb hk S).trans
        (mul_le_mul_of_nonneg_left ((fs k).sum_le_tsum S fun q _ => fn k q) (by positivity))
    rw [mul_pow]
    exact (div_le_iff₀ pos).mpr
      ((mul_le_mul_of_nonneg_left sq (sq_nonneg _)).trans_eq (by field_simp))
  have s := Summable.of_nonneg_of_le (fun k => div_nonneg (sq_nonneg _) (norm_nonneg _))
    le h.summable
  exact ⟨s, hasSum_le le s.hasSum h⟩

theorem norm_bound (za : a 0 = 0) (zb : b 0 = 0) {A B : ℝ}
    (ha : HasSum (fun q => (length q * a q) ^ 2) A)
    (hb : HasSum (fun q => (length q * b q) ^ 2) B) :
    Real.sqrt (∑' k, (length k * ∑' q, a q * b (k-q)) ^ 2 / length k) ≤
      Real.sqrt 312 * (Real.sqrt A * Real.sqrt B) := by
  have na : 0 ≤ A := ha.tsum_eq ▸ tsum_nonneg fun _ => sq_nonneg _
  exact (Real.sqrt_le_sqrt (bound za zb ha hb).2).trans_eq
    (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 312), Real.sqrt_mul na])

open Toromi.SuccessorProcedure Toromi.Lifetime SupplyBound

/-- Squared homogeneous H¹ size left outside P. -/
def rest (u : State) (P : Set Lattice) :=
  ∑' q, (length q * missing u P q) ^ 2

theorem rest_sum (u : State) (P : Set Lattice) :
    HasSum (fun q => (length q * missing u P q) ^ 2) (rest u P) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (squares u 1 (by decide)).summable
  intro q
  by_cases h : q ∈ P
  · simpa [missing, h] using sq_nonneg (profile 1 u.val q)
  simp [missing, h, profile]

theorem rest_le (u : State) (P : Set Lattice) : rest u P ≤ slopeSize u := by
  apply hasSum_le _ (rest_sum u P) (squares u 1 (by decide))
  intro q
  by_cases h : q ∈ P
  · simpa [missing, h] using sq_nonneg (profile 1 u.val q)
  simp [missing, h, profile]

/-- The two masks can be arbitrary and need not be nested. -/
theorem residual (u : State) (P Q : Set Lattice) :
    let v (k : Lattice) := length k * ∑' q, missing u P q * missing u Q (k-q)
    Summable (fun k => v k ^ 2 / length k) ∧
    (∑' k, v k ^ 2 / length k) ≤ 312 * (rest u P * rest u Q) :=
  bound (by simp [missing, u.property.1.1]) (by simp [missing, u.property.1.1])
    (rest_sum u P) (rest_sum u Q)

/-- Combined cost of the positive parts of rejected scalar outputs.
The sets P,Q are shared across the outputs at this date. -/
theorem rejected (u : State) (P Q : Set Lattice) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η)
    (r : Lattice → ℝ) (fail : ∀ k ≠ 0,
      ¬ (M * Real.sqrt (length k * inputSquares u k) < r k ∧
        (∑' q, (eligible k P Q)ᶜ.indicator (fun s => ‖incoming u k s‖) q) < η * r k)) :
    Summable (fun k => max 0 (r k) ^ 2 / length k) ∧
    (∑' k, max 0 (r k) ^ 2 / length k) ≤
      2 * M ^ 2 * (energy u * slopeSize u) + 2496 / η ^ 2 * (rest u P * rest u Q) := by
  let v (k : Lattice) := length k * ∑' q, missing u P q * missing u Q (k-q)
  have rs : Summable (fun k => v k ^ 2 / length k) := (residual u P Q).1
  have h := ((inputSquares_sum u).mul_left (2 * M ^ 2)).add
    (rs.hasSum.mul_left (2 * (2 / η) ^ 2))
  have le (k : Lattice) : max 0 (r k) ^ 2 / length k ≤
      2 * M ^ 2 * inputSquares u k + 2 * (2 / η) ^ 2 * (v k ^ 2 / length k) := by
    have nk : 0 ≤ length k := norm_nonneg _
    have ni := inputSquares_nn u k
    by_cases hk : k = 0
    · rw [hk, show length 0 = 0 by simp [length, vector], div_zero, div_zero]
      subst k
      positivity
    have pos := zero_lt_one.trans_le (frequency_gap hk)
    let x := M * Real.sqrt (length k * inputSquares u k)
    let y := 2 / η * v k
    have nv : 0 ≤ v k := by
      apply mul_nonneg nk (tsum_nonneg _)
      intro q
      unfold missing
      split <;> split <;> simp [mul_nonneg]
    have hi : max 0 (r k) ≤ x + y := by
      apply max_le
      · unfold x y
        positivity
      simpa only [x, y, v, mul_assoc] using SupplyBound.rejected u k P Q hM hη (fail k hk)
    have sq := pow_le_pow_left₀ (le_max_left _ _) hi 2
    have cs : (x+y)^2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x-y)]
    apply (div_le_div_of_nonneg_right (sq.trans cs) nk).trans_eq
    unfold x y
    rw [mul_pow, Real.sq_sqrt (mul_nonneg nk ni)]
    field_simp
  have s := Summable.of_nonneg_of_le (fun k => div_nonneg (sq_nonneg _) (norm_nonneg _))
    le h.summable
  refine ⟨s, (hasSum_le le s.hasSum h).trans (add_le_add le_rfl ?_)⟩
  exact (mul_le_mul_of_nonneg_left (residual u P Q).2
    (by positivity : 0 ≤ 2 * (2 / η) ^ 2)).trans_eq (by ring)

end
end APulso.SupplyConvolution
