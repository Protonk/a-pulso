import APulso.BrocotLattice
import APulso.RelayRoots

/-! Two states with a common finite Fourier record. Bound the distance
in W₋₁ from the two third moments, counting both signs of every key. -/

namespace APulso.SquareDistance
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Finset RelayRoots
noncomputable section

variable {R D : ℝ} {S : Finset Lattice} {u v : State}

/-- Split at the cube of radius ⌊R⌋. In the part of the cube outside
the Euclidean ball, keep two inverse powers for the low sum. Outside
the cube, keep four for the high sum. -/
theorem inverse_fifth (hr : 1 ≤ R) (out : ∀ k ∈ S, R < length k) :
    (∑ k ∈ S, 1 / length k ^ 5) ≤ 78 / R^2 := by
  let n := ⌊R⌋₊
  have pos := zero_lt_one.trans_le hr
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hr)
  have one : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le one
  have nr : (n : ℝ) ≤ R := Nat.floor_le pos.le
  have rn : R ≤ 2 * (n : ℝ) := by
    have lt : R < (n : ℝ) + 1 := Nat.lt_floor_add_one R
    linarith
  rw [← sum_inter_add_sum_sdiff S (cube n)]
  have low : (∑ k ∈ S ∩ cube n, 1 / length k ^ 5) ≤ 26 / R^2 := by
    have step (k) (hk : k ∈ S ∩ cube n) :
        1 / length k ^ 5 ≤ (length k)⁻¹ ^ 2 / R^3 := by
      have h := out k (mem_inter.mp hk).1
      have p := pos.trans h
      field_simp
      exact pow_le_pow_left₀ pos.le h.le _
    refine (sum_le_sum step).trans ?_
    rw [← sum_div]
    have cap := (sum_le_sum_of_subset_of_nonneg (s := S ∩ cube n) inter_subset_right
      (fun k _ _ => sq_nonneg (length k)⁻¹)).trans (Brocot.low_sum n)
    refine (div_le_div_of_nonneg_right cap (by positivity : 0 ≤ R^3)).trans ?_
    field_simp
    linarith
  have high : (∑ k ∈ S \ cube n, 1 / length k ^ 5) ≤ 52 / R^2 := by
    have step (k) (hk : k ∈ S \ cube n) :
        1 / length k ^ 5 ≤ (1 / length k ^ 4) / R := by
      have h := out k (mem_sdiff.mp hk).1
      have p := pos.trans h
      field_simp
      exact h.le
    refine (sum_le_sum step).trans ?_
    rw [← sum_div]
    have cap := Brocot.high_sum n hn (S \ cube n) (fun _ hk => (mem_sdiff.mp hk).2)
    refine (div_le_div_of_nonneg_right cap pos.le).trans ?_
    field_simp
    linarith
  exact (add_le_add low high).trans_eq (by ring)

/-- Cauchy–Schwarz for one finite part of the unobserved rows. -/
theorem tail (hr : 1 ≤ R) (hu : Z u ≤ D) (out : ∀ k ∈ S, R < length k) :
    (∑ k ∈ S, negativeRow u.val k) ≤ 9 * Real.sqrt D / R := by
  let f (k : Lattice) := 1 / length k ^ 5
  let g (k : Lattice) := length k ^ 3 * ‖u.val k‖ ^ 2
  have fn (k) : 0 ≤ f k := by unfold f length; positivity
  have gn (k) : 0 ≤ g k := by unfold g length; positivity
  have row (k) (hk : k ∈ S) : negativeRow u.val k ≤ Real.sqrt (f k) * Real.sqrt (g k) := by
    have kp := (zero_lt_one.trans_le hr).trans (out k hk)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (fn k), Real.sq_sqrt (gn k)]
    unfold negativeRow f g
    field_simp
    exact le_rfl
  have cap : (∑ k ∈ S, g k) ≤ D :=
    ((Z_sum u).summable.sum_le_tsum S (fun k _ => gn k)).trans
      ((Z_sum u).tsum_eq.le.trans hu)
  have inv : Real.sqrt (∑ k ∈ S, f k) ≤ 9 / R := by
    have p := zero_lt_one.trans_le hr
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, (inverse_fifth hr out).trans ?_⟩
    rw [div_pow]
    gcongr
    norm_num
  refine (sum_le_sum row).trans ((Real.sum_sqrt_mul_sqrt_le S fn gn).trans ?_)
  exact (mul_le_mul inv (Real.sqrt_le_sqrt cap) (Real.sqrt_nonneg _)
    (by positivity)).trans_eq (by ring)

/-- Agreement through radius R and a cap on the third moment of
each state give the distance bound of (72). -/
theorem distance (hr : 1 ≤ R) (hu : Z u ≤ D) (hv : Z v ≤ D)
    (same : ∀ j, length j ≤ R → u.val j = v.val j) :
    minusOne (u.val - v.val) ≤ 18 * Real.sqrt D / R := by
  apply Real.tsum_le_of_sum_le (negativeRow_nonneg _)
  intro F
  let S := F.filter (fun k => R < length k)
  have out (k) (hk : k ∈ S) : R < length k := (mem_filter.mp hk).2
  have sub : S ⊆ F := filter_subset _ _
  have zero (k) (hk : k ∈ F) (off : k ∉ S) : negativeRow (u.val - v.val) k = 0 := by
    have le := le_of_not_gt fun h => off (mem_filter.mpr ⟨hk,h⟩)
    simp [negativeRow, same k le]
  have row (k) (_ : k ∈ S) : negativeRow (u.val - v.val) k ≤
      negativeRow u.val k + negativeRow v.val k := by
    simp only [negativeRow, Pi.sub_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr (norm_nonneg _))
  rw [← sum_subset sub zero]
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (tail hr hu out) (tail hr hv out)).trans_eq (by ring)

end
end APulso.SquareDistance
