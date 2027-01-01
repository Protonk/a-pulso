import APulso.CutTailEnergy

/-! Sum the high energy estimates at integer cutoffs up to R.
Each frequency k ≤ R contributes at every positive integer j ≤ k,
with weight j. These weights together control k². -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot TerminalRows Filter
open scoped Topology
noncomputable section

section Levels
open Finset

private theorem twice_levels (n : ℕ) :
    2 * (∑ j ∈ range n, ((j:ℝ)+1)) = (n:ℝ)*((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    ring

private theorem frequency_levels (p : Lattice) {R : ℝ} (low : length p ≤ R) :
    length p ^ 2 ≤ 4 * (∑ j ∈ (range ⌊R⌋₊).filter
      (fun j : ℕ => (j:ℝ)+1 ≤ length p), ((j:ℝ)+1)) := by
  by_cases z : p = 0
  · rw [z,show length 0 = 0 by simp [length,vector],zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity)
  let n := ⌊length p⌋₊
  have sub : range n ⊆ (range ⌊R⌋₊).filter (fun j => (j:ℝ)+1 ≤ length p) := by
    intro j hj
    have lt := mem_range.mp hj
    have le : (j:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast lt
    exact mem_filter.mpr ⟨mem_range.mpr (lt.trans_le (Nat.floor_mono low)),
      le.trans (Nat.floor_le (norm_nonneg _))⟩
  have hn : 1 ≤ n := Nat.le_floor (by simpa using frequency_gap z)
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi : length p ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have sq := pow_le_pow_left₀ (show 0 ≤ length p from norm_nonneg _) hi 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) (by norm_num))
  linarith only [sq,twice_levels n,one_le_pow₀ one (n := 2)]

variable (v : State) {C R : ℝ}

/-- Only cutoffs from one through R enter the low slope estimate. -/
theorem low_slope_of_tail_through
    (tail : ∀ r : ℝ, 1 ≤ r → r ≤ R → ∀ S : Finset Lattice,
      (∀ p ∈ S, r ≤ length p) → r * (∑ p ∈ S, ‖v.val p‖^2) ≤ C)
    (cn : 0 ≤ C) (rn : 0 ≤ R)
    (F : Finset Lattice) (low : ∀ p ∈ F, length p ≤ R) :
    ∑ p ∈ F, profile 1 v.val p ^ 2 ≤ 4*C*R := by
  have at_level (j : ℕ) (hj : j ∈ range ⌊R⌋₊) :
      (∑ p ∈ F, if (j:ℝ)+1 ≤ length p then ((j:ℝ)+1)*‖v.val p‖^2 else 0) ≤ C := by
    have level : (j:ℝ)+1 ≤ (⌊R⌋₊:ℝ) := by exact_mod_cast mem_range.mp hj
    rw [← sum_filter,← mul_sum]
    exact tail _ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (level.trans (Nat.floor_le rn))
      _ (fun p hp => (mem_filter.mp hp).2)
  have paid := sum_le_sum at_level
  rw [sum_comm,sum_const,card_range,nsmul_eq_mul] at paid
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (paid.trans (mul_le_mul_of_nonneg_right (Nat.floor_le rn) cn))
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  simpa only [sum_filter,sum_mul,ite_mul,zero_mul,mul_assoc,profile,pow_one,mul_pow] using
    mul_le_mul_of_nonneg_right (frequency_levels p (low p hp)) (sq_nonneg ‖v.val p‖)

variable (tail : ∀ r : ℝ, 1 ≤ r → ∀ S : Finset Lattice,
      (∀ p ∈ S, r ≤ length p) → r * (∑ p ∈ S, ‖v.val p‖^2) ≤ C)

include tail in
/-- The squared slope below R is at most 4CR if the energy above
each cutoff r ≥ 1 is at most C/r. Both estimates include equality. -/
theorem low_slope_of_tail (cn : 0 ≤ C) (rn : 0 ≤ R)
    (F : Finset Lattice) (low : ∀ p ∈ F, length p ≤ R) :
    ∑ p ∈ F, profile 1 v.val p ^ 2 ≤ 4*C*R :=
  low_slope_of_tail_through v (fun r hr _ => tail r hr) cn rn F low

include tail in
/-- Cauchy pairs the low slope with the reciprocal squared frequencies. -/
theorem low_mass_of_tail (cn : 0 ≤ C) (rn : 0 ≤ R)
    (F : Finset Lattice) (low : ∀ p ∈ F, length p ≤ R) :
    ∑ p ∈ F, ‖v.val p‖ ≤ Real.sqrt (104*C)*R := by
  have sub : F ⊆ cube ⌊R⌋₊ := fun p hp =>
    (mem_cube p _).mpr (Nat.le_floor ((radius_le p).trans (low p hp)))
  have inv : ∑ p ∈ F, (length p)⁻¹ ^ 2 ≤ 26 * R :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
      ((low_sum _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le rn) (by norm_num)))
  have row (p) (_ : p ∈ F) : ‖v.val p‖^2 ≤ (length p)⁻¹ ^ 2 * profile 1 v.val p ^ 2 := by
    by_cases z : p = 0
    · simp [z,v.property.1.1,profile]
    have pos := zero_lt_one.trans_le (frequency_gap z)
    rw [profile,pow_one]
    exact le_of_eq (by field_simp)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (sum_sq_le_sum_mul_sum_of_sq_le_mul F (fun _ _ => sq_nonneg _)
    (fun _ _ => sq_nonneg _) row).trans
    ((mul_le_mul inv (low_slope_of_tail v tail cn rn F low)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring))

end Levels

/-- One constant bounds the low mass, low squared slope and high
energy at every attained date. The two finite sets can be chosen
independently. Zero and subunit cutoffs are included. -/
theorem low_energy_of_slope {u g : ℝ → State} {s T B : ℝ} (run : Run u g s T)
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * slopeSize (u t) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ico s T, ∀ R : ℝ, 0 ≤ R →
      (∀ F : Finset Lattice, (∀ p ∈ F, length p ≤ R) →
        (∑ p ∈ F, ‖(u t).val p‖) ≤ C*R ∧ (∑ p ∈ F, profile 1 (u t).val p ^ 2) ≤ C*R) ∧
      (∀ F : Finset Lattice, (∀ p ∈ F, R ≤ length p) →
        R * (∑ p ∈ F, ‖(u t).val p‖^2) ≤ C) := by
  obtain ⟨H,pos,tail⟩ := energy_tail_of_slope run upper
  let C := max (4*H) (Real.sqrt (104*H))
  have cap : H ≤ C := (show H ≤ 4*H by linarith only [pos]).trans (le_max_left ..)
  refine ⟨C,pos.trans_le cap,fun t ht R rn => ⟨?_,?_⟩⟩
  · intro F low
    exact ⟨(low_mass_of_tail _ (tail t ht) pos.le rn F low).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) rn),
      (low_slope_of_tail _ (tail t ht) pos.le rn F low).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) rn)⟩
  intro F high
  rcases rn.eq_or_lt with eq|rp
  · rw [← eq,zero_mul]
    exact pos.le.trans cap
  have far (p) (hp : p ∈ F) : max 1 R ≤ length p := by
    have ne : p ≠ 0 := by
      intro eq
      have pp := rp.trans_le (high p hp)
      simp [eq,length,vector] at pp
    exact max_le (frequency_gap ne) (high p hp)
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 R)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    ((tail t ht _ (le_max_left ..) F far).trans cap)

/-- Exhausting the finite selections gives the full sums on both
sides of each positive cutoff, with the same uniform constant. -/
theorem cutoff_sums_of_slope {u g : ℝ → State} {s T B : ℝ} (run : Run u g s T)
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * slopeSize (u t) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ico s T, ∀ R : ℝ, 0 < R →
      (∑' p, if length p ≤ R then ‖(u t).val p‖ else 0) ≤ C*R ∧
      (∑' p, if R ≤ length p then ‖(u t).val p‖^2 else 0) ≤ C/R := by
  obtain ⟨C,pos,all⟩ := low_energy_of_slope run upper
  refine ⟨C,pos,fun t ht R rp => ?_⟩
  obtain ⟨low,high⟩ := all t ht R rp.le
  constructor
  · refine Real.tsum_le_of_sum_le (fun p => by split <;> positivity) (fun F => ?_)
    rw [← Finset.sum_filter]
    exact (low _ (fun p hp => (Finset.mem_filter.mp hp).2)).1
  refine Real.tsum_le_of_sum_le (fun p => by split <;> positivity) (fun F => ?_)
  rw [← Finset.sum_filter,le_div_iff₀ rp,mul_comm]
  exact high _ (fun p hp => (Finset.mem_filter.mp hp).2)

end
end APulso.CutFlow
