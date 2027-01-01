import APulso.CutLowEnergy

/-! Select one octave before choosing its earlier interval. The two
geometric tails are uniform in both the clock and the number of octaves. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Finset

/-- At each step the weight grows by at least a factor B, allowing
the bound on a single entry to shrink by a factor (C−1)/C. -/
theorem separated_sum (S : Finset ℕ) (w z : ℕ → ℝ) {n : ℕ} (np : n ≠ 0)
    {B C : ℝ} (bp : 0 < B) (co : 1 < C) (decay : 1 ≤ ((C-1)/C)^n * B)
    (step : ∀ i j, i ≠ j → w i ≤ w j → B*w i ≤ w j)
    (nn : ∀ i, 0 ≤ z i) {A D : ℝ} (ap : 0 < A) (dp : 0 < D)
    (low : ∀ i ∈ S, D ≤ w i) (pay : ∀ i ∈ S, (z i)^n * w i ≤ A^n * D) :
    ∑ i ∈ S, z i ≤ C*A := by
  have cp := zero_lt_one.trans co
  have pos := sub_pos.mpr co
  induction S using Finset.induction_on_min_value w generalizing A D with
  | empty => simp; positivity
  | insert i S hi first ih =>
    have le := low i (mem_insert_self ..)
    have zi : z i ≤ A := by
      apply le_of_pow_le_pow_left₀ np ap.le
      exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left le
        (pow_nonneg (nn i) n)).trans (pay i (mem_insert_self ..))) dp
    have tail : ∑ j ∈ S, z j ≤ C*((C-1)/C*A) := by
      refine ih (D := B*D) (by positivity) (by positivity) (fun j hj =>
        (mul_le_mul_of_nonneg_left le bp.le).trans
          (step i j (by rintro rfl; contradiction) (first j hj))) ?_
      intro j hj
      refine (pay j (mem_insert_of_mem hj)).trans ?_
      rw [mul_pow,mul_mul_mul_comm]
      exact le_mul_of_one_le_left (by positivity) decay
    rw [sum_insert hi]
    rw [← mul_assoc,mul_div_cancel₀ _ cp.ne'] at tail
    linarith only [zi,tail]

/-- Doubling the radius multiplies the scale by eight. -/
theorem scale_step {W : ℝ} (wp : 0 < W) {i j : ℕ} (ij : i < j) :
    8 * (W * ((2:ℝ)^i)^3) ≤ W * ((2:ℝ)^j)^3 := by
  have step := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ij
  rw [pow_succ] at step
  exact le_trans (le_of_eq (by ring : 8*(W*((2:ℝ)^i)^3) = W*((2:ℝ)^i*2)^3))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step 3) wp.le)

/-- The test can be applied to any retained set of octaves. -/
theorem choose_octave (S : Finset ℕ) (z : ℕ → ℝ) (nn : ∀ i, 0 ≤ z i)
    {W A : ℝ} (wp : 0 < W) (ap : 0 < A) (large : 10*A < ∑ i ∈ S, z i) :
    ∃ i ∈ S, let l := W * ((2:ℝ)^i)^3
             (1 ≤ l ∧ A^5 < z i ^ 5 * l) ∨ (l < 1 ∧ A^8 * l^2 < z i ^ 8) := by
  let l (i : ℕ) := W * ((2:ℝ)^i)^3
  have pos (i) : 0 < l i := by unfold l; positivity
  have jump {i j} (h : i < j) : 8*l i ≤ l j := scale_step wp h
  by_contra! bad
  have high : ∑ i ∈ S with 1 ≤ l i, z i ≤ 5*A := by
    refine separated_sum _ l z (n := 5) (B := 8) (by decide) (by norm_num)
      (by norm_num) (by norm_num) ?_ nn ap
      zero_lt_one (fun i hi => (mem_filter.mp hi).2) ?_
    · intro i j ne le
      rcases lt_or_gt_of_ne ne with ij|ji
      · exact jump ij
      · linarith only [pos j,le,jump ji]
    intro i hi
    rw [mul_one]
    exact le_of_not_gt fun h => bad i (mem_filter.mp hi).1 (.inl ⟨(mem_filter.mp hi).2,h⟩)
  have low : ∑ i ∈ S with ¬ 1 ≤ l i, z i ≤ 5*A := by
    refine separated_sum _ (fun i => (l i ^ 2)⁻¹) z (n := 8) (B := 8)
      (by decide) (by norm_num) (by norm_num) (by norm_num) ?_ nn ap zero_lt_one ?_ ?_
    · intro i j ne le
      have lt : l j ≤ l i := le_of_sq_le_sq (by
        exact (inv_le_inv₀ (sq_pos_of_pos (pos i)) (sq_pos_of_pos (pos j))).mp le) (pos i).le
      rcases lt_or_gt_of_ne ne with ij|ji
      · linarith only [pos i,lt,jump ij]
      rw [← div_eq_mul_inv,← one_div (l j ^ 2),div_le_div_iff₀
        (sq_pos_of_pos (pos i)) (sq_pos_of_pos (pos j))]
      nlinarith only [sq_nonneg (l j),pow_le_pow_left₀ (by linarith [pos j] : 0 ≤ 8*l j)
        (jump ji) 2]
    · intro i hi
      rw [one_le_inv₀ (sq_pos_of_pos (pos i))]
      simpa using pow_le_pow_left₀ (pos i).le (le_of_not_ge (mem_filter.mp hi).2) 2
    intro i hi
    rw [mul_one,← div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos (pos i))]
    exact le_of_not_gt fun h => bad i (mem_filter.mp hi).1 (.inr ⟨lt_of_not_ge (mem_filter.mp hi).2,h⟩)
  rw [← sum_filter_add_sum_filter_not S (fun i => 1 ≤ l i)] at large
  linarith only [low,high,large]

/-- Select an octave carrying enough net loss relative to its scale. -/
theorem tally_band (F : Finset Lattice) (q : Lattice → ℝ)
    (keys : ∀ p ∈ F, 1 ≤ length p) (nn : ∀ p, 0 ≤ q p)
    {W A : ℝ} (wp : 0 < W) (ap : 0 < A) (large : 10*A < ∑ p ∈ F, q p) :
    ∃ N : ℝ, 1 ≤ N ∧ ∃ G ⊆ F, (∀ p ∈ G, N ≤ length p ∧ length p ≤ 2*N) ∧
      0 < (∑ p ∈ G, q p) ∧
      (A^5 < (∑ p ∈ G, q p)^5 * (W*N^3) ∨ A^8 * (W*N^3)^2 < (∑ p ∈ G, q p)^8) := by
  choose! idx level using fun p hp => exists_nat_pow_near (keys p hp) (by norm_num : (1:ℝ) < 2)
  let G (i : ℕ) := F.filter (fun p => idx p = i)
  let z (i : ℕ) := ∑ p ∈ G i, q p
  have zn (i) : 0 ≤ z i := sum_nonneg fun p _ => nn p
  have tot : (∑ i ∈ F.image idx, z i) = ∑ p ∈ F, q p :=
    sum_fiberwise_of_maps_to (g := idx) (fun p hp => mem_image_of_mem _ hp) q
  obtain ⟨i,_,win⟩ := choose_octave (F.image idx) z zn wp ap (large.trans_eq tot.symm)
  have pos : 0 < z i := by
    by_contra! h
    have eq := le_antisymm h (zn i)
    simp only [eq,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul] at win
    rcases win with h|h <;> exact h.2.not_ge (by positivity)
  refine ⟨2^i,one_le_pow₀ (by norm_num),G i,filter_subset ..,?_,pos,
    win.imp And.right And.right⟩
  intro p hp
  obtain ⟨mem,eq⟩ := mem_filter.mp hp
  have bd := level p mem
  rw [eq,pow_succ,mul_comm] at bd
  exact ⟨bd.1,bd.2.le⟩

end
end APulso.CutFlow
