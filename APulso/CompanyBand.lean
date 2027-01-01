import APulso.TallyScale

/-! Strengthen the choice of octave before looking for a common group.
Discard octaves that are too small relative to the frequency cutoff or
the clock. Each discard costs one geometric sum. -/

namespace APulso.CutFlow
open Toromi.Sobolev Finset
noncomputable section

/-- For the receipt test the weights grow towards the low frequencies. -/
private theorem receipt_budget (S : Finset ℕ) (z : ℕ → ℝ) (nn : ∀ i, 0 ≤ z i)
    {A R K : ℝ} (ap : 0 < A) (rp : 0 < R) (ko : 1 ≤ K)
    (top : ∀ i ∈ S, (2:ℝ)^i*R ≤ K) :
    (∑ i ∈ S with ¬ A^16*((2:ℝ)^i*R) ≤ z i ^ 16, z i) ≤ 32*(A*K) := by
  let x (i : ℕ) := (2:ℝ)^i*R
  have pos (i) : 0 < x i := by unfold x; positivity
  have kp := zero_lt_one.trans_le ko
  have jump {i j : ℕ} (ij : i < j) : 2*x i ≤ x j := by
    rw [show 2*x i = (2:ℝ)^(i+1)*R by unfold x; rw [pow_succ',mul_assoc]]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ij) rp.le
  refine separated_sum _ (fun i => (x i)⁻¹) z (n := 16) (B := 2) (by decide)
    (by norm_num) (by norm_num) (by norm_num) ?_ nn (mul_pos ap kp) (inv_pos.mpr kp) ?_ ?_
  · intro i j ne le
    have rev := (inv_le_inv₀ (pos i) (pos j)).mp le
    rcases lt_or_gt_of_ne ne with ij|ji
    · linarith only [rev,jump ij,pos i]
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (pos i) (pos j),one_mul]
    exact jump ji
  · exact fun i hi => (inv_le_inv₀ kp (pos i)).mpr (top i (mem_filter.mp hi).1)
  intro i hi
  rw [← div_eq_mul_inv,← div_eq_mul_inv]
  refine ((div_le_iff₀ (pos i)).mpr (lt_of_not_ge (mem_filter.mp hi).2).le).trans ?_
  rw [le_div_iff₀ kp,mul_pow]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ ko (by decide)) (by positivity)

/-- When W N³ ≥ 1, discard octaves where the fifteenth power of
the loss falls short. The bound is independent of the last octave. -/
private theorem giving_budget (S : Finset ℕ) (z : ℕ → ℝ) (nn : ∀ i, 0 ≤ z i)
    {A W : ℝ} (ap : 0 < A) (wp : 0 < W) :
    (∑ i ∈ S with ¬ (1 ≤ W*((2:ℝ)^i)^3 → A^15 ≤ z i ^ 15 * (W*((2:ℝ)^i)^3)),
      z i) ≤ 32*A := by
  let l (i : ℕ) := W*((2:ℝ)^i)^3
  refine separated_sum _ l z (n := 15) (B := 8) (by decide)
    (by norm_num) (by norm_num) (by norm_num) ?_ nn ap zero_lt_one ?_ ?_
  · intro i j ne le
    rcases lt_or_gt_of_ne ne with ij|ji
    · exact scale_step wp ij
    have pos : 0 < l j := by unfold l; positivity
    have jump : 8*l j ≤ l i := scale_step wp ji
    linarith only [le,pos,jump]
  · intro i hi
    exact (Classical.not_imp.mp (mem_filter.mp hi).2).1
  intro i hi
  rw [mul_one]
  exact (lt_of_not_ge (Classical.not_imp.mp (mem_filter.mp hi).2).2).le

/-- Both extra requirements hold on the very octave that pays the
two-column price. The constant is chosen before h and L. -/
theorem company_band {κ K : ℝ} (kp : 0 < κ) (ko : 1 ≤ K) :
    ∃ α : ℝ, 0 < α ∧ ∀ h L : ℝ, 0 < h → 1 ≤ L →
      ∀ (F : Finset Lattice) (q : Lattice → ℝ),
      (∀ p ∈ F, 1 ≤ length p) → (∀ p ∈ F, length p ^ 2 * h ≤ K^2) →
      (∀ p, 0 ≤ q p) → κ/8*(L*Real.sqrt h) < ∑ p ∈ F, q p →
      ∃ N : ℝ, 1 ≤ N ∧ ∃ G ⊆ F, (∀ p ∈ G, N ≤ length p ∧ length p ≤ 2*N) ∧
        let Q := L*Real.sqrt h
        let Z := ∑ p ∈ G, q p
        0 < Z ∧ Paying α Q h N Z ∧ α^16*(N*Real.sqrt h) ≤ (Z/Q)^16 ∧
          (1 ≤ Q*h*N^3 → α^15 ≤ (Z/Q)^15*(Q*h*N^3)) := by
  have kpos := zero_lt_one.trans_le ko
  let α := κ/(800*K)
  have ap : 0 < α := by unfold α; positivity
  refine ⟨α,ap,?_⟩
  intro h L hp lo F q keys cut nn large
  let Q := L*Real.sqrt h
  let A := α*Q
  let W := Q*h
  have qp : 0 < Q := mul_pos (zero_lt_one.trans_le lo) (Real.sqrt_pos.mpr hp)
  have pos : 0 < A := mul_pos ap qp
  have wp : 0 < W := mul_pos qp hp
  choose! idx level using fun p hp => exists_nat_pow_near (keys p hp) (by norm_num : (1:ℝ) < 2)
  let S := F.image idx
  let G (i : ℕ) := F.filter (fun p => idx p = i)
  let z (i : ℕ) := ∑ p ∈ G i, q p
  have zn (i) : 0 ≤ z i := sum_nonneg fun p _ => nn p
  have tot : (∑ i ∈ S, z i) = ∑ p ∈ F, q p :=
    sum_fiberwise_of_maps_to (g := idx) (fun p hp => mem_image_of_mem _ hp) q
  have top (i) (hi : i ∈ S) : (2:ℝ)^i * Real.sqrt h ≤ K := by
    obtain ⟨p,mem,rfl⟩ := mem_image.mp hi
    apply le_of_sq_le_sq _ kpos.le
    rw [mul_pow,Real.sq_sqrt hp.le]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (level p mem).1 2) hp.le).trans (cut p mem)
  let first (i : ℕ) := A^16*((2:ℝ)^i*Real.sqrt h) ≤ z i ^ 16
  let second (i : ℕ) := 1 ≤ W*((2:ℝ)^i)^3 → A^15 ≤ z i ^ 15 * (W*((2:ℝ)^i)^3)
  have enough : 10*A < ∑ i ∈ (S.filter first).filter second, z i := by
    have left := receipt_budget S z zn pos (Real.sqrt_pos.mpr hp) ko top
    have right := giving_budget (S.filter first) z zn pos wp
    have eq : κ/8*Q = 100*(A*K) := by unfold A α; field_simp; ring
    change κ/8*Q < ∑ p ∈ F, q p at large
    rw [eq,← tot,← sum_filter_add_sum_filter_not S first,
      ← sum_filter_add_sum_filter_not (S.filter first) second] at large
    linarith only [large,left,right,pos,le_mul_of_one_le_right pos.le ko]
  obtain ⟨i,hi,win⟩ := choose_octave _ z zn wp pos enough
  have a : first i := (mem_filter.mp (mem_filter.mp hi).1).2
  have b : second i := (mem_filter.mp hi).2
  have zp : 0 < z i := by
    refine (zn i).lt_of_ne fun eq => ?_
    have high : 0 < z i ^ 16 := lt_of_lt_of_le (by positivity) a
    simp [← eq] at high
  refine ⟨2^i,one_le_pow₀ (by norm_num),G i,filter_subset ..,?_,zp,
    win.imp And.right And.right,?_,?_⟩
  · intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    have bd := level p mem
    rw [eq,pow_succ,mul_comm] at bd
    exact ⟨bd.1,bd.2.le⟩
  · change α^16*((2:ℝ)^i*Real.sqrt h) ≤ (z i/Q)^16
    rw [div_pow (z i) Q,le_div_iff₀ (by positivity),mul_right_comm,← mul_pow]
    exact a
  intro high
  change α^15 ≤ (z i/Q)^15*(W*((2:ℝ)^i)^3)
  rw [div_pow (z i) Q,div_mul_eq_mul_div,le_div_iff₀ (by positivity),← mul_pow]
  exact b high

end
end APulso.CutFlow
