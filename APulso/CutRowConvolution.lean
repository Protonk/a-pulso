import APulso.CutLowEnergy

/-! For a fixed output compare the shorter input to a cutoff.
Its partner has at least half the output frequency. When both
inputs are high, their two squares suffice. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Brocot TerminalRows Set Filter
open scoped Topology
noncomputable section

private def inputCost (v : State) (R K : ℝ) (q : Lattice) : ℝ :=
  K * (if length q ≤ R then ‖v.val q‖ else 0) +
    (if R ≤ length q then ‖v.val q‖^2 else 0) / 2

private theorem inputCost_sum (v : State) {C R K : ℝ} (kn : 0 ≤ K)
    (low : (∑' q, if length q ≤ R then ‖v.val q‖ else 0) ≤ C*R)
    (high : (∑' q, if R ≤ length q then ‖v.val q‖^2 else 0) ≤ C/R) :
    ∃ D : ℝ, HasSum (inputCost v R K) D ∧ D ≤ K*(C*R) + (C/R)/2 := by
  have mass := (summable_masses v.property.1.1
    (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)).2.1
  have lo : Summable (fun q => if length q ≤ R then ‖v.val q‖ else 0) := by
    exact Summable.of_nonneg_of_le (fun _ => by split <;> positivity)
      (fun _ => by split <;> simp) mass
  have hi : Summable (fun q => if R ≤ length q then ‖v.val q‖^2 else 0) := by
    exact Summable.of_nonneg_of_le (fun _ => by split <;> positivity)
      (fun _ => by split <;> simp) (LineSupply.energy_sum v).summable
  exact ⟨_,(lo.hasSum.mul_left K).add (hi.hasSum.div_const 2),
    add_le_add (mul_le_mul_of_nonneg_left low kn) (div_le_div_of_nonneg_right high zero_le_two)⟩

private theorem partner_bound (v : State) {p q : Lattice} {A : ℝ}
    (pos : 0 < length p) (short : length q ≤ length (p-q))
    (cap : ∀ r, length r ^ 2 * ‖v.val r‖ ≤ A) :
    ‖v.val (p-q)‖ ≤ 4*A / length p ^ 2 := by
  have vec : vector p = vector q + vector (p-q) := by
    ext i
    fin_cases i <;> simp [vector]
  have tri : length p ≤ length q + length (p-q) := by
    unfold length
    rw [vec]
    exact norm_add_le _ _
  have far : length p ≤ 2 * length (p-q) := by linarith only [tri,short]
  apply (le_div_iff₀ (sq_pos_of_pos pos)).mpr
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le far 2)
    (norm_nonneg (v.val (p-q))),cap (p-q)]

private theorem split_input (v : State) {p : Lattice} (R : ℝ) {A : ℝ}
    (pos : 0 < length p)
    (cap : ∀ r, length r ^ 2 * ‖v.val r‖ ≤ A) (q : Lattice) :
    ‖v.val q‖ * ‖v.val (p-q)‖ ≤
      inputCost v R (4*A / length p ^ 2) q + inputCost v R (4*A / length p ^ 2) (p-q) := by
  let K := 4*A / length p ^ 2
  have an := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (cap p)
  have kn : 0 ≤ K := by unfold K; positivity
  have nn (r) : 0 ≤ inputCost v R K r := by
    unfold inputCost
    split_ifs <;> positivity
  have one (r) (short : length r ≤ length (p-r)) :
      ‖v.val r‖ * ‖v.val (p-r)‖ ≤ inputCost v R K r + inputCost v R K (p-r) := by
    by_cases low : length r ≤ R
    · refine le_trans ?_ (le_add_of_nonneg_right (nn _))
      rw [inputCost,if_pos low,mul_comm]
      exact (mul_le_mul_of_nonneg_right (partner_bound v pos short cap)
        (norm_nonneg _)).trans (le_add_of_nonneg_right (by split <;> positivity))
    have high := (not_le.mp low).trans_le short
    simp only [inputCost,if_neg low,if_neg high.not_ge,if_pos (not_le.mp low).le,
      if_pos high.le,mul_zero,zero_add]
    linarith only [sq_nonneg (‖v.val r‖ - ‖v.val (p-r)‖)]
  rcases le_total (length q) (length (p-q)) with le|ge
  · exact one q le
  have flip := one (p-q) (by simpa only [sub_sub_cancel] using ge)
  rwa [sub_sub_cancel,mul_comm,add_comm] at flip

/-- At a single date, a bound A on all squared-frequency weighted
amplitudes enters the nonlinear estimate with coefficient 8Cε.
Choosing the shorter input first allows every positive ε. -/
theorem row_convolution (v : State) {C A ε : ℝ}
    (cut : ∀ R : ℝ, 0 < R →
      (∑' p, if length p ≤ R then ‖v.val p‖ else 0) ≤ C*R ∧
      (∑' p, if R ≤ length p then ‖v.val p‖^2 else 0) ≤ C/R)
    (cap : ∀ q, length q ^ 2 * ‖v.val q‖ ≤ A)
    (pos : 0 < ε) (p : Lattice) :
    ‖bilinear v.val v.val p‖ ≤ 8*C*ε*A + C/ε := by
  have reg := lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
  have an := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (cap p)
  apply (LocalH3.pointwise reg reg v.property.1.2.2 p).trans
  by_cases zero : p = 0
  · have cn : 0 ≤ C := by
      have le := (cut 1 zero_lt_one).1
      rw [mul_one] at le
      exact (tsum_nonneg fun _ => by split <;> positivity).trans le
    rw [zero,show length 0 = 0 by simp [length,vector],zero_mul]
    positivity
  have kp := zero_lt_one.trans_le (frequency_gap zero)
  let R := ε * length p
  let K := 4*A / length p ^ 2
  obtain ⟨low,high⟩ := cut R (mul_pos pos kp)
  obtain ⟨D,sum,bound⟩ := inputCost_sum v (by unfold K; positivity : 0 ≤ K) low high
  have both : HasSum (fun q => inputCost v R K q + inputCost v R K (p-q)) (D+D) :=
    sum.add ((Equiv.subLeft p).hasSum_iff.mpr sum)
  have le : LocalH3.envelope v.val v.val p ≤ D+D := by
    have dom := split_input v R kp cap
    have sm := Summable.of_nonneg_of_le (fun _ => by positivity) dom both.summable
    exact hasSum_le dom sm.hasSum both
  refine (mul_le_mul_of_nonneg_left (le.trans (add_le_add bound bound)) kp.le).trans_eq ?_
  unfold K R
  field_simp
  ring

/-- Choose the fraction once for the whole run. Its additive cost
is independent of the date and of the bound on row amplitudes. -/
theorem row_convolution_half {u g : ℝ → State} {s T B : ℝ} (run : Run u g s T)
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * slopeSize (u t) ≤ B) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t ∈ Ico s T, ∀ A : ℝ, (∀ q, length q ^ 2 * ‖(u t).val q‖ ≤ A) →
      ∀ p : Lattice, ‖bilinear (u t).val (u t).val p‖ ≤ A/2 + H := by
  obtain ⟨C,cp,cut⟩ := cutoff_sums_of_slope run upper
  let ε := 1 / (16*(C+1))
  have pos : 0 < ε := by unfold ε; positivity
  have half : 8*C*ε ≤ 1/2 := by
    unfold ε
    field_simp
    linarith
  refine ⟨C/ε,by positivity,fun t ht A cap p => ?_⟩
  have an := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (cap p)
  exact (row_convolution _ (cut t ht) cap pos p).trans
    (add_le_add ((mul_le_mul_of_nonneg_right half an).trans_eq (by ring)) le_rfl)

end
end APulso.CutFlow
