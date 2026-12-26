import Toromi.LifetimeComparisonApproximation

/-! A uniform Wiener bound gives finite nets in the inverse-frequency
norm. The centers come from the original family, even if its projection
to a finite Fourier cube is not closed. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability
noncomputable section

private theorem wiener_summable (u : State) : Summable (fun k => ‖u.val k‖) :=
  (summable_masses u.property.1.1
    (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)).2.1

/-- On the cube, inverse length costs at most one per row. Outside,
the two Wiener masses are discounted by at least the cutoff. -/
theorem wiener_cube_bound (u v : State) {N : ℕ} (hn : 0 < N) {δ : ℝ}
    (close : ∀ k ∈ cube N, ‖u.val k - v.val k‖ ≤ δ) :
    minusOne (u.val - v.val) ≤
      (cube N).card * δ + (N : ℝ)⁻¹ * (wiener u.val + wiener v.val) := by
  have low (k) (hk : k ∈ cube N) : negativeRow (u.val - v.val) k ≤ δ := by
    refine le_trans ?_ (close k hk)
    by_cases h : k = 0
    · simp [negativeRow, h, u.property.1.1, v.property.1.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (frequency_gap h))
  have high (k) (hk : k ∉ cube N) :
      negativeRow (u.val - v.val) k ≤ (N : ℝ)⁻¹ * (‖u.val k‖ + ‖v.val k‖) := by
    have gap : N < radius k := by simpa [mem_cube] using hk
    have len : (N : ℝ) ≤ length k := (Nat.cast_le.mpr gap.le).trans (radius_le k)
    exact mul_le_mul (inv_anti₀ (Nat.cast_pos.mpr hn) len) (norm_sub_le ..)
      (norm_nonneg _) (by positivity)
  have mass (a : State) (S : Finset Sobolev.Lattice) :
      ∑ k ∈ S, ‖a.val k‖ ≤ wiener a.val :=
    (wiener_summable a).sum_le_tsum S (fun _ _ => norm_nonneg _)
  apply Real.tsum_le_of_sum_le (negativeRow_nonneg _)
  intro S
  rw [← Finset.sum_inter_add_sum_sdiff S (cube N)]
  apply add_le_add
  · apply (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun k _ _ => negativeRow_nonneg _ k)).trans
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum low
  · apply (Finset.sum_le_sum (fun k hk => high k (Finset.mem_sdiff.mp hk).2)).trans
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (mass u _) (mass v _)) (by positivity)

variable {H : Type*} (u : H → State) {K ε : ℝ}

private theorem finite_rows (bound : ∀ h, wiener (u h).val ≤ K)
    (S : Finset Sobolev.Lattice) {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset H, ∀ h, ∃ g ∈ s, ∀ k ∈ S, ‖(u h).val k - (u g).val k‖ ≤ δ := by
  let rows (h : H) (k : ↥S) := (u h).val k
  have tb : TotallyBounded (Set.range rows) := by
    apply (isCompact_closedBall (0 : ↥S → CVec) K).totallyBounded.subset
    rintro _ ⟨h, rfl⟩
    have row (k) : ‖(u h).val k‖ ≤ K :=
      ((wiener_summable (u h)).le_tsum k (fun _ _ => norm_nonneg _)).trans (bound h)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (row 0))).mpr fun k => row k
  obtain ⟨t, sub, fin, cover⟩ := Metric.finite_approx_of_totallyBounded tb δ hd
  obtain ⟨s, _, fs, eq⟩ := fin.exists_subset_finite_image_eq
    (show t ⊆ rows '' Set.univ by rwa [Set.image_univ])
  refine ⟨fs.toFinset, fun h => ?_⟩
  obtain ⟨x, hx, near⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_range_self h))
  obtain ⟨g, hg, rfl⟩ := (show x ∈ rows '' s by rwa [eq])
  refine ⟨g, fs.mem_toFinset.mpr hg, fun k hk => ?_⟩
  have atRow := dist_le_pi_dist (rows h) (rows g) ⟨k, hk⟩
  rw [dist_eq_norm] at atRow
  exact atRow.trans (Metric.mem_ball.mp near).le

/-- No regularity bound beyond membership in State is needed to choose
the cutoff. Each representative is an index of the supplied family. -/
theorem wiener_net (bound : ∀ h, wiener (u h).val ≤ K) (he : 0 < ε) :
    ∃ s : Finset H, ∀ h, ∃ g ∈ s, minusOne ((u h).val - (u g).val) ≤ ε := by
  obtain ⟨N, large⟩ := exists_nat_gt (max 0 ((K + K) / (ε/2)))
  have hn := (le_max_left _ _).trans_lt large
  have tail : (N : ℝ)⁻¹ * (K + K) ≤ ε/2 :=
    (inv_mul_le_iff₀ hn).mpr ((div_le_iff₀ (half_pos he)).mp
      ((le_max_right _ _).trans large.le))
  have card : (0 : ℝ) < (cube N).card := by rw [card_cube]; positivity
  obtain ⟨s, near⟩ := finite_rows u bound (cube N) (div_pos (half_pos he) card)
  refine ⟨s, fun h => ?_⟩
  obtain ⟨g, hg, close⟩ := near h
  refine ⟨g, hg, (wiener_cube_bound _ _ (Nat.cast_pos.mp hn) close).trans ?_⟩
  rw [mul_div_cancel₀ _ card.ne']
  exact (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (add_le_add (bound h) (bound g))
    (by positivity : 0 ≤ (N : ℝ)⁻¹)).trans tail)).trans_eq (add_halves ε)

/-- Number the representatives and choose a nearby one for every index.
This also covers the empty family. -/
theorem wiener_catalogue (bound : ∀ h, wiener (u h).val ≤ K) (he : 0 < ε) :
    ∃ (n : ℕ) (rep : Fin n → H) (pick : H → Fin n),
      ∀ h, minusOne ((u h).val - (u (rep (pick h))).val) ≤ ε := by
  obtain ⟨s, cover⟩ := wiener_net u bound he
  choose g mem near using cover
  refine ⟨s.card, fun i => (s.equivFin.symm i).val,
    fun h => s.equivFin ⟨g h, mem h⟩, fun h => ?_⟩
  simpa only [Equiv.symm_apply_apply] using near h

end
end APulso
