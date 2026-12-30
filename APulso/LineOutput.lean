import APulso.LinePeak
import APulso.LineSparse
import APulso.ReturnMass

/-! Thin choices of transporting inputs give uniformly small tails at
the output. No counting hypothesis is imposed on the other input. -/

namespace APulso.LineOutput
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows LineScale Set Filter Finset
open scoped Topology InnerProductSpace
noncomputable section

def term (x : Coeffs) (k p : Lattice) := projection k (advectTerm x x k p)

variable {u g : ℝ → State} {s T : ℝ} {C ε : ℝ}

theorem bound (v : State) (k p : Lattice) :
    ‖term v.val k p‖ ≤ (‖v.val p‖ * ‖v.val (k-p)‖) * length k := by
  simpa only [term, Brocot.incoming, sub_sub_cancel, mul_comm, mul_left_comm, mul_assoc] using
    ReturnQuota.at_output v k (k-p)

/-- Only the transporting input needs the sparse cutoff. Sum the
other square over the entire lattice by the involution p ↦ k−p. -/
theorem products (h : Run u g s T) (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ N : ℕ, ∀ t ∈ Ico s T, ∀ k : Lattice, ∀ F : Finset Lattice, Thin C F →
      (∀ p ∈ F, (2:ℝ)^N ≤ length p) →
      (∑ p ∈ F, ‖(u t).val p‖ * ‖(u t).val (k-p)‖) ≤ ε := by
  obtain ⟨d,env⟩ := LinePeak.exists_envelope h
  let M := RelayLate.reserve (u s) g s T + 1
  have pos : 0 < M := add_pos_of_nonneg_of_pos
    ((energy_nn _).trans (h.energy_le (show s ∈ Ico s T from ⟨le_rfl, h.lt⟩))) zero_lt_one
  obtain ⟨N,cut⟩ := env.sparse hc (show 0 < ε^2 / M by positivity)
  refine ⟨N,fun t ht k F thin high => ?_⟩
  have a := cut (u t).val (env.row t ht) F thin high
  have series : HasSum (fun p => ‖(u t).val (k-p)‖^2) (energy (u t)) :=
    (Equiv.subLeft k).hasSum_iff.mpr (LineSupply.energy_sum _)
  have b : (∑ p ∈ F, ‖(u t).val (k-p)‖^2) ≤ M :=
    (series.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans
      (series.tsum_eq.trans_le ((h.energy_le ht).trans (le_add_of_nonneg_right zero_le_one)))
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => by positivity) he.le).mp
  exact (sum_mul_sq_le_sq_mul_sq F _ _).trans ((mul_le_mul a.le b
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ pos.ne'))

theorem small (h : Run u g s T) (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ N : ℕ, ∀ t ∈ Ico s T, ∀ k : Lattice, ∀ F : Finset Lattice, Thin C F →
      (∀ p ∈ F, (2:ℝ)^N ≤ length p) →
      (∑ p ∈ F, ‖term (u t).val k p‖) ≤ ε * length k := by
  obtain ⟨N,cut⟩ := products h hc he
  refine ⟨N,fun t ht k F thin high => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (cut t ht k F thin high) (norm_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun p _ => bound _ _ _

theorem term_limit (h : Run u g s T) (k p : Lattice) :
    Tendsto (fun t => term (u t).val k p) (𝓝[<] T) (𝓝 (term (trace u T) k p)) := by
  have a : Tendsto (fun t => advectTerm (u t).val (u t).val k p)
      (𝓝[<] T) (𝓝 (advectTerm (trace u T) (trace u T) k p)) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.inner (h.tendsto p))).smul (h.tendsto (k-p))
  exact a.sub (((tendsto_const_nhds.inner a).div_const _).smul tendsto_const_nhds)

private theorem low_cube {q : Lattice} {N : ℕ} (low : ¬(2:ℝ)^N ≤ length q) :
    q ∈ cube (2^N) := by
  rw [mem_cube]
  exact_mod_cast (radius_le q).trans (lt_of_not_ge low).le

private theorem diff (h : Run u g s T) (k p : Lattice) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ‖term (u t).val k p - term (trace u T) k p‖ ≤ ε * length k := by
  by_cases hk : k = 0
  · have zero (v : State) : term v.val k p = 0 := by
      apply norm_le_zero_iff.mp
      have z : length k = 0 := by simp [hk, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      exact (bound v k p).trans_eq (by rw [z, mul_zero])
    have lim : term (trace u T) k p = 0 := tendsto_nhds_unique (term_limit h k p)
      (by simp_rw [zero]; exact tendsto_const_nhds)
    exact Eventually.of_forall fun t => by
      rw [zero, lim, sub_zero, norm_zero]
      exact mul_nonneg he.le (norm_nonneg _)
  have pos : 0 < ε * length k := mul_pos he (zero_lt_one.trans_le (frequency_gap hk))
  filter_upwards [((term_limit h k p).eventually (Metric.ball_mem_nhds _ pos))] with t ht
  simpa only [dist_eq_norm] using (Metric.mem_ball.mp ht).le

/-- Fix just the first input. If the second input escapes, charge
it as a singleton. Otherwise there are finitely many possible outputs. -/
theorem one (h : Run u g s T) (p : Lattice) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ∀ k : Lattice,
      ‖term (u t).val k p - term (trace u T) k p‖ ≤ ε * length k := by
  obtain ⟨N,cut⟩ := products h zero_le_one (half_pos he)
  have finite : ∀ᶠ t in 𝓝[<] T, ∀ q ∈ cube (2^N),
      ‖term (u t).val (p+q) p - term (trace u T) (p+q) p‖ ≤ ε * length (p+q) :=
    (eventually_all_finset _).mpr fun q _ => diff h _ _ he
  filter_upwards [finite, Ico_mem_nhdsLT h.lt] with t smallQ ht k
  by_cases high : (2:ℝ)^N ≤ length (k-p)
  · have thin : Thin 1 {k-p} := by
      intro n
      have a : (band {k-p} n).card ≤ 1 :=
        (Finset.card_filter_le _ _).trans (Finset.card_singleton _).le
      rw [one_mul]
      exact le_trans (by exact_mod_cast a : ((band {k-p} n).card : ℝ) ≤ 1) (one_le_pow₀ one_le_two)
    have cap (r : ℝ) (hr : r ∈ Ico s T) :
        ‖term (u r).val k p‖ ≤ ε / 2 * length k := by
      have prod := cut r hr k _ thin (by simpa using high)
      rw [sum_singleton, sub_sub_cancel, mul_comm] at prod
      exact (bound _ _ _).trans (mul_le_mul_of_nonneg_right prod (norm_nonneg _))
    have lim := le_of_tendsto (term_limit h k p).norm
      (mem_of_superset (Ico_mem_nhdsLT h.lt) cap)
    exact (norm_sub_le _ _).trans ((add_le_add (cap t ht) lim).trans_eq (by ring))
  simpa using smallQ (k-p) (low_cube high)

private theorem tails (h : Run u g s T) (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ N : ℕ, ∀ t ∈ Ico s T, ∀ k : Lattice, ∀ F : Finset Lattice, Thin C F →
      (∀ p ∈ F, (2:ℝ)^N ≤ length p) →
      (∑ p ∈ F, ‖term (u t).val k p - term (trace u T) k p‖) ≤ ε * length k := by
  obtain ⟨N,cut⟩ := small h hc (half_pos he)
  refine ⟨N,fun t ht k F thin high => ?_⟩
  have lim : (∑ p ∈ F, ‖term (trace u T) k p‖) ≤ ε / 2 * length k := by
    apply le_of_tendsto (tendsto_finsetSum F fun p _ => (term_limit h k p).norm)
    filter_upwards [Ico_mem_nhdsLT h.lt] with r hr using cut r hr k F thin high
  apply (sum_le_sum (fun p _ => norm_sub_le (term (u t).val k p) (term (trace u T) k p))).trans
  rw [sum_add_distrib]
  exact (add_le_add (cut t ht k F thin high) lim).trans_eq (by ring)

/-- Uniform substitution of the trace in every ordered product.
The output and the entire thin selection may change with the date. -/
theorem substitution (h : Run u g s T) (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[<] T, ∀ k : Lattice, ∀ F : Finset Lattice, Thin C F →
      (∑ p ∈ F, ‖term (u t).val k p - term (trace u T) k p‖) ≤ ε * length k := by
  obtain ⟨N,cut⟩ := tails h hc (half_pos he)
  let P := cube (2^N)
  let δ := (ε/2) / ((P.card:ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have dec : (P.card:ℝ) * δ ≤ ε/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have lows : ∀ᶠ t in 𝓝[<] T, ∀ p ∈ P, ∀ k : Lattice,
      ‖term (u t).val k p - term (trace u T) k p‖ ≤ δ * length k :=
    (eventually_all_finset _).mpr fun p _ => one h p hd
  filter_upwards [lows, Ico_mem_nhdsLT h.lt] with t low ht k F thin
  let A (p : Lattice) := (2:ℝ)^N ≤ length p
  have sub : (F.filter fun p => ¬A p) ⊆ P := fun _ hp => low_cube (mem_filter.mp hp).2
  rw [← sum_filter_add_sum_filter_not F A]
  refine le_trans (add_le_add
    (cut t ht k _ (thin.mono (filter_subset A F)) (fun _ hp => (mem_filter.mp hp).2)) ?_)
    (show ε / 2 * length k + ε / 2 * length k ≤ ε * length k from le_of_eq (by ring))
  apply (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => norm_nonneg _).trans
  apply (sum_le_sum (fun p hp => low p hp k)).trans
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right dec (norm_nonneg _)

end
end APulso.LineOutput
