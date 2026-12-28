import APulso.VisibleWork
import APulso.WorkTail
import APulso.WindowBudget

/-! After choosing a visit, choose how far to look back. An earlier
measurement of the squared slope can pay for a shorter interval. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.Lifetime Set Filter Topology
noncomputable section

private theorem add_window (u : State) (S T : Set Lattice) {N : ℕ} {L : ℝ}
    (hL : 1 ≤ L)
    (rise : (N:ℝ) * (1 + slopeSize u) < production u - loss u)
    (paid : 2 * (2*L) * absoluteRedistribution u S < 6 * production u)
    (cost : (2*L)^2 * amplitudeSum u T ^ 2 ≤ N) :
    2 * L * absoluteRedistribution u (S ∪ T) < 6 * production u ∧
      ∃ k ∉ S ∪ T, 0 < redistribution u k := by
  have price := redistribution_price u T (show 0 ≤ 2*L by linarith)
  have y : 0 ≤ slopeSize u := sq_nonneg _
  have both : 2 * L * absoluteRedistribution u (S ∪ T) < 6 * production u := by
    apply (mul_le_mul_of_nonneg_left (absoluteRedistribution_union u S T)
      (show 0 ≤ 2 * L by linarith)).trans_lt
    linarith only [rise,paid,price,mul_le_mul_of_nonneg_right cost y,Nat.cast_nonneg (α := ℝ) N]
  have nn : 0 ≤ absoluteRedistribution u (S ∪ T) := tsum_nonneg fun _ => abs_nonneg _
  exact ⟨both,positive_outside u _ ((le_mul_of_one_le_left nn (by linarith : 1 ≤ 2*L)).trans_lt both)⟩

/-- One tolerance serves every exclusion list and admissible earlier date.
The row and the instant of positive work may depend on both choices. -/
theorem late_recent_work {a : State} {H r L : ℝ} (stop : PeriodicIVP.flow.limit a = some H)
    (hr : r ∈ Ico 0 H) (hL : 1 ≤ L) :
    ∀ᶠ N : ℕ in atTop, ∃ s ∈ Ioo (opening H N) (start H N),
      s ∈ (flowPrefix a).attained ∧ r < s ∧ InteriorZeros a s ∧
      let w := PeriodicIVP.flow.value a
      let u := w s
      slopeSize u < (N:ℝ)/16384 ∧ (N:ℝ) * (1 + slopeSize u) < production u - loss u ∧
      ∀ c : Lattice → ℝ, (∀ k, 0 ≤ c k) → ∀ᶠ δ in 𝓝[>] (0:ℝ),
        ∀ F : Finset Lattice, F.card ≤ N →
        ∀ b : ℝ, 0 ≤ b → ∀ m : ℕ, 0 < m → 2 / (m:ℝ)^2 ≤ s-b →
          (2*L)^2 * (104 * m * min ((m:ℝ)^2 * energy (w b)) (slopeSize (w b))) ≤ N →
          let S := coveredKeys u (w r) N F ∪ {k | |rowWork u k| ≤ δ * c k}
          let T := slowKeys u (w b) (s-b)
          2 * L * absoluteRedistribution u (S ∪ T) < 6 * production u ∧
          ∃ k ∉ F, Real.sqrt N * ‖(w r).val k‖ < ‖u.val k‖ ∧
            0 < redistribution u k ∧ δ * c k < |rowWork u k| ∧ k ∉ T ∧
            ∃ t ∈ Ico b s, (∀ z ∈ Icc t s, ‖u.val k‖ ^ 2 / 2 < ‖(w z).val k‖ ^ 2) ∧
              length k ^ 2 * (‖(w t).val k‖ ^ 2 / 2 + ‖u.val k‖ ^ 2 / 4) < rowWork (w t) k := by
  filter_upwards [late_visible_work stop hr (show 1 ≤ 2*L by linarith)] with n visit
  obtain ⟨s,time,live,rs,zeros,cap,rise,tests⟩ := visit
  refine ⟨s,time,live,rs,zeros,cap,rise,?_⟩
  intro c hc
  filter_upwards [tests c hc] with δ tol
  intro F size b hb m hm lag budget S T
  have cost := (mul_le_mul_of_nonneg_left
    (slowKeys_budget (PeriodicIVP.flow.value a s) (PeriodicIVP.flow.value a b) hm lag)
    (sq_nonneg (2*L))).trans budget
  obtain ⟨paid,k,outside,pos⟩ := add_window _ S T hL rise (tol F size).1 cost
  obtain ⟨other,fast⟩ := not_or.mp outside
  obtain ⟨ordinary,visible⟩ := not_or.mp other
  obtain ⟨absent,large⟩ := not_or.mp ordinary
  have bs := sub_nonneg.mp (le_trans (by positivity) lag)
  exact ⟨paid,k,absent,lt_of_not_ge large,pos,lt_of_not_ge visible,fast,
    work_on_tail hb bs live k (lt_of_not_ge fast)⟩

end
end APulso.Brocot
