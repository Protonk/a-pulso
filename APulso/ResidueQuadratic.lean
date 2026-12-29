import APulso.ResidueHeat
import APulso.ResidueCount

/-! With a quadratic count the same heat estimate spends X in place
of E. Finiteness of this new bill is a separate hypothesis. -/

namespace APulso.ResidueSource
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot MeasureTheory Set RelayRoots
open RelayMotion (Mask interior received)
noncomputable section

variable {Q : Lattice → Set Lattice} {C : ℝ}

structure QuadraticSelection (S : Mask) (U : ℝ → ℝ) (s t : ℝ) : Prop where
  measurable : ∀ k q, MeasurableSet {r | r ∈ Ioo s t ∧ q ∈ S r k}
  fits : ∀ r ∈ Ioo s t, Quadratic (S r) (U r)

/-- Give the zero key weight one. It is counted at radius one but
contributes nothing to X since states have zero mean. -/
theorem Quadratic.weighted (h : Quadratic Q C) (hc : 0 ≤ C) :
    Weighted Q (fun p => max 1 (length p)) (2*C) := by
  intro k r hr P cover
  have sparse : ResidueCount.Sparse P (fun p => max 1 (length p)) C := by
    intro t _ A sub atMost
    rcases A.eq_empty_or_nonempty with rfl|ne
    · simpa using mul_nonneg hc (sq_nonneg t)
    obtain ⟨p,hp⟩ := ne
    apply h k t ((le_max_left ..).trans (atMost p hp)) A
    exact fun j hj => ⟨(le_max_right ..).trans (atMost j hj), (cover j (sub hj)).2⟩
  exact ResidueCount.low sparse hc (zero_lt_one.trans_le hr)
    (fun _ _ => zero_lt_one.trans_le (le_max_left ..))
    (fun p hp => max_le hr (cover p hp).1)

theorem Quadratic.cost (h : Quadratic Q C) (u : State) (hc : 0 ≤ C) (R : Finset Lattice) :
    (∑ k ∈ R, RelaySource.d u Q k ^ 2 / length k) ≤ 32 * C * X u * slopeSize u := by
  have pay (F : Finset Lattice) : (∑ i ∈ F, max 1 (length i) * ‖u.val i‖^2) ≤ X u := by
    refine le_trans (b := ∑ i ∈ F, length i * ‖u.val i‖^2) ?_ ?_
    · apply le_of_eq
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = 0
      · simp [hi,u.property.1.1]
      rw [max_eq_right (frequency_gap hi)]
    exact ((X_sum u).summable.sum_le_tsum F
      (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))).trans_eq (X_sum u).tsum_eq
  exact ((h.weighted hc).cost u (by positivity)
    (fun _ => zero_lt_one.trans_le (le_max_left ..)) pay R).trans_eq (by ring)

variable {s t : ℝ} {u : ℝ → State} {f : ℝ → Coeffs} {S : Mask} {U : ℝ → ℝ}

theorem QuadraticSelection.closed (sel : QuadraticSelection S U s t)
    (hu : ∀ r ∈ Icc s t, 0 ≤ U r) (r : ℝ) (hr : r ∈ Icc s t) :
    Quadratic (interior S s t r) (U r) := by
  intro k R hR P cover
  by_cases hi : r ∈ Ioo s t
  · apply sel.fits r hi k R hR P
    intro p hp
    obtain ⟨le,q,hq,eq⟩ := cover p hp
    exact ⟨le,q,hq.2,eq⟩
  have empty : P = ∅ := Finset.eq_empty_of_forall_notMem (by
    intro p hp
    obtain ⟨_,q,hq,_⟩ := cover p hp
    exact hi hq.1)
  simpa [empty] using mul_nonneg (hu r hr) (sq_nonneg R)

/-- A quadratic count costs the first moment X of the shorter input. -/
theorem quadratic_heat (arc : Arc u f s t) (st : s ≤ t)
    (sel : QuadraticSelection S U s t) (hu : ∀ r ∈ Icc s t, 0 ≤ U r)
    (ia : IntervalIntegrable (fun r => U r * X (u r) * slopeSize (u r)) volume s t) :
    Summable (fun k => length k * received u S s t k ^ 2) ∧
    (∑' k, length k * received u S s t k ^ 2) ≤
      32 * ∫ r in s..t, U r * X (u r) * slopeSize (u r) := by
  apply transmit arc st sel.measurable ia
  intro r hr R
  exact ((sel.closed hu r hr).cost (u r) (hu r hr) R).trans_eq (by ring)

end
end APulso.ResidueSource
