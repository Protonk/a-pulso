import APulso.FiniteReadings
import APulso.FirstDifference

/-! The finite and accumulating experiments differ even on bounded pulses
with a positive first departure. All sampled replays actually exist. -/

namespace APulso.Nine.Pulse
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {s H A : ℝ}

/-- A common range of kicks for every velocity profile bounded by A. -/
structure Allowed (s H A ε : ℝ) : Prop where
  ne : ε ≠ 0
  feedback : |ε| * (H-s) < 1
  budget : 3 * |ε| < Real.exp (-(H-s)*A^2)

private theorem floor_weight (a : Pulse s H A) (st : s ≤ H) :
    Real.exp (-(H-s)*A^2) ≤ arcWeight (ux a.f) s H := by
  rw [arcWeight, Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  simp only [ux, Wave.cosine_wiener, xNorm, mul_one]
  have c := a.continuous.abs.pow 2
  apply le_trans (b := ∫ _ in s..H, A^2)
  · exact intervalIntegral.integral_mono_on st (c.intervalIntegrable s H)
      intervalIntegrable_const fun t ht => pow_le_pow_left₀ (abs_nonneg _) (a.bound t ht) _
  rw [intervalIntegral.integral_const,smul_eq_mul]

theorem replay (a : Pulse s H A) (hs : 0 ≤ s) (st : s ≤ H)
    {ε : ℝ} (he : Allowed s H A ε) :
    ∃ u, Transverse a.f (a.slope+a.f) s H ε u := by
  have price := he.budget.trans_le (floor_weight a st)
  obtain ⟨u,jump,hu⟩ := (x_arc _ _ a.deriv 0 H).replay
    (x_force _ _ a.deriv a.cont).continuousOn ⟨hs,st⟩ (kick ε) (by rwa [kick_size])
  exact ⟨u,hu,jump⟩

private def amplitude (hs : 0 ≤ s) (st : s ≤ H) (e : {ε // Allowed s H A ε}) :
    Reading s H A where
  gives a x := ∃ z, RowSystem z a.f e.val s H ∧ (z 1 H).im = x
  total a := by
    obtain ⟨u,hu⟩ := a.replay hs st e.property
    exact ⟨_,_,change_system (x_arc _ _ a.deriv s H) hu.path hu.jump e.property.ne,rfl⟩
  linear := by
    rintro a b x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩ p q cap
    exact ⟨_,hz.combine hw p q,by simp [Complex.real_smul]⟩

private def coefficient (s H A : ℝ) (n : ℕ) : Reading s H A where
  gives a x := order a.f s (2*n) 1 H = x
  total a := ⟨_,rfl⟩
  linear := by
    rintro a b x y rfl rfl p q cap
    exact order_mix a.continuous b.continuous p q s (2*n) 1 H

private theorem quiet (hs : 0 ≤ s) (st : s ≤ H)
    (e : {ε // Allowed s H A ε}) (a : Pulse s H A) (zero : (amplitude hs st e).gives a 0) :
    ∃ u, Transverse a.f (a.slope+a.f) s H e.val u ∧ test (u H) = 0 := by
  obtain ⟨u,hu⟩ := a.replay hs st e.property
  refine ⟨u,hu,?_⟩
  obtain ⟨z,hz,z0⟩ := zero
  have hw := change_system (x_arc _ _ a.deriv s H) hu.path hu.jump e.property.ne
  rw [hz.unique hw st e.property.feedback 1] at z0
  have val := (driven_rows hw e.property.ne st e.property.feedback).1
  simp [change,x_row,val, e.property.ne] at z0
  exact z0

/-- The same profile produces a nonzero reading at all sufficiently
small nonzero amplitudes, as witnessed by actual replays. -/
theorem visible {a : Pulse s H A} (hs : 0 ≤ s) (st : s ≤ H) (beginning : a.Begins s) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), ∃ u, Transverse a.f (a.slope+a.f) s H ε u ∧ test (u H) ≠ 0 := by
  obtain ⟨_,d,dh,pos,hit⟩ := beginning
  obtain ⟨n,hn⟩ := (high_orders_positive a.continuous dh.le pos hit).exists
  obtain ⟨v,hv⟩ := small_transverse a.deriv a.cont hs st
  have clear : ∀ᶠ ε in 𝓝[≠] (0:ℝ), test (v ε H) ≠ 0 := by
    apply not_frequently.mp
    intro h
    apply hn.ne'
    apply orders_of_zeros (z := fun ε => change (v ε) a.f ε) a.continuous _ _ st
    apply (h.and_eventually (hv.and (small_feedback s H))).mono
    rintro ε ⟨zero,he,ne,small⟩
    have hz := change_system (x_arc _ _ a.deriv s H) he.path he.jump ne
    exact ⟨hz,by simp [change,x_row,(driven_zero hz ne st small zero).1]⟩
  filter_upwards [hv,clear] with ε h₁ h₂ using ⟨v ε,h₁,h₂⟩

/-- Any finite collection of allowed amplitudes and any finite selection
of even transfer coefficients can be silenced simultaneously. The pulse
still has a positive beginning, hence is visible on a smaller punctured
neighborhood of zero. -/
theorem miss_finite_tests (hs : 0 ≤ s) (st : s < H) (pos : 0 < A)
    (kicks : List {ε // Allowed s H A ε}) (orders : List ℕ) :
    ∃ a : Pulse s H A, a.Begins s ∧
      (∀ e ∈ kicks, ∃ u, Transverse a.f (a.slope+a.f) s H e.val u ∧ test (u H) = 0) ∧
      (∀ n ∈ orders, order a.f s (2*n) 1 H = 0) ∧
      (∀ᶠ ε in 𝓝[≠] (0:ℝ), ∃ u, Transverse a.f (a.slope+a.f) s H ε u ∧ test (u H) ≠ 0) := by
  obtain ⟨a,ha,kill⟩ := finite_silence pos
    (kicks.map (amplitude hs st.le) ++ orders.map (coefficient s H A)) le_rfl st
  refine ⟨a,ha,?_,?_,visible hs st.le ha⟩
  · intro e he
    exact quiet hs st.le e a (kill _ (List.mem_append_left _ (List.mem_map_of_mem he)))
  · intro n hn
    exact kill (coefficient s H A n) (List.mem_append_right _ (List.mem_map_of_mem hn))

end
end APulso.Nine.Pulse
