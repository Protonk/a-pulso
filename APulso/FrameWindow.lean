import APulso.FrameInput
import APulso.ImpulseValue
import APulso.Restart

namespace APulso.Frame
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.TorusSeries Toromi.GlobalControl
open Toromi.Lifetime Toromi.PeriodicStability Set Filter
noncomputable section

theorem test_window (e : Point) (hne : ∀ k : Lattice, k ≠ 0 → rate e k ≠ 0)
    {g : ℝ → State} {H : ℝ} (hH : 0 ≤ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ t ∈ Icc 0 H, ∀ u : ℝ → State,
      Arc u (fun x => (moving e L g x).val) 0 t →
      ∀ φ : State → ℝ, StableTest φ →
      |arcWeight u 0 t * φ (u t) - coastValue t φ (u 0)| ≤ ε := by
  let δ := min 2 (ε / (12*H + 7))
  have hd : 0 < δ := by unfold δ; positivity
  have hd2 : δ ≤ 2 := min_le_left _ _
  have cost : δ * (12*H + 7) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 12*H + 7)).mp (min_le_right _ _)
  filter_upwards [input_small e hne hH cg δ hd] with L small
  intro t ht u hu φ test
  obtain ⟨F,data⟩ := Primitive.has_input (moving e L g) ht.1
    ((moving_continuous e L cg).mono (Icc_subset_Icc le_rfl ht.2))
  apply (hu.impulse_test_value data ht.1 hd.le hd2 (Primitive.origin _ _) (small t ht) test).trans
  linarith only [cost, mul_le_mul_of_nonneg_left ht.2 hd.le,
    mul_le_mul_of_nonneg_left hd2 (mul_nonneg hd.le ht.1)]

theorem window (e : Point) (hne : ∀ k : Lattice, k ≠ 0 → rate e k ≠ 0)
    {g : ℝ → State} {H : ℝ} (hH : 0 ≤ H)
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ t ∈ Icc 0 H, ∀ u : ℝ → State,
      Arc u (fun x => (moving e L g x).val) 0 t →
      |arcWeight u 0 t * observable (u t) - observable (u 0)| ≤ ε := by
  filter_upwards [test_window e hne hH cg ε he] with L ok
  intro t ht u hu
  simpa only [coastValue_observable (u 0) ht.1] using ok t ht u hu observable stable_observable

end
end APulso.Frame
