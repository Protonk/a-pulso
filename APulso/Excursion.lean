import APulso.Geometry
import APulso.Disturbance

/-! Prescribe one differentiable amplitude on two unit-frequency
backgrounds. Their scalar readings agree throughout. A horizontal
carrier with the second wavevector superposes exactly on that arc. -/

namespace APulso

open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set
open scoped InnerProductSpace
noncomputable section

namespace Wave

/-- Transverse polarizations sharing a frequency do not advect one another. -/
theorem cosine_parallel {p q : Mode} (same : p.k = q.k) (x y : ℝ) :
    bilinear (cosine p x).val (cosine q y).val = 0 := by
  funext k
  have zero (l : Sobolev.Lattice) : advectTerm (rows p ((x:ℂ)/2)) (rows q ((y:ℂ)/2)) k l = 0 := by
    have tr : inner ℂ (freq q.k) (rows p ((x:ℂ)/2) l) = 0 := by
      rw [← same, rows]
      split_ifs <;> simp [inner_smul_right, p.div]
    rw [advectTerm]
    by_cases h : k-l = q.k ∨ k-l = -q.k
    · rcases h with h | h
      · rw [h, tr, mul_zero, zero_smul]
      · rw [h, freq_neg, inner_neg_left, tr, neg_zero, mul_zero, zero_smul]
    rw [rows_off q _ (by simpa using h), smul_zero]
  simp [cosine, harmonic, bilinear, zero, projection]

theorem cosine_unit_reading (p : Mode) (len : length p.k = 1) (unit : ‖p.v‖ = 1) (x : ℝ) :
    observable (cosine p x) = Real.exp (-x^2 / 2) := by
  have line : HeatLine 1 (cosine p x) (fun c => cosine p (c*x)) |x| := by
    refine ⟨zero_lt_one, fun c => ?_, fun c => ?_, ?_⟩
    · rw [cosine_scaled p (c*x), cosine_scaled p x, mul_smul]
    · rw [cosine_eigen, len]
    · rw [cosine_wiener, unit, one_mul, mul_one]
  simpa only [sq_abs] using line.reading

end Wave

namespace Nine

private theorem cosine_cont (p : Wave.Mode) {a : ℝ → ℝ} (ca : Continuous a) :
    Continuous (fun t => hilbert5 (Wave.cosine p (a t))) := by
  apply (ca.smul (continuous_const (y := hilbert5 (Wave.cosine p 1)))).congr
  intro t
  apply lp.ext
  funext k
  change a t • length k ^ 5 • (Wave.cosine p 1).val k =
    length k ^ 5 • (Wave.cosine p (a t)).val k
  rw [Wave.cosine_scaled p (a t), Pi.smul_apply, smul_comm]

private theorem cosine_arc (p : Wave.Mode) (len : length p.k = 1)
    (a a' : ℝ → ℝ) (da : ∀ t, HasDerivAt a (a' t) t) (s H : ℝ) :
    Arc (fun t => Wave.cosine p (a t)) (fun t => (Wave.cosine p ((a'+a) t)).val) s H := by
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun t => (da t).continuousAt
  constructor
  · apply ((ca.smul (continuous_const (y := hilbert3 (Wave.cosine p 1)))).continuousOn).congr
    intro t _
    apply lp.ext
    funext k
    change length k ^ 3 • (Wave.cosine p (a t)).val k =
      a t • length k ^ 3 • (Wave.cosine p 1).val k
    rw [Wave.cosine_scaled p (a t), Pi.smul_apply, smul_comm]
  · intro t _ k
    rw [Wave.cosine_eigen, len, one_pow, Pi.smul_apply, neg_smul, one_smul,
      Wave.cosine_scaled p ((a' + a) t), Pi.add_apply]
    simp only [Wave.cosine_scaled p (a _), Pi.smul_apply, add_smul]
    rw [add_left_comm, neg_add_cancel, add_zero]
    exact ((da t).smul_const ((Wave.cosine p 1).val k)).hasDerivWithinAt

theorem x_arc (a a' : ℝ → ℝ) (da : ∀ t, HasDerivAt a (a' t) t) (s H : ℝ) :
    Arc (ux a) (fun t => (ux (a'+a) t).val) s H :=
  cosine_arc xMode xLength a a' da s H

theorem y_arc (a a' : ℝ → ℝ) (da : ∀ t, HasDerivAt a (a' t) t) (s H : ℝ) :
    Arc (uy a) (fun t => (uy (a'+a) t).val) s H :=
  cosine_arc yMode yLength a a' da s H

theorem x_force (a a' : ℝ → ℝ) (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a') :
    Continuous (fun t => hilbert5 (ux (a'+a) t)) :=
  cosine_cont xMode (ca'.add (continuous_iff_continuousAt.mpr fun t => (da t).continuousAt))

theorem y_force (a a' : ℝ → ℝ) (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a') :
    Continuous (fun t => hilbert5 (uy (a'+a) t)) :=
  cosine_cont yMode (ca'.add (continuous_iff_continuousAt.mpr fun t => (da t).continuousAt))

theorem same_action (a : ℝ → ℝ) (s t : ℝ) :
    (∫ x in s..t, wiener (ux a x).val ^ 2) = ∫ x in s..t, wiener (uy a x).val ^ 2 := by
  simp only [ux, uy, Wave.cosine_wiener, xNorm, yNorm]

theorem same_G (a : ℝ → ℝ) (t : ℝ) : observable (ux a t) = observable (uy a t) := by
  rw [ux, uy, Wave.cosine_unit_reading _ xLength xNorm, Wave.cosine_unit_reading _ yLength yNorm]

theorem parallel (a a' : ℝ → ℝ) (da : ∀ t, HasDerivAt a (a' t) t)
    (ε τ H : ℝ) (hc : Arc (carrier ε τ) (fun _ => 0) τ H) :
    Arc (fun t => addKick (uy a t) (carrier ε τ t)) (fun t => (uy (a'+a) t).val) τ H := by
  refine Disturbance.arc ⟨hc.regular, ?_⟩ (y_arc a a' da τ H)
  intro t ht k
  have cross : Mixed.cross (uy a t) (carrier ε τ t) = 0 := by
    rw [Mixed.cross, uy, carrier, kick, Wave.cosine_parallel (show yMode.k = hMode.k from rfl),
      Wave.cosine_parallel (show hMode.k = yMode.k from rfl), add_zero]
  rw [cross]
  exact hc.equation t ht k

end Nine
end
end APulso
