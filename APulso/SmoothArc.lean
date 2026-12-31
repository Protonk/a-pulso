import APulso.ArcMomentum
import APulso.JointSeries
import APulso.ForcedValue

/-! From an attained arc to the smooth periodic pair in §1.28.3.
The input is the prescribed projected force in the paper's coordinates.
No continuation or choice of laboratory acceleration is used. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.TorusSeries Set
open scoped ContDiff
noncomputable section

/-- The two fields are the actual Fourier sums. Time derivatives are
relative to the closed interval. The pressure gauge is its zero mode. -/
structure PeriodicPair (u : ℝ → State) (f : ℝ → Coeffs) (s H : ℝ) : Prop where
  velocity_smooth : ∀ j, ContDiffOn ℝ ∞
    (fun z : ℝ × Point => velocity (u z.1).val j z.2) (Icc s H ×ˢ univ)
  pressure_smooth : ContDiffOn ℝ ∞
    (fun z : ℝ × Point => series (TorusPressure.pressure (u z.1).val) z.2) (Icc s H ×ˢ univ)
  velocity_real : ∀ t ∈ Icc s H, ∀ j x, (velocity (u t).val j x).im = 0
  pressure_real : ∀ t ∈ Icc s H, ∀ x, (series (TorusPressure.pressure (u t).val) x).im = 0
  velocity_period : ∀ t ∈ Icc s H, ∀ j x i,
    velocity (u t).val j (line x i (2 * Real.pi)) = velocity (u t).val j x
  pressure_period : ∀ t ∈ Icc s H, ∀ x i, let p := TorusPressure.pressure (u t).val
    series p (line x i (2 * Real.pi)) = series p x
  gauge : ∀ t ∈ Icc s H, TorusPressure.pressure (u t).val 0 = 0
  divergence : ∀ t ∈ Icc s H, ∀ x, ∑ i, dx i (velocity (u t).val i) x = 0
  momentum : ∀ t ∈ Icc s H, ∀ j x, let a := (u t).val
    HasDerivWithinAt (fun r => velocity (u r).val j x)
      ((∑ i, dx i (dx i (velocity a j)) x) - (∑ i, velocity a i x * dx i (velocity a j) x) -
        dx j (series (TorusPressure.pressure a)) x + velocity (f t) j x) (Icc s H) t

variable {s H : ℝ} {u g : ℝ → State} {f : ℝ → Coeffs} {a : State}

/-- The spatial and time orders are required of the inputs alone. -/
theorem Arc.periodic_pair (arc : Arc u f s H) (st : s < H)
    (initial : ∀ n : ℕ, ∃ C : ℝ, ∀ k, length k ^ n * ‖(u s).val k‖ ≤ C)
    (force : ∀ n, Rows (Icc s H) n f) : PeriodicPair u f s H := by
  have h := arc.orders initial force
  exact {
    velocity_smooth := fun j => contDiffOn_infty.mpr fun n => ((h n).component j).joint st
    pressure_smooth := contDiffOn_infty.mpr fun n => ((h n).raw (h n)).pressure.joint st
    velocity_real := fun t _ => TorusCalculus.real_velocity _ (u t).property.1
    pressure_real := fun t _ => TorusPressure.pressure_real (u t).property.1 (u t).property.2
    velocity_period := fun _ _ _ => series_period _
    pressure_period := fun _ _ => series_period _
    gauge := fun _ _ => TorusPressure.mean_zero _
    divergence := fun t _ => TorusCalculus.divergence _ (u t).property.1 (u t).property.2
    momentum := fun _ ht => arc.momentum initial force ht }

/-- With these prescribed inputs the constant-one reading detects
attainment by an arc with the full periodic pair. Testing the future
after release is a separate question. -/
theorem attained_periodic_pair_iff (st : s < H)
    (initial : ∀ n : ℕ, ∃ C : ℝ, ∀ k, length k ^ n * ‖a.val k‖ ≤ C)
    (force : ∀ n, Rows (Icc s H) n (fun t => (g t).val)) :
    0 < forcedValue g s H (fun _ => 1) a ↔
      ∃ u : ℝ → State, u s = a ∧ Arc u (fun t => (g t).val) s H ∧
        PeriodicPair u (fun t => (g t).val) s H := by
  rw [forcedValue_pos_iff st.le]
  constructor
  · rintro ⟨u,rfl,arc⟩
    exact ⟨u,rfl,arc,arc.periodic_pair st initial force⟩
  · rintro ⟨u,h,arc,_⟩
    exact ⟨u,h,arc⟩

end
end APulso
