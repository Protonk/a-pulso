import APulso.ReleaseCost
import APulso.UniformTail

/-! At an attained horizon, going without the last piece of the force
gives a coast whose discount to that horizon tends to one. -/

namespace APulso.Release
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
variable {g u : ℝ → State} {s H : ℝ}

/-- Test just the intervening coast with the constant one. The zero on
failure is the convention of §1.2.5. -/
def reading (u : ℝ → State) (H s : ℝ) : ℝ :=
  coastValue (H-s) (fun _ => 1) (u s)

/-- D_s in §1.21. The coast discount between s and H tests the
constant one. The fresh G is observable (u s), with no horizon H. -/
abbrev discount (u : ℝ → State) (H s : ℝ) := reading u H s

/-- At a miss this bounds the release reading from above. -/
def threshold (g : ℝ → State) (H s : ℝ) : ℝ :=
  (exp 1 / 2 * impulse g s H) ^ 4

theorem threshold_nonneg (g : ℝ → State) (H s : ℝ) : 0 ≤ threshold g H s :=
  by unfold threshold; positivity

private theorem integral_vanish {a : ℝ → ℝ} (hH : 0 < H)
    (c : ContinuousOn a (Icc 0 H)) :
    Tendsto (fun s => ∫ x in s..H, a x) (𝓝[<] H) (𝓝 0) := by
  have cp := intervalIntegral.continuousOn_primitive_interval_left
    (a := 0) (b := H) (μ := volume) (f := a)
    (by rw [uIcc_of_le hH.le]; exact c.integrableOn_Icc)
  rw [uIcc_of_le hH.le] at cp
  have sub : 𝓝[<] H ≤ 𝓝[Icc 0 H] H :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT hH))
  have lim := (cp.continuousWithinAt (right_mem_Icc.mpr hH.le)).tendsto.mono_left sub
  simpa using lim

theorem impulse_zero (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (hH : 0 < H) : Tendsto (fun s => impulse g s H) (𝓝[<] H) (𝓝 0) :=
  integral_vanish hH (mass_cont cg)

theorem threshold_zero (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (hH : 0 < H) : Tendsto (threshold g H) (𝓝[<] H) (𝓝 0) := by
  unfold threshold
  simpa using ((impulse_zero cg hH).const_mul (exp 1 / 2)).pow 4

theorem reached (hu : Arc u (fun x => (g x).val) 0 H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (hH : 0 < H) : Tendsto (reading u H) (𝓝[<] H) (𝓝 1) := by
  have mass := (path_masses hu.regular (fun t _ => (u t).property.1.1)
    (fun _ _ _ => rfl)).2.1
  have low : Tendsto (fun s => arcWeight u s H - 3 * impulse g s H) (𝓝[<] H) (𝓝 1) := by
    simpa [arcWeight,impulse] using
      (integral_vanish hH (mass.pow 2)).neg.rexp.sub
        ((integral_vanish hH (mass_cont cg)).const_mul 3)
  refine low.squeeze' tendsto_const_nhds ?_
    (Eventually.of_forall fun s => (stable_one.coast_range (H-s) (u s)).2)
  filter_upwards [Icc_mem_nhdsLT hH] with s hs
  have estimate := (hu.restrict hs.1 le_rfl).shift.coast_cost
    (g := fun x => g (s+x)) (shift_cont cg hs) (sub_nonneg.mpr hs.2) stable_one
  rw [mul_one,Arc.shift_weight,add_zero] at estimate
  have e := (abs_le.mp estimate).2
  change arcWeight u s H - reading u H s ≤ 3 * impulse (fun x => g (s+x)) 0 (H-s) at e
  rw [shift_impulse] at e
  exact sub_le_comm.mp e

end
end APulso.Release
