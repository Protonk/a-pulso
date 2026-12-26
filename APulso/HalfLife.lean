import APulso.Heat
import APulso.Modes
import APulso.Insertion

/-! A common clock for all horizontal shears on one frequency shell.
Only their Wiener masses enter the action. -/

namespace APulso.Modes
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Real Filter
open scoped Topology
noncomputable section
variable {N : ℕ}

def still : State := Certificate.shearState 0

theorem still_val : still.val = 0 := zero_smul ℝ _

theorem single_still (p : Direction N) : single p 0 = still :=
  Subtype.ext ((single_zero p).trans still_val.symm)

theorem add_still (u : State) : addKick still u = u := by
  apply Subtype.ext
  change still.val + u.val = u.val
  rw [still_val, zero_add]

theorem still_G : observable still = 1 := observable_at_zero _ still_val

def halfLife (N : ℕ) : ℝ := log 2 / (N:ℝ)^2

theorem halfLife_nonneg (N : ℕ) : 0 ≤ halfLife N :=
  div_nonneg (log_nonneg (by norm_num)) (sq_nonneg _)

theorem halfLife_decay (hn : 0 < N) : HeatRay.decay N (halfLife N) = 1/2 := by
  have h : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [HeatRay.decay, halfLife, show -(N:ℝ)^2 * (log 2 / (N:ℝ)^2) = -log 2 by field_simp,
    exp_neg, exp_log (by norm_num), one_div]

theorem single_ray (p : Direction N) (x : ℝ) :
    HeatRay N (single p x) (fun c => single p (c*x)) |x| :=
  ⟨p.pos, single_scaled p x, fun _ => single_eigen _ _, single_mass p x⟩

theorem single_G (p : Direction N) (x : ℝ) :
    observable (single p x) = exp (-(x^2)/2) := by
  simpa only [sq_abs] using (single_ray p x).reading

theorem single_half (p : Direction N) (x : ℝ) :
    halfLife N ∈ (flowPrefix (single p x)).attained ∧
    PeriodicIVP.flow.value (single p x) (halfLife N) = single p (x/2) ∧
    flowAction (single p x) (halfLife N) = 3*x^2/8 := by
  have h := (single_ray p x).coast (halfLife_nonneg N)
  rw [halfLife_decay p.pos, sq_abs, show (1:ℝ)/2*x = x/2 by ring] at h
  exact ⟨h.1,h.2.1,h.2.2.trans (by ring)⟩

/-- Amplitudes can be tracked separately even when the directions
coincide. Their masses must be measured *after* combining equal rows. -/
theorem pair_half (p q : Direction N) (x y B : ℝ)
    (mass : wiener (pair p q x y).val = N * B) :
    halfLife N ∈ (flowPrefix (pair p q x y)).attained ∧
    PeriodicIVP.flow.value (pair p q x y) (halfLife N) = pair p q (x/2) (y/2) ∧
    flowAction (pair p q x y) (halfLife N) = 3*B^2/8 := by
  have ray : HeatRay N (pair p q x y) (fun c => pair p q (c*x) (c*y)) B :=
    ⟨p.pos, pair_scaled p q x y, fun _ => pair_eigen _ _ _ _, mass⟩
  have h := ray.coast (halfLife_nonneg N)
  rw [halfLife_decay p.pos, show (1:ℝ)/2*x = x/2 by ring,
    show (1:ℝ)/2*y = y/2 by ring] at h
  exact ⟨h.1,h.2.1,h.2.2.trans (by ring)⟩

end
end APulso.Modes
