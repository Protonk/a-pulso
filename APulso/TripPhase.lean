import APulso.TripData
import APulso.FourierFlip

namespace APulso.Trip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.FourierFlip
noncomputable section

private theorem data_fixed (A ε : ℝ) : Fixed 2 1 (initial A ε) := by
  intro k
  by_cases h : k = shear.k ∨ k = -shear.k ∨ k = kick.k ∨ k = -kick.k
  · rcases h with rfl|rfl|rfl|rfl <;> ext i <;> fin_cases i <;>
      norm_num [phase,initial,addKick,Wave.cosine,Wave.harmonic,Wave.rows,
        shear,kick,conjVec,Complex.I_sq,zpow_neg,Matrix.cons_val_two]
  simp only [not_or] at h
  have off : (initial A ε).val k = 0 := by
    change Wave.rows shear _ k + Wave.rows kick _ k = 0
    rw [Wave.rows_off _ _ (by simp [h]),Wave.rows_off _ _ (by simp [h]),zero_add]
  ext i
  simp [off,conjVec]

theorem kick_real (A ε : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (live : before (PeriodicIVP.flow.limit (initial A ε)) t) :
    ((PeriodicIVP.flow.value (initial A ε) t).val kick.k 1).im = 0 := by
  have e := FourierFlip.coast 2 1 (data_fixed A ε) ht live kick.k
  rw [show phase 2 1 kick.k = -1 by norm_num [phase,kick,Complex.I_sq],
    neg_neg,one_smul] at e
  have r := congrArg (fun v : CVec => (v 1).im) e
  simp [conjVec] at r
  linarith

end
end APulso.Trip
