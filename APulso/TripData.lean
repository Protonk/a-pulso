import APulso.Wave

/-! Two mutually transporting planar waves of different lengths. -/

namespace APulso.Trip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
noncomputable section

def shear : Wave.Mode where
  k := (0,2,0)
  nz := by decide
  v := WithLp.toLp 2 ![(1 : ℂ), 0, 0]
  real := by ext i; fin_cases i <;> simp [conjVec]
  div := by simp [freq, PiLp.inner_apply, Fin.sum_univ_three]

def kick : Wave.Mode where
  k := (1,0,0)
  nz := by decide
  v := WithLp.toLp 2 ![(0 : ℂ), 1, 0]
  real := by ext i; fin_cases i <;> simp [conjVec]
  div := by simp [freq, PiLp.inner_apply, Fin.sum_univ_three]

theorem shear_length : length shear.k = 2 := by
  simp [shear, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem kick_length : length kick.k = 1 := by
  simp [kick, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem shear_norm : ‖shear.v‖ = 1 := by
  simp [shear, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem kick_norm : ‖kick.v‖ = 1 := by
  simp [kick, EuclideanSpace.norm_eq, Fin.sum_univ_three]

def initial (A ε : ℝ) : State :=
  addKick (Wave.cosine shear A) (Wave.cosine kick ε)

end
end APulso.Trip
