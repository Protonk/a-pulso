import APulso.Wave

/-! Two vertical waves and one horizontal shear at unit frequency. -/

namespace APulso.Nine
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
noncomputable section

def xMode : Wave.Mode where
  k := (1,0,0)
  nz := by decide
  v := WithLp.toLp 2 ![(0 : ℂ), 0, 1]
  real := by ext i; fin_cases i <;> simp [conjVec]
  div := by simp [freq, PiLp.inner_apply, Fin.sum_univ_three]

theorem xLength : length xMode.k = 1 := by
  simp [xMode, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem xNorm : ‖xMode.v‖ = 1 := by
  simp [xMode, EuclideanSpace.norm_eq, Fin.sum_univ_three]

def yMode : Wave.Mode where
  k := (0,1,0)
  nz := by decide
  v := WithLp.toLp 2 ![(0 : ℂ), 0, 1]
  real := by ext i; fin_cases i <;> simp [conjVec]
  div := by simp [freq, PiLp.inner_apply, Fin.sum_univ_three]

theorem yLength : length yMode.k = 1 := by
  simp [yMode, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem yNorm : ‖yMode.v‖ = 1 := by
  simp [yMode, EuclideanSpace.norm_eq, Fin.sum_univ_three]

def hMode : Wave.Mode where
  k := (0,1,0)
  nz := by decide
  v := WithLp.toLp 2 ![(1 : ℂ), 0, 0]
  real := by ext i; fin_cases i <;> simp [conjVec]
  div := by simp [freq, PiLp.inner_apply, Fin.sum_univ_three]

theorem hLength : length hMode.k = 1 := by
  simp [hMode, length, vector, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem hNorm : ‖hMode.v‖ = 1 := by
  simp [hMode, EuclideanSpace.norm_eq, Fin.sum_univ_three]

def ux (a : ℝ → ℝ) (t : ℝ) := Wave.cosine xMode (a t)
def uy (a : ℝ → ℝ) (t : ℝ) := Wave.cosine yMode (a t)
def kick (b : ℝ) := Wave.cosine hMode b
def speed (ε s t : ℝ) := ε * Real.exp (-(t-s))
def carrier (ε s t : ℝ) := kick (speed ε s t)

end
end APulso.Nine
