import APulso.TripData
import APulso.Disturbance
import APulso.SlowMode

/-! The original wave and the two pairs of neighbours that can feed it
in two interactions with the shear. Both signs of the transverse index
enter, with no assumed relation between them. -/

namespace APulso.Trip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
noncomputable section

def a (u : Coeffs) : ℝ := 2 * (u kick.k 1).re

def b (u : Coeffs) : ℝ :=
  5 * ((u (1,2,0) 1).im + (u (1,-2,0) 1).im)

def c (u : Coeffs) : ℝ :=
  13 * ((u (1,4,0) 1).re + (u (1,-4,0) 1).re)

end
end APulso.Trip
