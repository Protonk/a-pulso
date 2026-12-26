import APulso.ThreadProfile
import APulso.RowSystem

namespace APulso.Thread
open Toromi Toromi.SuccessorProcedure Nine Real DrivenRows
noncomputable section

def u (x : ℝ) := 1 - 989/1000*x + 3951/1000*x^2 - 1005/1000*x^3 + 752/100*x^4

def v (x : ℝ) := 4/1000 + 2441/1000*x + 354/1000*x^2 + 2185/1000*x^3 + 5835/1000*x^4

def weight (m : ℤ) : ℝ := if m%2 = 0 then 4/1000 else 1

def departure (z : ℤ → ℝ → ℂ) (a : ℝ → ℝ) (m : ℤ) (t : ℝ) : ℂ :=
  (4*exp (t-1/2)) • z m t - response 1 (1/2) t a • direction m

end
end APulso.Thread
