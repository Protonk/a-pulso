import Toromi.GlobalControlContinuity
import Toromi.TorusSeries

namespace APulso
open Toromi Toromi.GlobalControl Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.TorusSeries

/-- The coefficient sum bounds the speed at every point, with all three
components evaluated at the same position. -/
theorem velocity_le_wiener (u : State) (x : Point) :
    ‖WithLp.toLp 2 (fun j => velocity u.val j x)‖ ≤ wiener u.val := by
  let term := fun k => character k x • u.val k
  have norms : (fun k => ‖term k‖) = (fun k => ‖u.val k‖) := by
    funext k
    simp only [term, norm_smul, unit, one_mul]
  have sm : Summable (fun k => ‖term k‖) := by
    rw [norms]
    exact (summable_masses u.property.1.1
      (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)).2.1
  have sum : WithLp.toLp 2 (fun j => velocity u.val j x) = ∑' k, term k := by
    ext j
    exact ((EuclideanSpace.proj (𝕜 := ℂ) j).map_tsum sm.of_norm).symm
  rw [sum]
  exact (norm_tsum_le_tsum_norm sm).trans_eq (congrArg tsum norms)

end APulso
