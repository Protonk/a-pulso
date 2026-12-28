import APulso.Incoming
import APulso.TripDerivative

/-! Differentiate the gain of a row and the effect of a pair on that
row along the same unforced motion. Both rates have the same linear
damping. In the erased input the increment is the retained part of
the actual velocity derivative. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set
open scoped InnerProductSpace
noncomputable section

def inputAt (u : State) (q : Lattice) := bilinear u.val u.val q

def inputRate (u : State) (q : Lattice) :=
  bilinear (vectorField 1 u.val) u.val q + bilinear u.val (vectorField 1 u.val) q

def removedInput (u : State) (k q : Lattice) :=
  inputAt u q - inputAt (omitRows (Rows.pair k) u) q

def removedRate (u : State) (k q : Lattice) :=
  let v := omitRows (Rows.pair k) u
  let d := Trip.retained (fun p => p ∉ (Rows.pair k).keys) (vectorField 1 u.val)
  inputRate u q - (bilinear d v.val q + bilinear v.val d q)

def gainDrive (u : State) (q : Lattice) :=
  ‖vectorField 1 u.val q‖ ^ 2 + (inner ℂ (u.val q) (inputRate u q)).re

def helpDrive (u : State) (k q : Lattice) :=
  (inner ℂ (inputAt u q) (removedInput u k q)).re +
    (inner ℂ (u.val q) (removedRate u k q)).re

variable {a : State} {k q : Lattice} {s T : ℝ}

theorem retained_all (f : Coeffs) : Trip.retained (fun _ => True) f = f := by
  funext p; simp [Trip.retained]

theorem retained_outside (S : Rows) (u : State) :
    Trip.retained (fun p => p ∉ S.keys) u.val = (omitRows S u).val := by
  funext p; simp [Trip.retained,omitRows_apply]

theorem input_deriv (live : s ∈ (flowPrefix a).attained) (q : Lattice) :
    HasDerivWithinAt (fun t => inputAt (PeriodicIVP.flow.value a t) q)
      (inputRate (PeriodicIVP.flow.value a s) q) (Ici s) s := by
  simpa only [retained_all,inputAt,inputRate] using Trip.retained_deriv_at (fun _ => True) a q live

theorem removed_deriv (live : s ∈ (flowPrefix a).attained) (k q : Lattice) :
    HasDerivWithinAt (fun t => removedInput (PeriodicIVP.flow.value a t) k q)
      (removedRate (PeriodicIVP.flow.value a s) k q) (Ici s) s := by
  have h := Trip.retained_deriv_at (fun p => p ∉ (Rows.pair k).keys) a q live
  simp only [retained_outside] at h
  exact (input_deriv live q).sub h

theorem effect_eq_removed (u : State) (off : q ∉ (Rows.pair k).keys) :
    effect u k u.val q = (inner ℂ (u.val q) (removedInput u k q)).re := by
  rw [effect_presence,outsideReceipt,if_neg off,neg_sub]
  simp only [rowWork,omitRows_apply,off,if_false,removedInput,inputAt,inner_sub_right,
    Complex.sub_re]

theorem work_deriv (live : s ∈ (flowPrefix a).attained) (q : Lattice) :
    let u := PeriodicIVP.flow.value a s
    HasDerivWithinAt (fun t => rowWork (PeriodicIVP.flow.value a t) q)
      (gainDrive u q + length q ^ 2 * gain u q) (Ici s) s := by
  let u := PeriodicIVP.flow.value a s
  have v := OpeningWeight.coefficient_right PeriodicIVP.flow a q live.1 live.2
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s (v.inner ℂ (input_deriv live q))
  apply h.congr_deriv
  rw [Complex.reCLM_apply,Complex.add_re,inputAt,← motionWork_inner,motionWork_gain,gainDrive]
  ring

theorem gain_deriv (live : s ∈ (flowPrefix a).attained) (q : Lattice) :
    let u := PeriodicIVP.flow.value a s
    HasDerivWithinAt (fun t => gain (PeriodicIVP.flow.value a t) q)
      (gainDrive u q - length q ^ 2 * gain u q) (Ici s) s := by
  have d := gain_rate a q live.1 live.2
  apply ((work_deriv live q).sub (d.const_mul (length q ^ 2))).congr_deriv
  ring

theorem help_deriv (live : s ∈ (flowPrefix a).attained) (off : q ∉ (Rows.pair k).keys) :
    let u := PeriodicIVP.flow.value a s
    HasDerivWithinAt (fun t => let v := PeriodicIVP.flow.value a t
                               effect v k v.val q)
      (helpDrive u k q - length q ^ 2 * effect u k u.val q) (Ici s) s := by
  simp only [effect_eq_removed _ off]
  have v := OpeningWeight.coefficient_right PeriodicIVP.flow a q live.1 live.2
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s (v.inner ℂ (removed_deriv live k q))
  apply h.congr_deriv
  have field (u : State) : vectorField 1 u.val q = inputAt u q - length q ^ 2 • u.val q := by
    simp [inputAt,vectorField,PeriodicStability.laplacian,sub_eq_add_neg,add_comm]
  rw [Complex.reCLM_apply,Complex.add_re,field,inner_sub_left,← Complex.coe_smul,
    inner_smul_left,Complex.conj_ofReal,Complex.sub_re,Complex.re_ofReal_mul,helpDrive]
  ring

end
end APulso.Brocot
