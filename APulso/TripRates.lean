import APulso.TripTransfer

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.Sobolev
open Toromi.PeriodicStability Toromi.SuccessorProcedure Set
noncomputable section

/-- The two tracked row amplitudes have the rates given by the exact
transfer identities along every attained part of the coast. -/
theorem rates (A ε : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (live : before (PeriodicIVP.flow.limit (initial A ε)) t) :
    let u := fun s => (PeriodicIVP.flow.value (initial A ε) s).val
    let H := A * Real.exp (-4*t)
    let w := stateDifference (PeriodicIVP.flow.value (initial A ε) t) (Wave.cosine shear H)
    HasDerivWithinAt (fun s => a (u s))
      (-a (u t) + H/5 * b (u t) + a (bilinear w.val w.val)) (Ici t) t ∧
    HasDerivWithinAt (fun s => b (u s))
      (-5 * b (u t) + H/2 * (3*a (u t)-c (u t)) + b (bilinear w.val w.val)) (Ici t) t := by
  intro u H w
  have coeff (k : Lattice) :
      HasDerivWithinAt (fun s => u s k) (vectorField 1 (u t) k) (Ici t) t :=
    OpeningWeight.coefficient_right PeriodicIVP.flow (initial A ε) k ht live
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 1
  constructor
  · have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (proj.hasFDerivAt.comp_hasDerivWithinAt t (coeff kick.k))
    apply (h.const_mul 2).congr_deriv
    exact a_transfer _ H
  · have im (k : Lattice) := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (proj.hasFDerivAt.comp_hasDerivWithinAt t (coeff k))
    apply ((im (1,2,0)).add (im (1,-2,0)) |>.const_mul 5).congr_deriv
    exact b_transfer _ H

theorem read_cont (v : State) {t : ℝ} (ht : 0 ≤ t)
    (live : before (PeriodicIVP.flow.limit v) t) :
    ContinuousOn (fun r => a (PeriodicIVP.flow.value v r).val) (Icc 0 t) ∧
    ContinuousOn (fun r => b (PeriodicIVP.flow.value v r).val) (Icc 0 t) := by
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 1
  have row (k : Lattice) := proj.continuous.comp_continuousOn
    (coefficient_path (PeriodicIVP.flow.value v) (PeriodicIVP.flow.continuous3 v t ht live) k)
  have im (k : Lattice) := Complex.imCLM.continuous.comp_continuousOn (row k)
  exact ⟨(Complex.reCLM.continuous.comp_continuousOn (row kick.k)).const_mul 2,
    ((im (1,2,0)).add (im (1,-2,0))).const_mul 5⟩

end
end APulso.Trip
