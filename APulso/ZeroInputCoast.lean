import APulso.ZeroInput

/-! Differentiate a Fourier coefficient along the unforced motion.
The cancellation and the isolation of two ordered inputs are needed
only at the date of observation. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime FourierProducts Set Filter
open scoped Topology
noncomputable section

variable {x : State} {a : ℝ} {k i j : Lattice}

/-- Differentiate the right derivative at any attained date, including launch. -/
theorem coefficient_second_right (live : a ∈ (flowPrefix x).attained) (k : Lattice) :
    let u := PeriodicIVP.flow.value x a
    HasDerivWithinAt (fun t =>
      derivWithin (fun s => (PeriodicIVP.flow.value x s).val k) (Ici t) t)
      (laplacian (vectorField 1 u.val) k + inputRate u k) (Ici a) a := by
  let v := PeriodicIVP.flow.value x
  have field : HasDerivWithinAt (fun t => vectorField 1 (v t).val k)
      (laplacian (vectorField 1 (v a).val) k + inputRate (v a) k) (Ici a) a := by
    have d := OpeningWeight.coefficient_right PeriodicIVP.flow x k live.1 live.2
    simp only [v, vectorField, one_smul, PeriodicStability.laplacian] at d ⊢
    exact (d.const_smul (-(length k)^2 : ℝ)).add (input_deriv live k)
  have room : ∀ᶠ t in 𝓝 a, before (PeriodicIVP.flow.limit x) t := by
    cases h : PeriodicIVP.flow.limit x with
    | none => simp [before]
    | some T => simpa [before] using (gt_mem_nhds (live.2 T h))
  apply field.congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin, room.filter_mono nhdsWithin_le_nhds] with t ht before_t
  exact (OpeningWeight.coefficient_right PeriodicIVP.flow x k
    (live.1.trans ht) before_t).derivWithin (uniqueDiffWithinAt_Ici t)

/-- Suppose all nonlinear outputs vanish and only two ordered terms
can contribute at k. Their unequal heat rates give a nonzero derivative
of the full nonlinear coefficient if one term is active. At an empty
output this is also the second right derivative of the velocity. -/
theorem two_inputs_deriv (live : a ∈ (flowPrefix x).attained)
    (zeroInput : ∀ p, inputAt (PeriodicIVP.flow.value x a) p = 0)
    (isolated : ∀ q, q ≠ i → q ≠ j → incoming (PeriodicIVP.flow.value x a) k q = 0)
    (active : incoming (PeriodicIVP.flow.value x a) k i ≠ 0)
    (rates : incomingDecay k i ≠ incomingDecay k j) :
    let u := PeriodicIVP.flow.value x a
    let b := (incomingDecay k j - incomingDecay k i) • incoming u k i
    b ≠ 0 ∧
    HasDerivWithinAt (fun t => inputAt (PeriodicIVP.flow.value x t) k) b (Ici a) a ∧
    (u.val k = 0 →
      HasDerivWithinAt (fun t => (PeriodicIVP.flow.value x t).val k) 0 (Ici a) a ∧
      HasDerivWithinAt (fun t =>
        derivWithin (fun s => (PeriodicIVP.flow.value x s).val k) (Ici t) t) b (Ici a) a) := by
  let u := PeriodicIVP.flow.value x a
  have rate := inputRate_two u zeroInput isolated
  refine ⟨smul_ne_zero (sub_ne_zero.mpr rates.symm) active,
    (input_deriv live k).congr_deriv rate, fun empty => ?_⟩
  have still : vectorField 1 u.val k = 0 := by
    change (1 : ℝ) • ((-(length k)^2 : ℝ) • u.val k) + inputAt u k = 0
    rw [empty, smul_zero, smul_zero, zeroInput k, add_zero]
  refine ⟨(OpeningWeight.coefficient_right PeriodicIVP.flow x k live.1 live.2).congr_deriv still,
    (coefficient_second_right live k).congr_deriv ?_⟩
  change laplacian (vectorField 1 u.val) k + inputRate u k = _
  rw [PeriodicStability.laplacian, still, smul_zero, zero_add, rate]

end
end APulso.Brocot
