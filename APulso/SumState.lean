import APulso.HalfLife
import APulso.VerticalAlgebra
import APulso.Negative

/-! Finite superpositions of admissible velocities. -/

namespace APulso.Slice
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability
noncomputable section

variable {ι : Type*}

/-- Sum the coefficients first. In particular, signs are retained
when several summands use the same frequency. -/
def sumState (f : ι → State) (s : Finset ι) : State := by
  refine ⟨∑ i ∈ s, (f i).val,?_⟩
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Modes.still_val] using Modes.still.property
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (addKick (f i) ⟨_,ih⟩).property

theorem sumState_val (f : ι → State) (s : Finset ι) :
    (sumState f s).val = ∑ i ∈ s, (f i).val := rfl

theorem sumState_size (f : ι → State) (s : Finset ι) :
    minusOne (sumState f s).val ≤ ∑ i ∈ s, minusOne (f i).val := by
  apply NegativeBound.total
  rw [sumState_val]
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro S
    simp [negativeRow]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (NegativeBound.state _).add ih

theorem sumState_vertical (f : ι → State) (s : Finset ι) (v : ∀ i, Vertical (f i).val) :
    Vertical (sumState f s).val := by
  rw [sumState_val]
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Vertical.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (v i).add ih

theorem sumState_apply (f : ι → State) (s : Finset ι) (k : Lattice) (r : Fin 3) :
    (sumState f s).val k r = ∑ i ∈ s, (f i).val k r := by
  rw [sumState_val, Finset.sum_apply]
  exact map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) r) (fun i => (f i).val k) s

end
end APulso.Slice
