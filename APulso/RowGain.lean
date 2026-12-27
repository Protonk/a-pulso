import APulso.TailExchange
import APulso.BrocotRise

/-! The actual rate on one row includes the viscous term. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set
noncomputable section

def gain (u : State) (k : Lattice) := rowWork u k - length k ^ 2 * ‖u.val k‖ ^ 2

theorem gain_sum (u : State) :
    HasSum (fun k => length k ^ 2 * gain u k) (production u - loss u) := by
  have hw : ∀ k : Lattice, 0 ≤ length k ^ 2 ∧ length k ^ 2 ≤ length k ^ 2 :=
    fun _ => ⟨sq_nonneg _,le_rfl⟩
  refine (((transfer_summable hw u).hasSum).sub ((dissipation_summable hw u).hasSum)).congr_fun ?_
  intro k
  simp only [gain,rowWork,mul_sub,mul_assoc]

theorem gain_rate (a : State) (k : Lattice) {t : ℝ}
    (ht : 0 ≤ t) (live : before (PeriodicIVP.flow.limit a) t) :
    HasDerivWithinAt (fun s => ‖(PeriodicIVP.flow.value a s).val k‖ ^ 2)
      (2 * gain (PeriodicIVP.flow.value a t) k) (Ici t) t := by
  by_cases hk : k = 0
  · subst k
    have z (s : ℝ) := (PeriodicIVP.flow.value a s).property.1.1
    simp only [gain,rowWork,z,inner_zero_left,Complex.zero_re,norm_zero]
    simpa using hasDerivWithinAt_const t (Ici t) (0:ℝ)
  let w : Lattice → ℝ := fun j => if j = k then 1 else 0
  have hw : ∀ j, 0 ≤ w j ∧ w j ≤ length j ^ 2 := by
    intro j
    unfold w
    split
    · subst j
      exact ⟨zero_le_one, one_le_pow₀ (frequency_gap hk)⟩
    · exact ⟨le_rfl,sq_nonneg _⟩
  have h := meter_rate hw a ht live
  simpa [meter, transfer, dissipation, w, ite_mul, gain, rowWork] using h

end
end APulso.Brocot
