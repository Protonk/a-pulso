import APulso.TripDerivative

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set
noncomputable section

variable (u : State) (k : Lattice) (s : Finset Lattice)

/-- Index both sums by the input still at its launch value. -/
def acceleration : CVec :=
  laplacian (vectorField 1 u.val) k +
    (projection k (∑ p ∈ s, advectTerm (vectorField 1 u.val) u.val k (k-p)) +
     projection k (∑ p ∈ s, advectTerm u.val (vectorField 1 u.val) k p))

theorem coordinate_right (j : Fin 3) {t : ℝ} (ht : 0 ≤ t)
    (live : before (PeriodicIVP.flow.limit u) t) :
    HasDerivWithinAt (fun x => (PeriodicIVP.flow.value u x).val k j)
      (vectorField 1 (PeriodicIVP.flow.value u t).val k j) (Ici t) t :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j).hasFDerivAt.comp_hasDerivWithinAt t
    (OpeningWeight.coefficient_right PeriodicIVP.flow u k ht live)

theorem acceleration_right (off : ∀ p ∉ s, u.val p = 0) (j : Fin 3) :
    HasDerivWithinAt (fun t => vectorField 1 (PeriodicIVP.flow.value u t).val k j)
      (acceleration u k s j) (Ici 0) 0 := by
  have d := field_deriv u k
  unfold bilinear at d
  rw [← (Equiv.subLeft k).tsum_eq (fun p => advectTerm (vectorField 1 u.val) u.val k p),
    tsum_eq_sum (s := s) (fun p hp => by simp [Equiv.subLeft_apply,advectTerm,off p hp]),
    tsum_eq_sum (s := s) (fun p hp => by simp [advectTerm,off p hp])] at d
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j).hasFDerivAt.comp_hasDerivWithinAt 0 d

end
end APulso.Trip
