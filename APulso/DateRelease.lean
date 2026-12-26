import APulso.DateJet
import APulso.DateResponse
import APulso.ReleaseBox

/-! Apply the rescaled inverse to genuine coasts. The small common
normalization a ensures every basis experiment exists. Multiplication
by a puts the answer back in the physical release coordinates. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl
open Filter Real Matrix Coalescing
open scoped Topology
noncomputable section

variable {n : ℕ} (r a : ℝ) (s : Fin (n+1) → ℝ) (T h : ℝ)

/-- Map targets to the initial coefficients for readings h^n y. -/
def design : Matrix (Fin (n+2)) (Fin (n+1)) ℝ :=
  a • response (fun i => sineMode.amplitude (input r a i))
    (fun i => sineMode.center (input r a i)) s T h

def designLimit : Matrix (Fin (n+2)) (Fin (n+1)) ℝ :=
  a • limiting (fun i => sineMode.amplitude (input r a i))
    (fun i => sineMode.center (input r a i)) s T

variable {B r a T : ℝ} {s : Fin (n+1) → ℝ}

/-- After rescaling by h^n the inverse has a nonzero finite limit. -/
theorem design_limit (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < 1)
    (ha : a ≠ 0) (live : ∀ i : Fin (n+2), 0 < observable (input r a i))
    (ht : 0 < T) (hs : Function.Injective s) :
    Tendsto (design r a s T) (𝓝[>] 0) (𝓝 (designLimit r a s T)) ∧
      designLimit r a s T ≠ 0 := by
  have det := jet_det hr small cheap ha live ht
  constructor
  · exact (response_limit hs (fun i => input_smooth hr (live i)) ht det).const_smul a
  exact smul_ne_zero ha (limiting_ne hs det)

/-- The single nonzero direction of the limiting inverse is the one
that changes the last Taylor coefficient of the reading. -/
theorem design_coordinates (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < 1)
    (ha : a ≠ 0) (live : ∀ i : Fin (n+2), 0 < observable (input r a i))
    (ht : 0 < T) (s y : Fin (n+1) → ℝ) :
    Coalescing.jet (m := n+1) (fun i => sineMode.amplitude (input r a i))
      (fun i => sineMode.center (input r a i)) T *ᵥ (designLimit r a s T *ᵥ y) =
        a • Pi.single (Fin.last (n+1)) (weights s y (Fin.last n)) := by
  rw [designLimit,smul_mulVec,mulVec_smul,
    limiting_coordinates _ (jet_det hr small cheap ha live ht)]

/-- For small positive spacings, to realize a target it is necessary
and sufficient to choose the indicated vector of coefficients and
satisfy both strict budget tests. -/
theorem design_iff (B : ℝ) (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < 1)
    (ha : a ≠ 0) (live : ∀ i : Fin (n+2), 0 < observable (input r a i))
    (ht : 0 < T) (hs : Function.Injective s) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (b : Fin (n+2) → ℝ) (c : ℝ) (y : Fin (n+1) → ℝ),
      FixedRecord B (h^n * c) (dates s T h) y (release r b) ↔
      3 * minusOne (release r b).val < B ∧ exp (-B) < observable (release r b) ∧
        b = c • (design r a s T h *ᵥ y) := by
  have det := jet_det hr small cheap ha live ht
  have solve := response_iff hs (fun i => input_smooth hr (live i)) ht det
  filter_upwards [solve,Coalescing.positive s ht] with h mem pos b c y
  let x := a⁻¹ • b
  have eq : release r b = (wind r).pair (Band.combine (row_band a) x) := by
    simpa only [smul_inv_smul₀ ha] using! release_smul r a (a⁻¹ • b)
  rw [eq]
  have sol := mem x (c • y)
  simp only [Pi.smul_apply,smul_eq_mul,← mul_assoc,mulVec_smul] at sol
  have rep : b = a • x := (smul_inv_smul₀ ha b).symm
  rw [design,smul_mulVec,smul_comm c a,rep,(smul_right_injective (Fin (n+2) → ℝ) ha).eq_iff,sol]
  constructor
  · intro w
    have full := (exp_pos _).trans w.floor
    refine ⟨w.price,w.floor,?_,fun i => ?_⟩
    · have kill := w.zero
      rwa [Band.amplitude_combine _ _ _ live full] at kill
    have hit := w.values i
    rwa [Band.center_combine _ _ _ live full (pos i).le] at hit
  rintro ⟨price,floor,kill,hit⟩
  have full := (exp_pos _).trans floor
  refine ⟨price,floor,start _ _,?_,fun i => ?_⟩
  · rw [Band.amplitude_combine _ _ _ live full]
    exact kill
  rw [Band.center_combine _ _ _ live full (pos i).le]
  exact hit i

end
end APulso.Slice.Late
