import APulso.EmptyEdge
import APulso.ZeroInputCoast

/-! An empty coefficient at a directed edge. The support assumptions,
including the one surviving ordered product, concern a single state.
The classification that supplies these data in §4.3 is external. -/

namespace APulso.EmptyEdge
open APulso.Brocot APulso.FourierProducts
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set
noncomputable section

/-- At k = d p + q the difference of the two product rates is
(d − 1) times the squared edge length. The second right derivative
of the velocity is that multiple of the term transported by p. -/
theorem second_derivative {x : State} {a : ℝ} (live : a ∈ (flowPrefix x).attained)
    {p q k : Lattice} {d : ℕ} {ℓ : Lattice →+ ℝ}
    (hk : k = d • p + q) (hp : ℓ p = 1) (hq : ℓ q = 1) (hlen : length p = length q)
    (hd : 2 ≤ d) (hne : p ≠ q)
    (rows : ∀ j, (PeriodicIVP.flow.value x a).val j ≠ 0 → ℓ j ≤ (d : ℝ))
    (wind : ∀ r, factor (k-r) ((PeriodicIVP.flow.value x a).val r) ≠ 0 →
      ℓ r < 1 ∨ r = p ∨ r = q)
    (zeroInput : ∀ j, inputAt (PeriodicIVP.flow.value x a) j = 0)
    (active : incoming (PeriodicIVP.flow.value x a) k (k-p) ≠ 0) :
    let v := PeriodicIVP.flow.value x
    let b := (((d : ℝ)-1) * length (p-q)^2) • incoming (v a) k (k-p)
    (v a).val k = 0 ∧ b ≠ 0 ∧
    HasDerivWithinAt (fun t => inputAt (v t) k) b (Ici a) a ∧
    HasDerivWithinAt (fun t => (v t).val k) 0 (Ici a) a ∧
    HasDerivWithinAt (fun t => derivWithin (fun s => (v s).val k) (Ici t) t) b (Ici a) a := by
  obtain ⟨empty,isolated⟩ := support hk hp hq rows wind
  have rate := two_inputs_deriv live zeroInput isolated active (rate_lt hk hlen hd hne).ne
  dsimp only at rate
  rw [rate_gap hk hlen] at rate
  exact ⟨empty,rate.1,rate.2.1,rate.2.2 empty⟩

end
end APulso.EmptyEdge
