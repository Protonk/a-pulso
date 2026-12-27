import APulso.TripSupport

namespace APulso.Trip
open Toromi.SuccessorProcedure Toromi Toromi.Sobolev Toromi.PeriodicStability
noncomputable section

def E (u : Coeffs) (k : Lattice) : CVec := if k.2.1 % 4 = 0 then u k else 0
def O (u : Coeffs) (k : Lattice) : CVec := if k.2.1 % 4 = 2 then u k else 0


private theorem selected (v : State) (k : Lattice) (x y : Coeffs)
    (hx : ∀ p, x p = v.val p ∨ x p = 0) (hy : ∀ p, y p = v.val p ∨ y p = 0) :
    Summable (advectTerm x y k) := by
  have h := convolution_converges
    (lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2)
    (lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2) k
  apply Summable.of_norm_bounded h.norm
  intro p
  rcases hx p with hp | hp <;> rcases hy (k-p) with hq | hq <;>
    simp [advectTerm,hp,hq]

private theorem joined (v : State) (k : Lattice) (x y z : Coeffs)
    (hx : ∀ p, x p = v.val p ∨ x p = 0)
    (hy : ∀ p, y p = v.val p ∨ y p = 0)
    (hz : ∀ p, z p = v.val p ∨ z p = 0) :
    bilinear x y k + bilinear z (O v.val) k =
      projection k (∑' p, (advectTerm x y k p + advectTerm z (O v.val) k p)) := by
  have ho (p : Lattice) : O v.val p = v.val p ∨ O v.val p = 0 := by
    unfold O
    split <;> simp
  rw [(selected v k x y hx hy).tsum_add (selected v k z _ hz ho)]
  simp only [bilinear,projection,inner_add_right,add_div,add_smul]
  abel

theorem split (v : State) (hv : EvenY v.val) :
    E (bilinear v.val v.val) = bilinear (E v.val) (E v.val) + bilinear (O v.val) (O v.val) ∧
    O (bilinear v.val v.val) = bilinear (E v.val) (O v.val) + bilinear (O v.val) (E v.val) := by
  have e (p : Lattice) : E v.val p = v.val p ∨ E v.val p = 0 := by unfold E; split <;> simp
  have o (p : Lattice) : O v.val p = v.val p ∨ O v.val p = 0 := by unfold O; split <;> simp
  constructor
  · funext k
    rw [Pi.add_apply,joined v k _ _ _ e e o]
    unfold E
    split
    · unfold bilinear
      congr 1
      apply tsum_congr
      intro p
      have h : (k-p).2.1 = k.2.1-p.2.1 := rfl
      simp only [advectTerm,O]
      by_cases hp : p.2.1 % 2 = 0
      · split_ifs <;> first | omega | simp
      · split_ifs <;> simp [hv p hp]
    · rw [tsum_eq_sum (s := ∅) (fun p _ => by
        have h : (k-p).2.1 = k.2.1-p.2.1 := rfl
        simp only [advectTerm,O]
        split_ifs <;> first | omega | simp)]
      simp [projection]
  · funext k
    rw [Pi.add_apply,add_comm,joined v k _ _ _ o e e]
    unfold O
    split
    · unfold bilinear
      congr 1
      apply tsum_congr
      intro p
      have h : (k-p).2.1 = k.2.1-p.2.1 := rfl
      simp only [advectTerm,E]
      by_cases hp : p.2.1 % 2 = 0
      · split_ifs <;> first | omega | simp
      · split_ifs <;> simp [hv p hp]
    · rw [tsum_eq_sum (s := ∅) (fun p _ => by
        have h : (k-p).2.1 = k.2.1-p.2.1 := rfl
        simp only [advectTerm,E]
        split_ifs <;> first | omega | simp)]
      simp [projection]

private theorem initial_parts (A ε : ℝ) (k : Lattice) :
    E (initial A ε).val k = (Wave.cosine kick ε).val k ∧
    O (initial A ε).val k = (Wave.cosine shear A).val k := by
  change (if k.2.1 % 4 = 0 then Wave.rows shear ((A:ℂ)/2) k + Wave.rows kick ((ε:ℂ)/2) k
    else 0) = Wave.rows kick ((ε:ℂ)/2) k ∧
    (if k.2.1 % 4 = 2 then Wave.rows shear ((A:ℂ)/2) k + Wave.rows kick ((ε:ℂ)/2) k
    else 0) = Wave.rows shear ((A:ℂ)/2) k
  by_cases h : k.2.1 % 4 = 0
  · have hs : k ≠ shear.k ∧ k ≠ -shear.k := by
      constructor <;> intro heq <;> simp [shear, heq] at h
    rw [Wave.rows_off shear _ (by simpa using hs)]
    simp [h]
  have hk : k ≠ kick.k ∧ k ≠ -kick.k := by
    constructor <;> intro heq <;> simp [kick, heq] at h
  rw [Wave.rows_off kick _ (by simpa using hk)]
  by_cases g : k.2.1 % 4 = 2
  · simp [g]
  have hs : k ≠ shear.k ∧ k ≠ -shear.k := by
    constructor <;> intro heq <;> simp [shear, heq] at g
  rw [Wave.rows_off shear _ (by simpa using hs)]
  simp

theorem E_initial (A ε : ℝ) : E (initial A ε).val = (Wave.cosine kick ε).val :=
  funext fun k => (initial_parts A ε k).1

theorem O_initial (A ε : ℝ) : O (initial A ε).val = (Wave.cosine shear A).val :=
  funext fun k => (initial_parts A ε k).2

end
end APulso.Trip
