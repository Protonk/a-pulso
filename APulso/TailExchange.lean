import APulso.BrocotRate

/-! Positive production forces opposite signs of work at ordered
frequencies. This does not identify a particular interaction. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.PeriodicL2
open Toromi.SuccessorProcedure
open scoped InnerProductSpace
noncomputable section

def rowWork (u : State) (k : Lattice) : ℝ :=
  (inner ℂ (u.val k) (bilinear u.val u.val k)).re

theorem rowWork_sum_zero (u : State) : Summable (rowWork u) ∧ ∑' k, rowWork u k = 0 := by
  let B := pack 3 (bilinear u.val u.val) (bilinear_regular u.property.1.1 u.property.1.1
    (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)
    (lower_order u.property.1.1 (by decide : 4 ≤ 5) u.property.2))
  have adv := self_advection (E := hilbert3 u) (B := B) u.property.1 u.property.2
    (fun _ => rfl) (fun _ => rfl)
  have inn : Summable (fun k => inner ℂ (unweight (hilbert3 u) k) (unweight B k)) :=
    lp.summable_inner _ _
  have point (k : Lattice) : rowWork u k =
      (inner ℂ (unweight (hilbert3 u) k) (unweight B k)).re := by
    by_cases hk : k = 0
    · subst k
      have e0 := PeriodicL2.unweight_modes (E := hilbert3 u) u.property.1.1
        (fun _ => rfl) (0 : Lattice)
      rw [rowWork, e0, u.property.1.1]
      simp
    · rw [rowWork,
        PeriodicL2.unweight_nonzero hk (E := hilbert3 u) (a := u.val) (by rfl),
        PeriodicL2.unweight_nonzero hk (E := B) (a := bilinear u.val u.val) (by rfl)]
  have rs : Summable (rowWork u) := by
    have := Complex.reCLM.summable inn
    exact this.congr fun k => (point k).symm
  refine ⟨rs, ?_⟩
  calc
    ∑' k, rowWork u k = ∑' k, (inner ℂ (unweight (hilbert3 u) k) (unweight B k)).re :=
      tsum_congr point
    _ = (inner ℂ (unweight (hilbert3 u)) (unweight B)).re := (Complex.re_tsum inn).symm
    _ = 0 := adv

private theorem signed_exchange {ι : Type*} (w T : ι → ℝ)
    (ht : Summable T) (hwt : Summable (fun i => w i * T i))
    (w0 : ∀ i, 0 ≤ w i) (sumT : ∑' i, T i = 0)
    (sumWT : 0 < ∑' i, w i * T i) :
    ∃ k l, T k < 0 ∧ 0 < T l ∧ w k < w l := by
  classical
  have pos : ∃ l, 0 < T l := by
    by_contra no
    have nonpos : ∀ i, w i * T i ≤ 0 := fun i =>
      mul_nonpos_of_nonneg_of_nonpos (w0 i) (le_of_not_gt (fun h => no ⟨i,h⟩))
    exact (not_le_of_gt sumWT) (tsum_nonpos nonpos)
  have neg : ∃ k, T k < 0 := by
    obtain ⟨l,hl⟩ := pos
    by_contra no
    have nonneg : ∀ i, 0 ≤ T i := fun i => le_of_not_gt (fun h => no ⟨i,h⟩)
    have p := ht.tsum_pos nonneg l hl
    rw [sumT] at p
    exact (lt_irrefl 0 p)
  by_contra no
  let S : Set ℝ := Set.range (fun k : {i // T i < 0} => w k.1)
  have Sne : S.Nonempty := by
    obtain ⟨k,hk⟩ := neg
    exact ⟨w k,⟨⟨k,hk⟩,rfl⟩⟩
  have Sbound : BddBelow S := ⟨0, by rintro x ⟨k,rfl⟩; exact w0 k.1⟩
  let c := sInf S
  have c_le (k : ι) (hk : T k < 0) : c ≤ w k := csInf_le Sbound ⟨⟨k,hk⟩,rfl⟩
  have le_c (l : ι) (hl : 0 < T l) : w l ≤ c := by
    apply le_csInf Sne
    rintro x ⟨k,rfl⟩
    by_contra h
    have : w k.1 < w l := lt_of_not_ge h
    exact no ⟨k.1,l,k.2,hl,this⟩
  have terms : ∀ i, w i * T i - c * T i ≤ 0 := by
    intro i
    by_cases hp : 0 < T i
    · have := le_c i hp
      nlinarith
    · by_cases hn : T i < 0
      · have := c_le i hn
        nlinarith
      · have : T i = 0 := by linarith
        simp [this]
  have total := tsum_nonpos (L := SummationFilter.unconditional ι) terms
  rw [hwt.tsum_sub (ht.mul_left c), tsum_mul_left, sumT, mul_zero, sub_zero] at total
  exact (not_le_of_gt sumWT) total

theorem exchange (u : State) (positive : 0 < transfer (fun k => length k ^ 2) u) :
    ∃ k l, length k < length l ∧ rowWork u k < 0 ∧ 0 < rowWork u l := by
  have zero := rowWork_sum_zero u
  have weights (k : Lattice) : 0 ≤ length k ^ 2 := sq_nonneg _
  obtain ⟨k,l,hk,hl,hkl⟩ := signed_exchange (fun k : Lattice => length k ^ 2)
    (rowWork u) zero.1 (transfer_summable (fun k => ⟨weights k, le_rfl⟩) u)
    weights zero.2 (by simpa only [transfer,rowWork] using positive)
  refine ⟨k,l,?_,hk,hl⟩
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hkl

end
end APulso.Brocot
