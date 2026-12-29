import APulso.Diameters

/-! An output exceeding the contribution of any L whole rates requires
more than L rates pointing positively along that very output. -/

namespace APulso.Diameters
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Brocot FourierProducts Finset
open scoped InnerProductSpace
noncomputable section

/-- The finite groups over all rates recover the full nonlinear coefficient. -/
theorem grouped_sum (u : State) (k : Lattice) :
    HasSum (grouped u k) (bilinear u.val u.val k) := by
  have h := (incoming_sum u k).tsum_fiberwise (incomingDecay k)
  convert h using 1 <;> try rfl
  funext ρ
  have set : (incomingDecay k ⁻¹' ({ρ} : Set ℝ)) = ↑(ends k ρ) := by
    ext q
    simp [mem_ends]
  rw [set]
  exact (Finset.tsum_subtype (ends k ρ) (incoming u k)).symm

variable {u : State} {k : Lattice} {m : ℝ}

/-- Loss of the projection on the true output direction under any
deletion of whole rate classes. No alignment of the classes is assumed. -/
theorem retained {B : CVec} (S : Finset ℝ) (cap : ∀ ρ, ‖grouped u k ρ‖ ≤ m) :
    ‖B‖ * (‖B‖ - S.card * m) ≤
      (inner ℂ B (B - ∑ ρ ∈ S, grouped u k ρ)).re := by
  have le : ‖∑ ρ ∈ S, grouped u k ρ‖ ≤ S.card * m :=
    (norm_sum_le ..).trans ((sum_le_sum fun ρ _ => cap ρ).trans_eq (by simp))
  have c := (Complex.re_le_norm (inner ℂ B (∑ ρ ∈ S, grouped u k ρ))).trans
    ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left le (norm_nonneg B)))
  have self : (inner ℂ B B).re = ‖B‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) B
  rw [inner_sub_right, Complex.sub_re, self]
  linarith only [c]

/-- Positive contributions must remain after any L rates, even if
the menu has been chosen with complete knowledge of the state. -/
theorem more {L : ℕ} (cap : ∀ ρ, ‖grouped u k ρ‖ ≤ m)
    (big : L * m < ‖bilinear u.val u.val k‖) (S : Finset ℝ) (few : S.card ≤ L) :
    ∃ ρ ∉ S, 0 < (inner ℂ (bilinear u.val u.val k) (grouped u k ρ)).re := by
  let B := bilinear u.val u.val k
  let P : CVec →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ B).restrictScalars ℝ)
  let w ρ := P (grouped u k ρ)
  have m0 := (norm_nonneg _).trans (cap 0)
  have b0 : 0 < ‖B‖ := lt_of_le_of_lt (by positivity) big
  have nz : 0 < ‖B‖ - S.card * m := sub_pos.mpr <|
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast few) m0) big
  have hit := (mul_pos b0 nz).trans_le (retained S cap)
  change 0 < P (B - ∑ ρ ∈ S, grouped u k ρ) at hit
  rw [map_sub, map_sum, sub_pos] at hit
  have sm : HasSum w (P B) := P.hasSum (grouped_sum u k)
  have mask : HasSum (fun ρ => if ρ ∈ S then w ρ else 0) (∑ ρ ∈ S, w ρ) := by
    simpa only [sum_ite_eq] using hasSum_sum (s := S) (fun ρ _ => hasSum_ite_eq ρ (w ρ))
  by_contra! no
  exact hit.not_ge (hasSum_le (by intro ρ; split; exact le_rfl; exact no ρ ‹_›) sm mask)

theorem many (L : ℕ) (cap : ∀ ρ, ‖grouped u k ρ‖ ≤ m)
    (big : L * m < ‖bilinear u.val u.val k‖) :
    ∃ S : Finset ℝ, S.card = L+1 ∧
      ∀ ρ ∈ S, 0 < (inner ℂ (bilinear u.val u.val k) (grouped u k ρ)).re := by
  suffices h : ∀ n ≤ L+1, ∃ S : Finset ℝ, S.card = n ∧
      ∀ ρ ∈ S, 0 < (inner ℂ (bilinear u.val u.val k) (grouped u k ρ)).re from h _ le_rfl
  intro n
  induction n with
  | zero => intro; exact ⟨∅, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨S,sz,pos⟩ := ih (by omega)
    obtain ⟨ρ,out,yes⟩ := more cap big S (by omega)
    exact ⟨insert ρ S, by simp [sz,out], by simpa using And.intro yes pos⟩

end
end APulso.Diameters
