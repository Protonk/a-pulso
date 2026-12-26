import APulso.ReleasePrice

/-! A price budget bounds each fitted coefficient. Conversely, once
the fixed wind fits strictly, a whole cube of vertical coefficients
fits both the price and the switch-off requirement. -/

namespace APulso.Slice.Late
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.Lifetime
open Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section

/-- The frequency (1, 2i+1, 0) sees only the i-th fitted coefficient. -/
theorem coeff_bound {n : ℕ} {B r : ℝ} {b : Fin n → ℝ}
    (price : 3 * minusOne (release r b).val < B) (i : Fin n) : |b i| ≤ B := by
  let k : Lattice := (1,oddFreq i,0)
  have one : (1:ℝ) ≤ oddFreq i := by
    exact_mod_cast (show 1 ≤ oddFreq i by unfold oddFreq; omega)
  have pos : 0 < length k := zero_lt_one.trans_le (frequency_gap (by simp [k]))
  have len : length k ≤ 3 * (oddFreq i:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold k
    rw [Band.line_sq,Int.cast_one,Int.cast_natCast]
    nlinarith only [one]
  have line : (∑ p, (b p:ℂ) * row 1 p (oddFreq i)) = (b i:ℂ) * row 1 i (oddFreq i) := by
    rw [Finset.sum_eq_single i]
    · intro p _ ne
      have off : ¬(oddFreq p ≤ oddFreq i ∧ oddFreq i ≤ oddFreq p) := by
        unfold oddFreq
        omega
      simp [row,grad,tones,off]
    simp
  have size : ‖(release r b).val k‖ = |b i| * (oddFreq i:ℝ) := by
    simp [release,under,Band.pair,addKick,Band.shear,Band.cargo,Band.line,k,
      PiLp.norm_single,line]
    simp [row,grad,tones]
  have charge := NegativeBound.state (release r b) {k}
  rw [Finset.sum_singleton,negativeRow,size,← div_eq_inv_mul] at charge
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le one)
  refine ((div_le_iff₀ pos).mp charge).trans
    ((mul_le_mul_of_nonneg_left len (minusOne_nonneg _)).trans ?_)
  rw [← mul_assoc,mul_comm _ 3]
  exact mul_le_mul_of_nonneg_right price.le (by positivity)

theorem release_box (n : ℕ) {B r : ℝ}
    (cheap : 3 * minusOne (wind r).shear.val < allowance B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : Fin n → ℝ, (∀ i, |b i| ≤ δ) →
      3 * minusOne (release r b).val < B ∧ Real.exp (-B) < observable (release r b) := by
  rw [wind_price] at cheap
  let δ := (allowance B - 6 * |r|) / (12 * (n:ℝ) + 1)
  have pos : 0 < δ := div_pos (sub_pos.mpr cheap) (by positivity)
  have scale : (12 * (n:ℝ) + 1) * δ = allowance B - 6 * |r| :=
    mul_div_cancel₀ _ (by positivity)
  refine ⟨δ,pos,fun b hb => ?_⟩
  have cap : ∑ i, |b i| ≤ n * δ := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  have cost : 3 * minusOne (release r b).val < allowance B :=
    (release_price r b).trans_lt (by linarith only [cap,scale,pos])
  exact ⟨(lt_min_iff.mp cost).1,lt_of_lt_of_le
    (by linarith only [(lt_min_iff.mp cost).2]) (terminal_floor _)⟩

end
end APulso.Slice.Late
