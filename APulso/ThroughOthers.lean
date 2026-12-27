import APulso.DirectReturn
import APulso.LateSpread

/-! Many observers feel a strictly negative effect even if their own
pair is suppressed in the computation of the incoming direction. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Finset
open scoped InnerProductSpace
noncomputable section

theorem inputEffect_sum (u : State) (k : Lattice) :
    HasSum (effect u k (bilinear u.val u.val)) (-2 * ‖bilinear u.val u.val k‖ ^ 2) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact effect_sum u k (nonlinear_legal u)

namespace Spread
variable {u : State} {k : Lattice} {N : ℕ} {L : ℝ} (h : Spread u k N L)
include h

theorem small_return (hn : 4 ≤ N) :
    L ^ 2 * (∑' q, |directReturn u k q|) < length k ^ 2 * gain u k := by
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  have c := inputSquares_nn u k
  apply lt_of_le_of_lt _ h
  calc
    _ ≤ L ^ 2 * (16 * inputSquares u k) :=
      mul_le_mul_of_nonneg_left (directReturn_bound u k).2 (sq_nonneg _)
    _ = 4 * L ^ 2 * 4 * inputSquares u k := by ring
    _ ≤ _ := by gcongr

private theorem witness (hn : 4 ≤ N) (hL : 1 ≤ L) (S : Finset Lattice)
    {F : Lattice → ℝ} {W : ℝ} (large : length k ^ 2 * gain u k ≤ W)
    (total : HasSum F (-2 * W)) (small : L * (∑ q ∈ S, |F q|) < W) :
    ∃ q ∉ S, L * |directReturn u k q| < -F q ∧ F q - directReturn u k q < 0 := by
  have lp : 0 < L := by linarith
  have mask : HasSum (fun q => if q ∈ S then |F q| else 0) (∑ q ∈ S, |F q|) := by
    have a := hasSum_sum (s := S) (fun q _ => hasSum_ite_eq q (|F q|))
    simpa only [sum_ite_eq] using a
  have r := (directReturn_bound u k).1.hasSum
  have exists_out : ∃ q ∉ S, L * |directReturn u k q| < -F q := by
    by_contra! no
    have bound := hasSum_le (by
      intro q
      change -F q ≤ (if q ∈ S then |F q| else 0) + L * |directReturn u k q|
      split
      · exact (neg_le_abs _).trans (le_add_of_nonneg_right (by positivity))
      · rw [zero_add]; exact no q ‹_›) total.neg (mask.add (r.mul_left L))
    have b := (h.small_return hn).trans_le large
    have w := lt_of_le_of_lt (by positivity) small
    nlinarith only [small,b,mul_le_mul_of_nonneg_left bound lp.le,
      mul_le_mul_of_nonneg_right hL w.le]
  obtain ⟨q,off,hit⟩ := exists_out
  refine ⟨q,off,hit,?_⟩
  linarith only [hit,neg_le_abs (directReturn u k q),
    mul_le_mul_of_nonneg_right hL (abs_nonneg (directReturn u k q))]

theorem through_motion (hn : 4 ≤ N) (hL : 1 ≤ L) (S : Finset Lattice) (size : S.card ≤ N) :
    ∃ q ∉ S, L * |directReturn u k q| < -motionEffect u k q ∧
      effect u k (vectorField 1 (omitRows (Rows.pair q) u).val) q < 0 := by
  simp_rw [motion_without]
  exact h.witness hn hL S motion_large (motionEffect_sum u k) (h.sends S size)

theorem through_input (hn : 4 ≤ N) (hL : 1 ≤ L) (S : Finset Lattice) (size : S.card ≤ N) :
    ∃ q ∉ S, L * |directReturn u k q| < -effect u k (bilinear u.val u.val) q ∧
      let v := omitRows (Rows.pair q) u
      effect u k (bilinear v.val v.val) q < 0 := by
  obtain ⟨q,off,hit,neg⟩ := h.witness hn hL S h.input_large (inputEffect_sum u k)
    (h.sends_input S size)
  exact ⟨q,off,hit,by dsimp only; rw [input_without]; exact neg⟩

end Spread
end
end APulso.Brocot
