import APulso.Approximation
import APulso.LongTurn
import APulso.Oblique
import APulso.Wait

/-! One replay after the second scheduled kick. A static estimate of the
projected interaction implies an error bound for the fresh observable
at the actual terminal field. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Real HeatRay
noncomputable section

namespace Modes

variable {N M : ℕ} {γ h E : ℝ}

/-- Opening state for the single edited coast. -/
def opening (p q : Oblique N M) (γ : ℝ) : State :=
  addKick (single p.toDirection (1/16)) (probe q γ)

private theorem single_laplacian (p : Direction N) (x : ℝ) :
    PeriodicStability.laplacian (single p x).val = (-(N:ℝ)^2) • (single p x).val := by
  funext k
  rw [PeriodicStability.laplacian, Pi.smul_apply]
  by_cases hk : k = p.k ∨ k = -p.k
  · rcases hk with rfl | rfl
    · rw [p.length_eq]
    · rw [MildState.length_neg, p.length_eq]
  have zero : (single p x).val k = 0 := if_neg hk
  rw [zero, smul_zero, smul_zero]

private theorem opening_mass (p q : Oblique N M) (small : |γ| ≤ 1/48) :
    wiener (opening p q γ).val ≤ N := by
  have gap := (le_abs_self _).trans (wiener_gap (opening p q γ) (single p.toDirection (1/16)))
  rw [show (opening p q γ).val - (single p.toDirection (1/16)).val =
    (probe q γ).val from add_sub_cancel_left _ _, single_mass] at gap
  norm_num at gap
  linarith only [gap, probe_mass q γ, Nat.cast_nonneg (α := ℝ) N,
    mul_le_mul_of_nonneg_left small (Nat.cast_nonneg N)]

private theorem opening_heat (p q : Oblique N M) (small : |γ| ≤ 1/48) :
    NegativeBound (-(N:ℝ)^2 • (opening p q γ).val -
      PeriodicStability.laplacian (opening p q γ).val) (4*N) := by
  have linear (a b : Coeffs) :
      PeriodicStability.laplacian (a+b) =
        PeriodicStability.laplacian a + PeriodicStability.laplacian b := by
    funext k
    simp only [PeriodicStability.laplacian, Pi.add_apply, smul_add]
  have e : (opening p q γ).val =
      (single p.toDirection (1/16)).val + (probe q γ).val := rfl
  have h := (NegativeBound.state (probe q γ)).smul (length (probeMode q).k ^ 2 - (N:ℝ)^2)
  rw [e, linear, single_laplacian, probe, Wave.cosine_laplacian, smul_add, add_sub_add_left_eq_sub]
  rw [← sub_smul, neg_sub_neg]
  exact h.mono ((mul_le_of_le_one_right (abs_nonneg _)
    ((probe_size q γ).trans (by linarith))).trans (probe_mismatch q))

/-- The closing kick cancels precisely the original shear in the
reference. The surviving probe and the missing part of b are small. -/
theorem closing (p q : Oblique N M) (small : |γ| ≤ 1/48)
    (b : State) (size : minusOne b.val ≤ 1/8) (ht : 0 ≤ h) :
    let v := Transfer.path N (opening p q γ) b h
    let d := single p.toDirection (-decay N h/16)
    48 * minusOne ((addKick v d).val - b.val) ≤ 9 * decay N h := by
  intro v d
  let δ := decay N h
  obtain ⟨lo,hi⟩ := Transfer.decay_bounds (N := N) ht
  have last : d.val = (-δ) • (single p.toDirection (1/16)).val := by
    rw [← single_scaled, show -δ * (1/16) = -δ/16 by ring]
  have e : (addKick v d).val - b.val = δ • (probe q γ).val - δ^2 • b.val := by
    change δ • ((single p.toDirection (1/16)).val + (probe q γ).val) +
      (1-δ^2) • b.val + d.val - b.val = _
    rw [last]
    module
  have bound := ((NegativeBound.state (probe q γ)).smul δ).sub
    ((NegativeBound.state b).smul (δ^2))
  rw [e]
  refine (mul_le_mul_of_nonneg_left bound.total (by norm_num : (0:ℝ) ≤ 48)).trans ?_
  rw [abs_of_nonneg (show 0 ≤ δ from lo), abs_of_nonneg (sq_nonneg _)]
  have a := mul_le_mul_of_nonneg_left (show minusOne (probe q γ).val ≤ 1/24 from
    (probe_size q γ).trans (by linarith)) (show 0 ≤ δ from lo)
  have c := mul_le_mul_of_nonneg_left size (sq_nonneg δ)
  have sq : δ^2 ≤ δ := by change decay N h ^ 2 ≤ decay N h; nlinarith
  change _ ≤ 9 * δ
  change 0 ≤ δ at lo
  linarith only [a, c, sq, lo]

/-- Insert the oblique probe just after the second scheduled kick.
The estimate holds after any further unforced wait. -/
theorem endpoint (p q : Oblique N M) (small : |γ| ≤ 1/48) (ht : 0 < h)
    (b : State) (mass : wiener b.val ≤ 1) (heat : plusOne b.val ≤ 1)
    (size : minusOne b.val ≤ 1/8) (live : 0 < observable b) {s : ℝ} (hs : 0 ≤ s)
    (cross : let a := opening p q γ
             NegativeBound (bilinear a.val a.val - (2*(N:ℝ)^2) • b.val) E) :
    |APulso.fresh ((longTurn p.toDirection h ht).edited (probe q γ) 3 ++ [.coast s]) still -
        APulso.fresh [.coast s] b|
      ≤ 48 * h * (7*N + E) + 9 * decay N h := by
  let w := longTurn p.toDirection h ht
  let d := single p.toDirection (-decay N h/16)
  let v := Transfer.path N (opening p q γ) b
  have c : Transfer N (opening p q γ) b E :=
    ⟨p.pos, opening_mass p q small, mass, heat, opening_heat p q small, cross⟩
  obtain ⟨prefixRun,events⟩ := longTurn_edited p.toDirection h ht (probe q γ)
  have through : 1/8 ≤ w.insertedQ (probe q γ) 3 := by
    refine (w.room_of_budget (probe q γ) ?_).inserted_floor 3
    rw [still_G]
    exact show 3 * (w.kickMass + minusOne (probe q γ).val) ≤ 1 - 1/8 by
      unfold w
      linarith only [longTurn_mass p.toDirection h ht, probe_size q γ, small]
  unfold w at through
  rw [History.insertedQ, events, prefixRun.payoff_events] at through
  have floor : 1/8 ≤ payoff [.coast h, .kick d] (v 0) := by
    rw [show v 0 = _ from Transfer.start N (opening p q γ) b]
    exact through.trans (mul_le_of_le_one_left (payoff_nonneg _ _) prefixRun.weight_le_one)
  have compare := (c.forced h).fresh_wait ht.le d b floor hs live
  rw [Transfer.start] at compare
  rw [events, List.append_assoc, prefixRun.fresh_events]
  exact compare.trans (add_le_add le_rfl (closing p q small b size ht.le))

end Modes
end
end APulso
