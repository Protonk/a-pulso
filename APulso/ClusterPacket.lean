import APulso.Cluster
import APulso.StillStart
import APulso.SumState

/-! Complex vertical amplitudes realized by real admissible velocities.
At longitudinal frequency one, only positive transverse frequencies
are populated. Their conjugate partners have longitudinal frequency −1. -/

namespace APulso.Slice
open Toromi Toromi.Lifetime Toromi.Sobolev Toromi.GlobalControl Toromi.SuccessorProcedure
noncomputable section

variable {m : ℕ}

private def verticalTone (n : ℕ) (c : ℂ) : State :=
  Wave.harmonic (oblique one_pos 1 n) c

/-- The low row retained throughout the experiment. -/
def basePacket (c : ℂ) : State := verticalTone 1 c

/-- A specified low row and m auxiliary rows. The amplitudes are Fourier
coefficients, so the physical wave at i has amplitude 2 ‖a i‖. -/
def packet (L : ℕ) (a : Option (Fin m) → ℂ) : State :=
  sumState (fun i => verticalTone (tone L i) (a i)) Finset.univ

theorem basePacket_vertical (c : ℂ) : Vertical (basePacket c).val :=
  oblique_vertical _ _ _ _

theorem packet_vertical (L : ℕ) (a : Option (Fin m) → ℂ) : Vertical (packet L a).val :=
  sumState_vertical _ _ (fun _ => oblique_vertical _ _ _ _)

theorem basePacket_row (c : ℂ) (j : ℤ) :
    (basePacket c).val (key 1 1 j) 2 = if j = 1 then c else 0 := by
  simpa only [basePacket,verticalTone,Nat.cast_one] using oblique_row one_pos one_pos j (↑(1:ℕ)) c

theorem packet_row (L : ℕ) (a : Option (Fin m) → ℂ) (j : ℤ) :
    (packet L a).val (key 1 1 j) 2 = ∑ i, if j = (tone L i : ℤ) then a i else 0 := by
  rw [packet,sumState_apply]
  exact Finset.sum_congr rfl fun i _ => oblique_row one_pos one_pos _ _ _

theorem packet_other (L : ℕ) (a : Option (Fin m) → ℂ)
    (K : ℕ) (other : K ≠ 1) (j : ℤ) :
    (packet L a).val (key K 1 j) 2 = 0 := by
  rw [packet,sumState_apply]
  exact Finset.sum_eq_zero (fun _ _ => oblique_other one_pos 1 _ _ K other j)

private theorem verticalTone_size (n : ℕ) (c : ℂ) {L : ℕ} {B : ℝ}
    (pos : 0 < L) (le : L ≤ n) (cap : ‖c‖ ≤ B) :
    minusOne (verticalTone n c).val ≤ 2*B/L := by
  let p := oblique (K := 1) one_pos 1 n
  have norm : ‖p.v‖ = 1 := Nine.xNorm
  have len : (L:ℝ) ≤ length p.k := by
    apply le_trans (show (L:ℝ) ≤ n by exact_mod_cast le)
    simpa [p,oblique,key,vector,length] using PiLp.norm_apply_le (vector (key 1 1 n)) 1
  change minusOne (Wave.harmonic p c).val ≤ _
  rw [Wave.harmonic_size,Wave.harmonic_wiener,norm,mul_one,mul_comm,← div_eq_mul_inv]
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast pos) len)
  gcongr

theorem basePacket_size (c : ℂ) : minusOne (basePacket c).val ≤ 2 * ‖c‖ := by
  simpa only [basePacket,Nat.cast_one,div_one] using verticalTone_size 1 c one_pos le_rfl le_rfl

/-- Bounded auxiliary coefficients cost O(m/L), independently of phase. -/
theorem packet_gap (L : ℕ) (a : Option (Fin m) → ℂ) {B : ℝ}
    (hL : 2 ≤ L) (cap : ∀ i, ‖a (some i)‖ ≤ B) :
    minusOne ((packet L a).val - (basePacket (a none)).val) ≤ m * (2*B/L) := by
  let f (i : Fin m) := verticalTone (tone L (some i)) (a (some i))
  have split : (packet L a).val = (basePacket (a none)).val + (sumState f Finset.univ).val := by
    rw [packet,sumState_val,Fintype.sum_option]
    rfl
  rw [split,add_sub_cancel_left]
  apply (sumState_size f Finset.univ).trans
  calc
    _ ≤ ∑ _ : Fin m, 2*B/L := Finset.sum_le_sum fun i _ =>
      verticalTone_size _ _ (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos i.val)) (cap i)
    _ = _ := by simp

theorem packet_size (L : ℕ) (a : Option (Fin m) → ℂ) {B : ℝ}
    (hL : 2 ≤ L) (cap : ∀ i, ‖a (some i)‖ ≤ B) :
    minusOne (packet L a).val ≤ 2 * ‖a none‖ + m * (2*B/L) := by
  have low := (NegativeBound.state _).mono (basePacket_size (a none))
  have high := (NegativeBound.state (stateDifference (packet L a) (basePacket (a none)))).mono
    (packet_gap L a hL cap)
  simpa only [stateDifference,add_sub_cancel] using (low.add high).total

end
end APulso.Slice
