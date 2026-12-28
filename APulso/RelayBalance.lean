import APulso.RelayFamily
import APulso.Approximation

/-! An occupied horizontal wave and the row that feeds it. The same
vertical kick is applied above every one of these planar motions. -/

namespace APulso.Crosswind.Balance
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex
noncomputable section

/-- A vertical mode at (n,−1). The choices n=1,3 differ by (2,0). -/
def side (n : ℤ) : Wave.Mode where
  k := (n,-1,0)
  nz := by simp
  v := Z 1
  real := by ext j; fin_cases j <;> simp [Z,conjVec,Matrix.cons_val_two]
  div := by simp [Z,PiLp.inner_apply,freq,Fin.sum_univ_three,Matrix.cons_val_two]

variable (b c m : ℝ) (α : ℂ)

def extra (c m : ℝ) := addKick (Wave.harmonic (side 1) (c*I)) (Wave.harmonic (side 3) m)

def base (b : ℝ) := addKick (state 0 1) (Wave.harmonic Relay.seed (b*I))

def launch (b c m : ℝ) (α : ℂ) :=
  addKick (addKick (state α 1) (Wave.harmonic Relay.seed (b*I))) (rescale (extra c m) α.im)

theorem raw :
    (launch b c m α).val = (state α 1).val + Wave.rows Relay.seed (b*I) +
      α.im • (extra c m).val := rfl

theorem zero : launch b c m 0 = base b := by
  apply Subtype.ext
  rw [raw,zero_im,zero_smul,add_zero]
  rfl

theorem same_kick :
    (launch b c m (α+1)).val - (launch b c m α).val =
      (state 1 0).val - (state 0 0).val := by
  rw [raw,raw,add_im,one_im,add_zero,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  simpa only [Crosswind.family,state,addKick,add_sub_add_right_eq_sub] using
    (Crosswind.family 0).increment α 1

private theorem planar : Planar (base b).val := by
  change Planar ((state 0 1).val + Wave.rows Relay.seed (b*I))
  constructor
  · intro k hk
    rw [Pi.add_apply,(Crosswind.planar 1).plane k hk,zero_add,Wave.rows_off]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl) <;> exact hk rfl
  · intro k
    rw [Pi.add_apply,PiLp.add_apply,(Crosswind.planar 1).flat k]
    unfold Wave.rows
    split_ifs <;> simp [Relay.seed,Matrix.cons_val_two]

private theorem extra_vertical : Vertical (extra c m).val := by
  have vert (n : ℤ) (z : ℂ) : Vertical (Wave.rows (side n) z) := by
    constructor
    · intro k hk
      apply Wave.rows_off
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl|rfl) <;> exact hk rfl
    all_goals intro k; unfold Wave.rows; split_ifs <;> simp [side,Z]
  exact (vert 1 (c*I)).add (vert 3 m)

def family (b c m : ℝ) : Family where
  launch := launch b c m
  planar := by rw [zero]; exact planar b
  vert x := by
    rw [raw,raw,zero_im,zero_smul,add_zero,add_sub_right_comm,add_sub_add_right_eq_sub]
    exact (Crosswind.vert x 1).add ((extra_vertical c m).smul _)
  add x y := by
    rw [raw,raw,raw,raw,add_im,add_smul,zero_im,zero_smul,state_add]
    abel

/-- Changing c or m leaves the entire horizontal motion fixed. -/
theorem common {t : ℝ} (ht : 0 ≤ t) :
    Vertical ((PeriodicIVP.flow.value (launch b c m α) t).val -
      (PeriodicIVP.flow.value (base b) t).val) := by
  rw [← zero b c m]
  exact (family b c m).vertical α ht

end
end APulso.Crosswind.Balance
