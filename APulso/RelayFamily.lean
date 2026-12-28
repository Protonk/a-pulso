import APulso.CrosswindGlobal
import APulso.RelayLaunch

/-! Hold the common vertical kick fixed across both launch geometries. -/

namespace APulso.Crosswind.Relay
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex APulso.FourierFlip
noncomputable section
variable (α b : ℂ)

theorem horizontal : Planar (launch 0 b).val := by
  constructor
  · intro k hk
    apply outside
    simp only [support,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact hk rfl
  · intro k
    rw [at_key]
    unfold Launch.raw Wave.rows
    split_ifs <;> simp [Profile.launch,profile,seed,X,Z,Matrix.cons_val_two]

theorem same_difference (β a : ℂ) :
    (launch α b).val - (launch β b).val = (state α a).val - (state β a).val := by
  funext k
  simp only [Pi.sub_apply,at_key,atRow,add_sub_add_right_eq_sub]

def family (b : ℂ) : Family where
  launch x := launch x b
  planar := horizontal b
  vert x := by rw [same_difference _ _ _ 0]; exact vert x 0
  add x y := by
    have h := (Crosswind.family 0).increment x y
    rw [add_sub_assoc,← sub_eq_iff_eq_add',same_difference _ _ _ 0,same_difference _ _ _ 0]
    exact h

theorem same_kick (r : ℝ) :
    (launch (1+r*I) b).val - (launch (r*I) b).val =
      (state 1 0).val - (state 0 0).val := by
  rw [add_comm,same_difference _ _ _ 0]
  exact (Crosswind.family 0).increment (r*I) 1

theorem symmetries (x y : ℝ) :
    Fixed 2 2 (launch x y) ∧ Fixed 0 2 (launch (x*I) y) := by
  have sixth : I^6 = -1 := by rw [show 6 = 2*3 by rfl,pow_mul,I_sq]; norm_num
  constructor <;> intro k <;> by_cases h : k ∈ support
  all_goals try
    rw [outside _ _ k h]
    ext j
    simp [conjVec]
  all_goals
    simp only [support,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> ext j <;> fin_cases j <;>
      norm_num [phase,at_key,V,H,Launch.raw,Profile.launch,profile,Wave.rows,seed,nextRow,
        X,Z,conjVec,sixth,Complex.I_sq,zpow_neg,Matrix.cons_val_two,map_ofNat]

theorem split (r : ℝ) (hb : b.im = 0) {t : ℝ} (ht : 0 ≤ t) :
    marked (launch (1+r*I) b) t = marked (launch 1 b) t + marked (launch (r*I) b) t := by
  have one : Fixed 2 2 (launch 1 b) := by
    simpa [show (b.re : ℂ) = b from Complex.ext (by simp) (by simp [hb])] using
      (symmetries 1 b.re).1
  have other : Fixed 0 2 (launch (r*I) b) := by
    simpa [show (b.re : ℂ) = b from Complex.ext (by simp) (by simp [hb])] using
      (symmetries r b.re).2
  exact (family b).split_effect 1 (r*I) one other ht

end
end APulso.Crosswind.Relay
