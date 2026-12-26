import APulso.Return

/-! Replay with a kick in a direction named separately from the original
one. For a fixed question every edited run ends at the same field. The
difference between replies is entirely in the action. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Real
noncomputable section

/-- An actual history with specified endpoints, program and accumulated action. -/
def Reaches (a b : State) (cs : List Instruction) (A : ℝ) : Prop :=
  ∃ w : History a b, w.events = cs ∧ w.action = A

namespace Reaches
variable {a b c : State} {cs : List Instruction} {A : ℝ}

theorem start (a : State) : Reaches a a [] 0 := ⟨History.start, rfl, rfl⟩

theorem kick (h : Reaches a b cs A) (d : State) (e : addKick b d = c) :
    Reaches a c (cs ++ [.kick d]) A := by
  subst c
  obtain ⟨w,rfl,rfl⟩ := h
  exact ⟨w.kick d, rfl, rfl⟩

theorem coast (h : Reaches a b cs A) {t J : ℝ} (live : t ∈ (flowPrefix b).attained)
    (e : PeriodicIVP.flow.value b t = c) (cost : flowAction b t = J) :
    Reaches a c (cs ++ [.coast t]) (A+J) := by
  subst c J
  obtain ⟨w,rfl,rfl⟩ := h
  exact ⟨w.coast t live, rfl, rfl⟩

theorem value (h : Reaches a b cs A) : payoff cs a = exp (-A) * observable b := by
  obtain ⟨w,rfl,rfl⟩ := h
  exact w.original

end Reaches

namespace Modes
variable {N : ℕ}

def trial (p q : Direction N) (z : ℝ) : List Instruction :=
  [.kick (single p (1/12)), .kick (single q (-z)),
   .coast (halfLife N), .kick (single p (-1/8)),
   .coast (halfLife N), .kick (single p (1/24))]

private theorem add_first (p q : Direction N) (x y d : ℝ) :
    addKick (pair p q x y) (single p d) = pair p q (x+d) y := by
  have h := add_pair p q x y d 0
  rw [pair_zero_right, add_zero] at h
  exact h

/-- The two initial Wiener masses divided by N suffice for both costs.
The actual terminal field depends only on q and z. -/
theorem trial_run (p q : Direction N) (z B C : ℝ)
    (first : wiener (pair p q (1/12) (-z)).val = N * B)
    (second : wiener (pair p q (-1/12) (-z/2)).val = N * C) :
    Reaches still (single q (-z/4)) (trial p q z) (3*(B^2+C^2)/8) := by
  have a := (Reaches.start still).kick _ (add_still (single p (1/12)))
  have b := a.kick (single q (-z))
    (show addKick (single p (1/12)) (single q (-z)) = pair p q (1/12) (-z) from rfl)
  obtain ⟨live,flow,cost⟩ := pair_half _ _ _ _ _ first
  have c := b.coast live flow cost
  have f := add_first p q (1/12/2) (-z/2) (-1/8)
  rw [show (1:ℝ)/12/2 + -1/8 = -1/12 by norm_num] at f
  have d := c.kick _ f
  obtain ⟨live',flow',cost'⟩ := pair_half _ _ _ _ _ second
  have e := d.coast live' flow' cost'
  have g := add_first p q (-1/12/2) (-z/2/2) (1/24)
  rw [show (-1:ℝ)/12/2 + 1/24 = 0 by norm_num, pair_zero_left,
    show -z/2/2 = -z/4 by ring] at g
  rw [show 3*(B^2+C^2)/8 = 0 + 3*B^2/8 + 3*C^2/8 by ring]
  rw [show -z/2/2 = -z/4 by ring] at e
  exact e.kick _ g

/-- Matching the hidden direction permits cancellation on the first coast. -/
theorem aligned_run (p : Direction N) (z : ℝ) :
    Reaches still (single p (-z/4)) (trial p p z)
      (1/192 + z^2/2 - z/32 - (z/4)^2/2) := by
  have h := trial_run p p z |1/12 + -z| |-1/12 + -z/2|
    (by rw [pair_diag, single_mass]) (by rw [pair_diag, single_mass])
  rw [sq_abs, sq_abs] at h
  convert h using 1
  ring

/-- On disjoint supports, the two masses add on each coast. -/
theorem separate_run {p q : Direction N} (sep : Separate p q) {z : ℝ} (hz : 0 ≤ z) :
    Reaches still (single q (-z/4)) (trial p q z)
      (1/192 + z^2/2 + 3*z/32 - (z/4)^2/2) := by
  have h := trial_run p q z _ _ (pair_mass sep _ _) (pair_mass sep _ _)
  simp only [abs_div, abs_neg, abs_of_nonneg hz] at h
  norm_num at h
  convert h using 1
  ring

theorem turn_edited (p q : Direction N) (z : ℝ) :
    (turn p).edited (single q (-z)) 1 = trial p q z := by
  rw [History.edited, turn_events]
  rfl

/-- At the first cut, inserting minus z along q tests the direction p. -/
def reply (p q : Direction N) (z : ℝ) : ℝ :=
  (turn p).contrast (single q (-z)) 1

theorem reply_of_run (p q : Direction N) (z A : ℝ)
    (run : Reaches still (single q (-z/4)) (trial p q z) A) :
    reply p q z = A + (z/4)^2/2 - 1/192 := by
  rw [reply, History.contrast, History.insertedQ, turn_edited, run.value, single_G,
    ← exp_add, log_exp, History.reading, History.weight, turn_action, still_G, mul_one, log_exp]
  ring

theorem reply_same (p : Direction N) (z : ℝ) : reply p p z = z^2/2 - z/32 := by
  rw [reply_of_run _ _ _ _ (aligned_run p z)]
  ring

theorem reply_other {p q : Direction N} (sep : Separate p q) {z : ℝ} (hz : 0 ≤ z) :
    reply p q z = z^2/2 + 3*z/32 := by
  rw [reply_of_run _ _ _ _ (separate_run sep hz)]
  ring

/-- The same question can reverse its sign while every original
observation agrees. The separation in loss is linear in the probe size. -/
theorem opposite {p q : Direction N} (sep : Separate p q) {z : ℝ} (hz : 0 < z)
    (small : z ≤ 1/24) :
    reply p p z < 0 ∧ 0 < reply q p z ∧ reply q p z - reply p p z = z/8 := by
  have back : Separate q p := ⟨sep.1.symm, fun e => sep.2 (neg_eq_iff_eq_neg.mp e.symm)⟩
  rw [reply_same, reply_other back hz.le]
  refine ⟨?_, by positivity, by ring⟩
  nlinarith only [mul_le_mul_of_nonneg_left small hz.le, hz]

end Modes
end
end APulso
