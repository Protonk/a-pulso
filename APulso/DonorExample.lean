import APulso.ShearSigns

/-! A shrinking donor helps a growing row by presence. Moving the donor
in the direction of its actual rate increases the recipient's gain. -/

namespace APulso.Interference.Donor
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Brocot Finset
open scoped InnerProductSpace
noncomputable section

def wind (m : ℤ) : ℂ := if m = 1 ∨ m = -1 then 32 else 0

def cargo (n : ℤ) : ℂ :=
  if n = 0 then 24*Complex.I else if n = 1 then -8*Complex.I else
  if n = 2 then -8-8*Complex.I else 0

def exampleData : Launch where
  A := {-1,1}
  C := {0,1,2}
  a := wind
  c := cargo
  a0 := by norm_num [wind]
  real m := by
    simp only [wind,neg_eq_iff_eq_neg,neg_neg]
    split_ifs <;> try omega
    all_goals simp
  shear m hm := by simp [wind,show m ≠ 1 by simp at hm; tauto, show m ≠ -1 by simp at hm; tauto]
  vertical n hn := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    simp [cargo,hn.1,hn.2.1,hn.2.2]

abbrev u := exampleData.state

theorem global : 0 < observable u := exampleData.global

private theorem supply (n : ℤ) :
    exampleData.load n = exampleData.term n 2 + exampleData.term n 1 + exampleData.term n 0 := by
  simp [Launch.load,exampleData,Launch.term]

theorem gains : gain u (V 0) = -576 ∧ gain u (V 1) = -2176 ∧ gain u (V 2) = 1408 := by
  simp only [u,Launch.gain_V,supply]
  norm_num [exampleData,Launch.term,wind,cargo,Complex.sq_norm,Complex.normSq_apply]

theorem work : rowWork u (V 1) = -2048 := by
  have g := gains.2.1
  rw [gain,V_sq] at g
  have n : ‖u.val (V 1)‖ ^ 2 = 64 := by
    norm_num [u,Launch.row,Z,exampleData,cargo,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,
      Matrix.cons_val_two,Complex.sq_norm,Complex.normSq_apply]
  rw [n] at g
  norm_num at g
  linarith

theorem readings :
    outsideReceipt (Rows.pair (V 1)) u (V 0) = 0 ∧
    outsideReceipt (Rows.pair (V 1)) u (V 2) = -2048 ∧
    motionEffect u (V 1) (V 0) = -393216 ∧
    motionEffect u (V 1) (V 2) = 61440 := by
  simp only [u,Launch.removal_eq _ (show (1:ℤ) ≠ 0 by decide),
    Launch.removal_eq _ (show (1:ℤ) ≠ 2 by decide),
    Launch.motion_eq _ (show (1:ℤ) ≠ 0 by decide),Launch.motion_eq _ (show (1:ℤ) ≠ 2 by decide),
    Launch.speed,supply]
  norm_num [exampleData,Launch.term,wind,cargo,Complex.sq_norm,Complex.normSq_apply]


private theorem receipt (k : Lattice) (h : k ∉ (Rows.pair (V 1)).keys) :
    outsideReceipt (Rows.pair (V 1)) u k =
      gain (omitRows (Rows.pair (V 1)) u) k - gain u k := by
  rw [outsideReceipt,if_neg h,gain,gain,omitRows_apply,if_neg h,sub_sub_sub_cancel_right]

private theorem reverse (k : Lattice) :
    outsideReceipt (Rows.pair (V 1)) u (-k) = outsideReceipt (Rows.pair (V 1)) u k ∧
    motionEffect u (V 1) (-k) = motionEffect u (V 1) k := by
  by_cases h : k ∈ (Rows.pair (V 1)).keys
  · simp [outsideReceipt,motionEffect,effect,Rows.paired,h]
  have g : -k ∉ (Rows.pair (V 1)).keys := by simpa [Rows.paired] using h
  rw [receipt _ g,receipt _ h,motionEffect,← effect_change u _ (field_legal u) g,
    ← effect_change u _ (field_legal u) h,gain_neg,gain_neg,gain_neg]
  exact ⟨rfl,rfl⟩

private theorem absent (k : Lattice)
    (off : k ∉ exampleData.A.image H ∪ exampleData.C.image V ∪
      exampleData.C.image (fun j => -V j)) : gain u k = 0 := by
  simp [gain,rowWork,show u.val k = 0 from exampleData.support k off]

theorem no_overlap (q : Lattice) (fed : outsideReceipt (Rows.pair (V 1)) u q < 0) :
    motionEffect u (V 1) q = 61440 := by
  by_cases out : q ∉ exampleData.A.image H ∪ exampleData.C.image V ∪
      exampleData.C.image (fun j => -V j)
  · have h : u.val q = 0 := exampleData.support q out
    simp [outsideReceipt,rowWork,omitRows_apply,h] at fed
  push Not at out
  simp only [mem_union,mem_image] at out
  rcases out with ((⟨m,_,rfl⟩|⟨j,h,rfl⟩)|⟨j,h,rfl⟩)
  · have a : H m ∉ (Rows.pair (V 1)).keys := by simp [H,V,Rows.pair]
    rw [receipt _ a,u,← Launch.masked,Launch.gain_H,Launch.gain_H] at fed
    simp [Launch.mask,a] at fed
  · simp only [exampleData,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · linarith [readings.1]
    · simp [outsideReceipt,Rows.pair] at fed
    exact readings.2.2.2
  · rw [(reverse _).1] at fed
    rw [(reverse _).2]
    simp only [exampleData,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · linarith [readings.1]
    · simp [outsideReceipt,Rows.pair] at fed
    exact readings.2.2.2

private theorem classify (k : Lattice) :
    gain u k < 0 ∨ k = V 2 ∨ k = -V 2 ∨ u.val k = 0 := by
  by_cases out : k ∉ exampleData.A.image H ∪ exampleData.C.image V ∪
      exampleData.C.image (fun j => -V j)
  · exact .inr (.inr (.inr (exampleData.support k out)))
  push Not at out
  simp only [mem_union,mem_image] at out
  obtain ⟨a,b,_⟩ := gains
  rcases out with ((⟨m,h,rfl⟩|⟨j,h,rfl⟩)|⟨j,h,rfl⟩)
  · simp only [exampleData,mem_insert,mem_singleton] at h
    left
    rcases h with rfl | rfl <;>
      norm_num [u,Launch.gain_H,exampleData,wind,Complex.sq_norm,Complex.normSq_apply]
  · simp only [exampleData,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact .inl (by linarith)
    · exact .inl (by linarith)
    exact .inr (.inl rfl)
  · rw [gain_neg]
    simp only [exampleData,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact .inl (by linarith)
    · exact .inl (by linarith)
    exact .inr (.inr (.inl rfl))

/-- At this instant, every pair helping a growing observer by its
presence is itself shrinking. -/
theorem shrinking_supply (q k : Lattice) (growth : 0 < gain u q)
    (supply : 0 < effect u k u.val q) : gain u k < 0 := by
  have pair : q = V 2 ∨ q = -V 2 := by
    rcases classify q with h|h|h|h
    · linarith
    · exact Or.inl h
    · exact Or.inr h
    simp [gain,rowWork,h] at growth
  rcases classify k with h|h|h|h
  · exact h
  · rcases pair with rfl|rfl <;> simp [effect,Rows.pair,h] at supply
  · rcases pair with rfl|rfl <;> simp [effect,Rows.pair,h] at supply
  have empty : pairPart k u.val = 0 := by
    funext p
    unfold pairPart
    split
    · rename_i hp
      simp only [Rows.pair,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl <;> simp [u.property.1.2.1,h,conjVec]; rfl
    rfl
  simp [effect,empty,bilinear,advectTerm,projection] at supply

theorem rising :
    HasDerivWithinAt (fun t => slopeSize (PeriodicIVP.flow.value u t)) 4352 (Set.Ici 0) 0 := by
  apply (slope_rate u ⟨le_rfl,PeriodicIVP.flow.positive _⟩).congr_deriv
  rw [PeriodicIVP.flow.initial,← (gain_sum u).tsum_eq]
  let S : Finset Lattice := {H (-1),H 1,V 0,V 1,V 2,-V 0,-V 1,-V 2}
  have sparse (k : Lattice) (out : k ∉ S) : length k ^ 2 * gain u k = 0 := by
    apply mul_eq_zero_of_right
    apply absent
    intro hit
    apply out
    simp only [exampleData,image_insert,image_singleton,mem_union,mem_insert,mem_singleton] at hit
    simp only [S,mem_insert,mem_singleton]
    tauto
  rw [tsum_eq_sum sparse]
  obtain ⟨a,b,c⟩ := gains
  unfold S
  repeat rw [sum_insert (by decide)]
  simp only [sum_singleton,gain_neg,MildState.length_neg,a,b,c]
  norm_num [u,Launch.gain_H,V_sq,H_sq,exampleData,wind,Complex.sq_norm,Complex.normSq_apply]

end
end APulso.Interference.Donor
