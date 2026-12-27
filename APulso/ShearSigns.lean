import APulso.ShearMatch

/-! Only two pairs grow. An effect between growing pairs exists in one
launch and every such effect is nonpositive in the other. -/

namespace APulso.Interference
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Brocot Finset
open scoped InnerProductSpace
noncomputable section

abbrev K := V (-2)
abbrev Q := V (-1)

theorem gains (s : Bool) :
    let u := (launch s).state
    gain u K = 50000 ∧ gain u Q = 280000 ∧
    gain u (V 0) = -310000 ∧ gain u (V 1) = -120000 := by
  dsimp only
  simp only [K,Q,Launch.gain_V,expand_load]
  cases s <;> norm_num [launch,vertical,shear,Complex.mul_re,Complex.mul_im]

theorem readings (s : Bool) :
    let u := (launch s).state
    outsideReceipt (Rows.pair K) u Q = -100000 ∧
    motionEffect u K Q = (if s then -1500000 else 2500000) ∧
    motionEffect u Q K = -3800000 := by
  dsimp only
  rw [Launch.removal_eq _ (by decide),Launch.motion_eq _ (by decide),
    Launch.motion_eq _ (by decide)]
  simp only [Launch.speed,expand_load]
  cases s <;> norm_num [Launch.term,launch,vertical,shear,Complex.mul_re,Complex.mul_im]

theorem extra_reading (s : Bool) :
    ‖((launch s).mask (Rows.pair Q)).load (-2)‖ ^ 2 =
      if s then 5000000 else 13000000 := by
  rw [Launch.load_without,expand_load,Complex.sq_norm,Complex.normSq_apply]
  cases s <;> norm_num [Launch.term,launch,vertical,shear,Complex.mul_re,Complex.mul_im]

private theorem gain_zero (s : Bool) (k : Lattice)
    (off : k ∉ (launch s).A.image H ∪ (launch s).C.image V ∪
      (launch s).C.image (fun j => -V j)) :
    gain (launch s).state k = 0 := by
  have z : (launch s).state.val k = 0 := (launch s).support k off
  simp [gain,rowWork,z]

theorem growing (s : Bool) (p : Lattice) (pos : 0 < gain (launch s).state p) :
    (p = K ∨ p = -K) ∨ (p = Q ∨ p = -Q) := by
  by_cases off : p ∉ (launch s).A.image H ∪ (launch s).C.image V ∪
      (launch s).C.image (fun j => -V j)
  · rw [gain_zero s p off] at pos; exact (lt_irrefl _ pos).elim
  push Not at off
  obtain ⟨_,_,a,b⟩ := gains s
  simp only [mem_union,mem_image] at off
  rcases off with ((⟨m,_,rfl⟩|⟨m,hm,rfl⟩)|⟨m,hm,rfl⟩)
  · rw [Launch.gain_H] at pos
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (sq_nonneg _)) pos).elim
  · simp only [launch,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact .inl (.inl rfl)
    · exact .inr (.inl rfl)
    · linarith
    · linarith
  · rw [gain_neg] at pos
    simp only [launch,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact .inl (.inr rfl)
    · exact .inr (.inr rfl)
    · linarith
    · linarith

private theorem flip_left (u : State) (k q : Lattice) :
    motionEffect u (-k) q = motionEffect u k q := by
  have e : (Rows.pair (-k)).keys = (Rows.pair k).keys := by
    simp only [Rows.pair,neg_neg,pair_comm]
  have same (f : Coeffs) : pairPart (-k) f = pairPart k f := by
    funext p; simp only [pairPart,e]
  simp only [motionEffect,effect,same,e]

private theorem flip_right (u : State) (k q : Lattice) :
    motionEffect u k (-q) = motionEffect u k q := by
  by_cases h : q ∈ (Rows.pair k).keys
  · simp [motionEffect,effect,Rows.paired,h]
  have g : -q ∉ (Rows.pair k).keys := by simpa [Rows.paired] using h
  rw [motionEffect,← effect_change u k (field_legal u) g,← effect_change u k (field_legal u) h,
    gain_neg,gain_neg]

def helps (u : State) : Prop :=
  ∃ k q, 0 < gain u k ∧ 0 < gain u q ∧ 0 < motionEffect u k q

theorem opposite :
    helps (launch false).state ∧ ¬helps (launch true).state := by
  constructor
  · exact ⟨K,Q,by rw [(gains false).1]; norm_num,by rw [(gains false).2.1]; norm_num,
      by rw [(readings false).2.1]; norm_num⟩
  rintro ⟨k,q,hk,hq,h⟩
  have self (u : State) (j : Lattice) : motionEffect u j j = 0 := by
    simp [motionEffect,effect,Rows.pair]
  rcases growing _ _ hk with (rfl|rfl)|(rfl|rfl) <;>
    rcases growing _ _ hq with (rfl|rfl)|(rfl|rfl) <;>
    norm_num [flip_left,flip_right,self,(readings true).2.1,(readings true).2.2] at h

theorem rising (s : Bool) :
    HasDerivWithinAt (fun t => slopeSize (PeriodicIVP.flow.value (launch s).state t))
      352400 (Set.Ici 0) 0 := by
  let u := (launch s).state
  apply (slope_rate u ⟨le_rfl,PeriodicIVP.flow.positive _⟩).congr_deriv
  rw [PeriodicIVP.flow.initial,← (gain_sum u).tsum_eq]
  let S : Finset Lattice := {H (-4),H (-3),H (-2),H (-1),H 1,H 2,H 3,H 4,
    K,Q,V 0,V 1,-K,-Q,-V 0,-V 1}
  have sparse (k : Lattice) (out : k ∉ S) : length k ^ 2 * gain u k = 0 := by
    apply mul_eq_zero_of_right
    apply gain_zero
    intro hit
    apply out
    simp only [launch,image_insert,image_singleton,mem_union,mem_insert,mem_singleton] at hit
    simp only [S,K,Q,mem_insert,mem_singleton]
    tauto
  rw [tsum_eq_sum sparse]
  obtain ⟨a,b,c,d⟩ := gains s
  unfold S u
  repeat rw [sum_insert (by decide)]
  simp only [sum_singleton,gain_neg,MildState.length_neg,a,b,c,d,Launch.gain_H,K,Q,V_sq,H_sq]
  cases s <;> norm_num [launch,shear,Complex.sq_norm,Complex.normSq_apply]

end
end APulso.Interference
