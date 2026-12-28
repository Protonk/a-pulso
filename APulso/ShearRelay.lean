import APulso.ShearWork
import APulso.EmptyRecipient

/-! Change only the row upstream of the helper. The recipient's gain
and the helper's effect stay fixed while the helper ceases to be a donor. -/

namespace APulso.Interference.Relay
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Brocot Finset Filter Topology
noncomputable section

def wind (m : ℤ) : ℂ := if m = 1 ∨ m = -1 then 16 else 0

def cargo (full : Bool) (n : ℤ) : ℂ :=
  if n = 0 then (if full then 2 else 1) else if n = 1 then -4*Complex.I else
  if n = 2 then -2 else 0

def launch (full : Bool) : Launch where
  A := {-1,1}
  C := {0,1,2}
  a := wind
  c := cargo full
  a0 := by norm_num [wind]
  real m := by
    simp only [wind,neg_eq_iff_eq_neg,neg_neg]
    split_ifs <;> try omega
    all_goals simp
  shear m hm := by simp [wind,show m ≠ 1 by simp at hm; tauto, show m ≠ -1 by simp at hm; tauto]
  vertical n hn := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    simp [cargo,hn.1,hn.2.1,hn.2.2]

abbrev u (full : Bool) := (launch full).state

variable (full : Bool)

theorem global : 0 < observable (u full) := (launch full).global

theorem readings : effect (u full) (V 1) (u full).val (V 2) = 128 ∧
    effect (u full) (V 0) (u full).val (V 2) = 0 := by
  simp only [effect_presence,u,Launch.removal_eq _ (show (1:ℤ) ≠ 2 by decide),
    Launch.removal_eq _ (show (0:ℤ) ≠ 2 by decide)]
  norm_num [launch,Launch.term,cargo,wind]

theorem work : rowWork (u full) (V 0) = (if full then -128 else -64) ∧
    rowWork (u full) (V 1) = (if full then 0 else -64) ∧ rowWork (u full) (V 2) = 128 := by
  simp only [u,Launch.work_V]
  cases full <;> norm_num [Launch.load,launch,Launch.term,cargo,wind]

theorem gains : gain (u full) (V 0) = (if full then -132 else -65) ∧
    gain (u full) (V 1) = (if full then -32 else -96) ∧ gain (u full) (V 2) = 108 := by
  simp only [u,Launch.gain_V]
  cases full <;> norm_num [Launch.load,launch,Launch.term,cargo,wind,Complex.sq_norm,
    Complex.normSq_apply]

theorem sent : outgoingWork (u full) (V 0) = (if full then 128 else 64) ∧
    outgoingWork (u full) (V 1) = 128 ∧ outgoingWork (u full) (V 2) = 0 := by
  simp only [u,Launch.outgoing_V]
  cases full <;> norm_num [launch,Launch.term,cargo,wind]

private def keys : Finset Lattice := {H (-1),H 1,V 0,V 1,V 2,-V 0,-V 1,-V 2}

private theorem outside (k : Lattice) (off : k ∉ keys) : (u full).val k = 0 := by
  apply (launch full).support
  intro hit
  apply off
  simp only [launch,image_insert,image_singleton,mem_union,mem_insert,mem_singleton] at hit
  simp only [keys,mem_insert,mem_singleton]
  tauto

private theorem finite (f : Lattice → ℝ) (off : ∀ k, (u full).val k = 0 → f k = 0) :
    ∑' k, f k = f (H (-1)) + (f (H 1) + (f (V 0) + (f (V 1) + (f (V 2) +
      (f (-V 0) + (f (-V 1) + f (-V 2))))))) := by
  rw [tsum_eq_sum (s := keys) (fun k h => off k (outside full k h))]
  unfold keys
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]

theorem totals : grossWork (u full) = (if full then 512 else 384) ∧
    drawdown (u full) = 256 ∧ growingWork (u full) = 256 := by
  have horiz (m : ℤ) : rowWork (u full) (H m) = 0 := (launch full).work_H m
  obtain ⟨a,b,c⟩ := work full
  constructor
  · obtain ⟨p,q,r⟩ := sent full
    have zero (m : ℤ) : outgoingWork (u full) (H m) = 0 := (launch full).outgoing_H m
    rw [grossWork,finite full _ (by intro k h; simp [outgoingWork,orderedWork,h])]
    simp only [outgoing_neg,zero,p,q,r]
    cases full <;> norm_num
  constructor
  · rw [drawdown,finite full _ (by intro k h; simp [rowWork,h])]
    simp only [rowWork_neg,horiz,a,b,c]
    cases full <;> norm_num
  obtain ⟨x,y,z⟩ := gains full
  rw [growingWork,finite full _ (by intro k h; simp [rowWork,h])]
  simp only [rowWork_neg,gain_neg,horiz,a,b,c,x,y,z,ite_self]
  cases full <;> norm_num

theorem rising : HasDerivWithinAt (fun t => slopeSize (PeriodicIVP.flow.value (u full) t))
    (if full then 352 else 108) (Set.Ici 0) 0 := by
  apply (slope_rate (u full) ⟨le_rfl,PeriodicIVP.flow.positive _⟩).congr_deriv
  rw [PeriodicIVP.flow.initial,← (gain_sum (u full)).tsum_eq,
    finite full _ (by intro k h; simp [gain,rowWork,h])]
  obtain ⟨a,b,c⟩ := gains full
  simp only [gain_neg,MildState.length_neg,a,b,c]
  cases full <;>
    norm_num [u,Launch.gain_H,V_sq,H_sq,launch,wind,Complex.sq_norm,Complex.normSq_apply]

private theorem classify (p : Lattice) :
    (0 < gain (u true) p → p = V 2 ∨ p = -V 2) ∧
    (rowWork (u true) p < 0 → p = V 0 ∨ p = -V 0) := by
  by_cases hp : p ∈ keys
  · simp only [keys,mem_insert,mem_singleton] at hp
    obtain ⟨a,b,c⟩ := work true
    obtain ⟨x,y,z⟩ := gains true
    have zero (m : ℤ) : rowWork (u true) (H m) = 0 := (launch true).work_H m
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [gain_neg,rowWork_neg,zero,a,b,c,x,y,z] <;>
      norm_num [u,Launch.gain_H,launch,wind,Complex.sq_norm,Complex.normSq_apply]
  simp [gain,rowWork,outside true p hp]

/-- At equality a growing observer can have no donor among its helpers. -/
theorem no_direct (q : Lattice) (growth : 0 < gain (u true) q) (k : Lattice)
    (donor : rowWork (u true) k < 0) : effect (u true) k (u true).val q = 0 := by
  let v := u true
  have eq : (Rows.pair (-V 0)) = Rows.pair (V 0) := by
    simp only [Rows.pair,neg_neg,pair_comm]
  have pos := (readings true).2
  rw [effect_presence] at pos
  have neg : -outsideReceipt (Rows.pair (V 0)) v (-V 2) = 0 := by
    rw [outsideReceipt,if_neg (by decide),rowWork_neg,rowWork_neg]
    rw [outsideReceipt,if_neg (by decide)] at pos
    exact pos
  rw [effect_presence]
  rcases (classify k).2 donor with rfl|rfl
  · rcases (classify q).1 growth with rfl|rfl
    · exact pos
    · exact neg
  rw [eq]
  rcases (classify q).1 growth with rfl|rfl
  · exact pos
  · exact neg

theorem equality : uncoveredTotal (u true) = 256 ∧ compensation (u true) = 256 := by
  have h := cost_of_no_direct (u := u true) (fun q g k d => (no_direct q g k d).le)
  obtain ⟨a,b,c⟩ := totals true
  have cap := compensation_le_overlap (u true)
  rw [a,b,if_pos rfl] at cap
  constructor <;> linarith only [h,cap,c,uncovered_total_le (u true)]

theorem vacant :
    let a := u true
    let v := omitRows (Rows.pair (V 0)) a
    a.val (V (-1)) = 0 ∧ bilinear a.val a.val (V (-1)) = Z (-32*Complex.I) ∧
      bilinear v.val v.val (V (-1)) = 0 := by
  simp only [u,← Launch.masked,Launch.row,Launch.load_eq,Launch.load_without]
  norm_num [Launch.load,launch,Launch.term,cargo,wind]
  congr 1
  ring

theorem rates :
    let v := PeriodicIVP.flow.value (u true)
    HasDerivWithinAt (fun t => gain (v t) (V (-1))) 1024 (Set.Ici 0) 0 ∧
    HasDerivWithinAt (fun t => effect (v t) (V 0) (v t).val (V (-1))) 1024 (Set.Ici 0) 0 := by
  obtain ⟨empty,initial,erased⟩ := vacant
  have g := empty_gain_rate empty
  have d := empty_effect_rate (k := V 0) empty (by decide)
  norm_num [initial,erased,Z_norm] at g d
  exact ⟨g,d⟩

/-- The absence of direct help cannot last even for a short time. The destination
here is outside the support of both launches. -/
theorem immediately :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ (flowPrefix (u true)).attained ∧
      let v := PeriodicIVP.flow.value (u true) t
      0 < gain v (V (-1)) ∧ rowWork v (V 0) < 0 ∧
        0 < effect v (V 0) v.val (V (-1)) := by
  obtain ⟨empty,initial,erased⟩ := vacant
  apply direct_after_erasure empty (by decide)
  · norm_num [(work true).1]
  · dsimp only
    rw [initial,erased,norm_zero,norm_pos_iff]
    intro h
    have z := Z_norm (-32*Complex.I)
    rw [h] at z
    norm_num at z

end
end APulso.Interference.Relay
