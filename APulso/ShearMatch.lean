import APulso.ShearEffect

/-! Two global launches. Every row agrees in squared amplitude and
gain after any common deletion. In the unedited launches even the
squared nonlinear inputs agree, including at the empty rows. -/

namespace APulso.Interference
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Brocot Finset
open scoped InnerProductSpace
noncomputable section

def shear (s : Bool) (m : ℤ) : ℂ :=
  if m = 1 ∨ m = 2 then 10 + 10 * Complex.I else
  if m = -1 ∨ m = -2 then 10 - 10 * Complex.I else
  if m = 3 ∨ m = 4 then 10 + (if s then 20 else -20) * Complex.I else
  if m = -3 ∨ m = -4 then 10 - (if s then 20 else -20) * Complex.I else 0

def vertical (n : ℤ) : ℂ :=
  if n = -2 ∨ n = -1 then 100 else
  if n = 0 then -100 else
  if n = 1 then 100 * Complex.I else 0

def launch (s : Bool) : Launch where
  A := {-4,-3,-2,-1,1,2,3,4}
  C := {-2,-1,0,1}
  a := shear s
  c := vertical
  a0 := by norm_num [shear]
  real m := by
    simp only [shear,neg_eq_iff_eq_neg,neg_neg]
    split_ifs <;> try omega
    all_goals cases s <;> simp [sub_eq_add_neg]
  shear m hm := by
    simp only [mem_insert,mem_singleton,not_or] at hm
    unfold shear
    split_ifs <;> first | rfl | omega
  vertical n hn := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    unfold vertical
    split_ifs <;> first | rfl | omega

private theorem same_shear (m : ℤ) : ‖shear false m‖ ^ 2 = ‖shear true m‖ ^ 2 := by
  unfold shear
  split_ifs <;> norm_num [Complex.sq_norm,Complex.normSq_apply]

private theorem same_term (n j : ℤ) :
    (star (vertical n) * (launch false).term n j).re =
    (star (vertical n) * (launch true).term n j).re := by
  by_cases hn : n ∈ (launch false).C
  · by_cases hj : j ∈ (launch false).C
    · simp only [launch,mem_insert,mem_singleton] at hn hj
      rcases hn with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
        norm_num [Launch.term,launch,shear,vertical,Complex.mul_re,Complex.mul_im]
    · have z : vertical j = 0 := (launch false).vertical _ hj
      simp [Launch.term,launch,z]
  · have z : vertical n = 0 := (launch false).vertical _ hn
    simp [z]

private theorem masked_term (S : Rows) (s : Bool) (n j : ℤ) :
    let b := (launch s).mask S
    (star (b.c n) * b.term n j).re =
      if V n ∈ S.keys ∨ H (n-j) ∈ S.keys ∨ V j ∈ S.keys then 0 else
      (star (vertical n) * (launch s).term n j).re := by
  dsimp only [Launch.mask,Launch.term,launch]
  split_ifs <;> simp_all

theorem same_masked_gain (S : Rows) (p : Lattice) :
    gain (omitRows S (launch false).state) p = gain (omitRows S (launch true).state) p := by
  rw [← Launch.masked,← Launch.masked]
  have sameV (n : ℤ) : gain ((launch false).mask S).state (V n) =
      gain ((launch true).mask S).state (V n) := by
    have eq (s : Bool) :
        let b := (launch s).mask S
        (star (b.c n) * b.load n).re =
          ∑ j ∈ (launch false).C, (star (b.c n) * b.term n j).re := by
      dsimp only [Launch.load]
      rw [mul_sum,Complex.re_sum]
      rfl
    rw [Launch.gain_V,Launch.gain_V,eq,eq]
    simp_rw [masked_term,same_term]
    rfl
  by_cases h : p = V p.2.1
  · exact h.symm ▸ sameV _
  by_cases g : p = -V (-p.2.1)
  · rw [g,gain_neg,gain_neg,sameV]
  by_cases w : p = H p.2.1
  · rw [w,Launch.gain_H,Launch.gain_H]
    by_cases m : H p.2.1 ∈ S.keys <;> simp [Launch.mask,launch,m,same_shear]
  have zero (s : Bool) : ((launch s).mask S).state.val p = 0 := by
    apply Launch.support
    simp only [mem_union,mem_image]
    rintro ((⟨i,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩)
    · exact w rfl
    · exact h rfl
    · exact g (by simp [V])
  simp [gain,rowWork,zero]

theorem same_power (p : Lattice) :
    ‖(launch false).state.val p‖ ^ 2 = ‖(launch true).state.val p‖ ^ 2 := by
  change ‖(launch false).raw p‖ ^ 2 = ‖(launch true).raw p‖ ^ 2
  simp only [Launch.raw,launch]
  split_ifs <;> simp [X_norm,same_shear]

theorem same_gain (p : Lattice) :
    gain (launch false).state p = gain (launch true).state p := by
  let empty : Rows := ⟨∅,by simp⟩
  have eq (u : State) : omitRows empty u = u := by
    apply Subtype.ext; funext k; simp [omitRows_apply,empty]
  simpa only [eq] using same_masked_gain empty p

theorem expand_load (s : Bool) (n : ℤ) :
    (launch s).load n =
      -Complex.I * (shear s (n+2)*100 + shear s (n+1)*100 -
        shear s n*100 + shear s (n-1)*(100*Complex.I)) := by
  norm_num [Launch.load,Launch.term,launch,vertical]
  ring

private theorem empty_load (s : Bool) (n : ℤ) (h : n < -6 ∨ 5 < n) :
    (launch s).load n = 0 := by
  have off (m : ℤ) (hm : m < -4 ∨ 4 < m) : shear s m = 0 := by
    unfold shear; split_ifs <;> first | rfl | omega
  rw [expand_load,off (n+2) (by omega),off (n+1) (by omega),off n (by omega),
    off (n-1) (by omega)]
  simp

theorem same_load (n : ℤ) : ‖(launch false).load n‖ ^ 2 = ‖(launch true).load n‖ ^ 2 := by
  by_cases h : n < -6 ∨ 5 < n
  · rw [empty_load _ _ h,empty_load _ _ h]
  push Not at h
  obtain ⟨l,r⟩ := h
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  interval_cases n <;> norm_num [expand_load,shear,
    Complex.mul_re,Complex.mul_im]

theorem same_input (p : Lattice) :
    let u := (launch false).state
    let v := (launch true).state
    ‖bilinear u.val u.val p‖ ^ 2 = ‖bilinear v.val v.val p‖ ^ 2 := by
  dsimp only
  by_cases h : p = V p.2.1
  · rw [h,Launch.load_eq,Launch.load_eq,Z_norm,Z_norm,same_load]
  by_cases g : p = -V (-p.2.1)
  · have flip (u : State) (k : Lattice) :
        ‖bilinear u.val u.val (-k)‖ = ‖bilinear u.val u.val k‖ := by
      rw [(nonlinear_legal u).2.1]; simp [conjVec,EuclideanSpace.norm_eq]
    rw [g,flip,flip,Launch.load_eq,Launch.load_eq,Z_norm,Z_norm,same_load]
  rw [Launch.load_off _ _ h g,Launch.load_off _ _ h g]

end
end APulso.Interference
