import APulso.ShearWork
import APulso.SliceCoast

/-! At the centre of a vertical chain the only possible direct donors
are the two adjacent vertical pairs. This holds at later times, even
when the solution has infinitely many occupied rows. -/

namespace APulso.Interference.Cosine
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Brocot
open scoped InnerProductSpace
noncomputable section

def stream (t : ℝ) := Slice.breeze (N := 1) one_pos 2 t

def InWind (u : State) (t : ℝ) := Vertical (u.val - (stream t).val)

def contact (u : State) (t : ℝ) (j : ℤ) :=
  (star (u.val (V 0) 2) * (Slice.factor 1 1 2 t * u.val (V j) 2)).re

variable {u : State} {t : ℝ}

theorem stream_at (t : ℝ) (k : Lattice) :
    (stream t).val k = if k = H 1 ∨ k = -H 1 then X (Real.exp (-t)) else 0 := by
  have r : (Slice.horizontal (N := 1) one_pos).k = H 1 := by simp [Slice.horizontal,H]
  simp only [stream,Slice.breeze,Slice.wind,Wave.cosine,Wave.harmonic,Wave.rows,r]
  split_ifs <;> try tauto
  all_goals ext i; fin_cases i <;>
    norm_num [Slice.horizontal,X,Matrix.cons_val_two,← Complex.exp_conj]

theorem InWind.components (h : InWind u t) (k : Lattice) :
    u.val k 0 = (if k = H 1 ∨ k = -H 1 then (Real.exp (-t) : ℂ) else 0) ∧ u.val k 1 = 0 := by
  have a := h.first k
  have b := h.second k
  simp only [Pi.sub_apply,PiLp.sub_apply,stream_at,sub_eq_zero] at a b
  rw [a,b]
  split <;> simp [X]

theorem InWind.vertical (h : InWind u t) (j : ℤ) : u.val (V j) = Z (u.val (V j) 2) := by
  obtain ⟨x,y⟩ := h.components (V j)
  rw [if_neg (by simp [V,H])] at x
  ext i
  fin_cases i <;> simp [Z,x,y,Matrix.cons_val_two]

private theorem off (h : InWind u t) (q p : Lattice)
    (away : p.1 = 0 ∨ (q-p ≠ H 1 ∧ q-p ≠ -H 1)) : orderedWork u q p = 0 := by
  rw [orderedWork_eq]
  by_cases hp : p.2.2 = 0
  · have dot : inner ℂ (freq p) (u.val (q-p)) = 0 := by
      obtain ⟨x,y⟩ := h.components (q-p)
      rcases away with l|⟨l,r⟩ <;> simp_all [freq,PiLp.inner_apply,Fin.sum_univ_three,
        RCLike.inner_apply,Matrix.cons_val_two]
    simp [Sobolev.work,dot]
  · have z := h.plane p hp
    simp only [Pi.sub_apply,sub_eq_zero] at z
    rw [z,stream,Slice.breeze,Slice.wind_plane one_pos _ p hp]
    simp [Sobolev.work]

theorem InWind.wind_work (h : InWind u t) : rowWork u (H 1) = 0 := by
  rw [← (orderedWork_sum u (H 1)).tsum_eq]
  have z (p : Lattice) : orderedWork u (H 1) p = 0 := by
    apply off h
    by_cases a : p.1 = 0
    · exact .inl a
    right
    constructor <;> intro e <;> have := congrArg Prod.fst e <;> simp [H,a] at this
  simp [z]

theorem InWind.away (h : InWind u t) (p : Lattice) (l : p ≠ V (-1)) (r : p ≠ V 1) :
    orderedWork u (V 0) p = 0 := by
  apply off h
  right
  constructor
  · intro e
    exact l (by rw [← sub_sub_cancel (V 0) p,e]; rfl)
  · intro e
    exact r (by rw [← sub_sub_cancel (V 0) p,e]; rfl)

theorem InWind.neighbour (h : InWind u t) (n j : ℤ) (hj : j = n-1 ∨ j = n+1) :
    orderedWork u (V n) (V j) =
      (star (u.val (V n) 2) * (Slice.factor 1 1 2 t * u.val (V j) 2)).re := by
  have dot : inner ℂ (freq (V j)) (u.val (V n - V j)) = (Real.exp (-t) : ℂ) := by
    obtain ⟨x,y⟩ := h.components (V n - V j)
    have e : V n - V j = H 1 ∨ V n - V j = -H 1 := by
      rcases hj with rfl|rfl <;> simp [V,H]
    rw [if_pos e] at x
    simp only [PiLp.inner_apply,Fin.sum_univ_three,x,y]
    simp [freq,V,Matrix.cons_val_two]
  rw [orderedWork_eq,Sobolev.work,dot,h.vertical n,h.vertical j,Z_inner]
  norm_num [Slice.factor,Z,Matrix.cons_val_two]
  ring

theorem InWind.adjacent (h : InWind u t) (j : ℤ) (hj : j = -1 ∨ j = 1) :
    orderedWork u (V 0) (V j) = contact u t j :=
  h.neighbour 0 j (by simpa)

theorem InWind.work_at (h : InWind u t) (n : ℤ) :
    rowWork u (V n) =
      (star (u.val (V n) 2) * (Slice.factor 1 1 2 t *
        (u.val (V (n-1)) 2 + u.val (V (n+1)) 2))).re := by
  have away (p) (hp : p ∉ ({V (n-1),V (n+1)} : Finset Lattice)) :
      orderedWork u (V n) p = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp
    apply off h
    right
    constructor
    · intro e
      apply hp.1
      rw [← sub_sub_cancel (V n) p,e]
      rfl
    · intro e
      apply hp.2
      rw [← sub_sub_cancel (V n) p,e]
      simp [V,H]
  rw [← (orderedWork_sum u (V n)).tsum_eq,tsum_eq_sum away,
    Finset.sum_pair (by simp [V]; omega),h.neighbour _ _ (.inl rfl),h.neighbour _ _ (.inr rfl),
    mul_add,mul_add,Complex.add_re]

theorem InWind.centre_gain (h : InWind u t) :
    gain u (V 0) = contact u t (-1) + contact u t 1 - ‖u.val (V 0) 2‖ ^ 2 := by
  have away (p) (hp : p ∉ ({V (-1),V 1} : Finset Lattice)) :
      orderedWork u (V 0) p = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp
    exact h.away _ hp.1 hp.2
  rw [gain,← (orderedWork_sum u (V 0)).tsum_eq,tsum_eq_sum away,Finset.sum_pair (by decide),
    h.adjacent _ (.inl rfl),h.adjacent _ (.inr rfl),V_sq,h.vertical 0,Z_norm]
  norm_num [Z,Matrix.cons_val_two]

private theorem presence (u : State) (k : Lattice) :
    effect u k u.val (V 0) =
    orderedWork u (V 0) (V 0-k) + orderedWork u (V 0) (V 0+k) +
    (orderedWork u (V 0) k + orderedWork u (V 0) (-k)) :=
  (presence_terms ..).symm

theorem InWind.left (h : InWind u t) :
    effect u (V (-1)) u.val (V 0) = contact u t (-1) := by
  rw [presence,h.away _ (by decide) (by decide),h.away _ (by decide) (by decide),
      h.adjacent _ (.inl rfl),h.away _ (by decide) (by decide)]
  ring

/-- A test of existence at this particular recipient, including every
possible donor, with no support restriction on the vertical component. -/
theorem InWind.only_left (h : InWind u t) (l : rowWork u (V (-1)) < 0)
    (r : 0 ≤ rowWork u (V 1)) :
    (∃ k, rowWork u k < 0 ∧ 0 < effect u k u.val (V 0)) ↔ 0 < contact u t (-1) := by
  refine ⟨?_,fun p => ⟨V (-1),l,h.left.symm ▸ p⟩⟩
  rintro ⟨k,d,p⟩
  have n : rowWork u (-k) < 0 := (rowWork_neg ..).trans_lt d
  have wind (j) (hj : rowWork u j < 0) : j ≠ H 1 ∧ j ≠ -H 1 := by
    constructor <;> intro e <;> subst j <;> simp [rowWork_neg,h.wind_work] at hj
  have a (j) (hj : rowWork u j < 0) : orderedWork u (V 0) (V 0-j) = 0 := by
    apply off h
    rw [sub_sub_cancel]
    exact .inr (wind j hj)
  have b (j) (hj : rowWork u j < 0) (ne : j ≠ V (-1)) : orderedWork u (V 0) j = 0 :=
    h.away j ne (fun e => (not_lt.mpr r) (e ▸ hj))
  rw [presence,a k d,← sub_neg_eq_add (V 0) k,a (-k) n,zero_add,zero_add] at p
  by_cases x : k = V (-1)
  · subst k
    rwa [h.adjacent _ (.inl rfl),b _ n (by decide),add_zero] at p
  rw [b k d x,zero_add] at p
  by_cases y : -k = V (-1)
  · rwa [y,h.adjacent _ (.inl rfl)] at p
  exact False.elim ((b _ n y).not_gt p)

end
end APulso.Interference.Cosine
