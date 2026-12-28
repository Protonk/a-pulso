import APulso.HelpPath

/-! Recompute the erasure gap along the intact motion, including
after the vertical profile has spread beyond its initial support. -/

namespace APulso.Interference.Cosine
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Brocot APulso.Slice Set Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {u : State} {t : ℝ}

theorem InWind.erase (h : InWind u t) :
    InWind (omitRows (Rows.pair (V (-1))) u) t := by
  have e (k : Lattice) (hk : k ∈ (Rows.pair (V (-1))).keys) :
      k.2.2 = 0 ∧ (stream t).val k = 0 := by
    simp only [Rows.pair,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> simp [stream_at,V,H]
  constructor
  · intro k hk
    rw [Pi.sub_apply,omitRows_apply,if_neg (fun a => hk (e k a).1)]
    exact h.plane k hk
  · intro k
    rw [Pi.sub_apply,omitRows_apply]
    split
    · simp [(e k ‹_›).2]
    exact h.first k
  · intro k
    rw [Pi.sub_apply,omitRows_apply]
    split
    · simp [(e k ‹_›).2]
    exact h.second k

theorem InWind.input (h : InWind u t) :
    inputAt u (V 0) = Z (factor 1 1 2 t * (u.val (V (-1)) 2 + u.val (V 1) 2)) := by
  have away (p) (hp : p ∉ ({V (-1),V 1} : Finset Lattice)) :
      incoming u (V 0) p = 0 := by
    rw [incoming,advectTerm,sub_sub_cancel]
    by_cases z : p.2.2 = 0
    · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp
      have a : V 0 - p ≠ H 1 := fun e => hp.1 (by rw [← sub_sub_cancel (V 0) p,e]; rfl)
      have b : V 0 - p ≠ -H 1 := fun e => hp.2 (by rw [← sub_sub_cancel (V 0) p,e]; rfl)
      obtain ⟨x,y⟩ := h.components (V 0 - p)
      have d : inner ℂ (freq p) (u.val (V 0 - p)) = 0 := by
        simp [freq,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,
          Matrix.cons_val_two,x,y,z,a,b]
      simp [d,projection]
    · have off := h.plane p z
      simp only [Pi.sub_apply,sub_eq_zero] at off
      rw [off,stream,breeze,wind_plane one_pos _ p z]
      simp [projection]
  have adj (j : ℤ) (hj : j = -1 ∨ j = 1) :
      incoming u (V 0) (V j) = Z (factor 1 1 2 t * u.val (V j) 2) := by
    rw [incoming,advectTerm,sub_sub_cancel]
    obtain ⟨x,y⟩ := h.components (V 0 - V j)
    rw [if_pos (by rcases hj with rfl|rfl <;> decide)] at x
    have dot : inner ℂ (freq (V j)) (u.val (V 0 - V j)) = (Real.exp (-t) : ℂ) := by
      simp only [PiLp.inner_apply,Fin.sum_univ_three,x,y]
      simp [freq,V,Matrix.cons_val_two]
    rw [dot,h.vertical j]
    ext i
    fin_cases i <;> norm_num [factor,projection,Z,V,freq,PiLp.inner_apply,Fin.sum_univ_three,
      Matrix.cons_val_two,smul_eq_mul]
    ring
  rw [inputAt,← (incoming_sum ..).tsum_eq,tsum_eq_sum away,Finset.sum_pair (by decide),
    adj _ (.inl rfl),adj _ (.inr rfl),mul_add]
  ext i
  fin_cases i <;> simp [Z,Matrix.cons_val_two]

theorem InWind.gap (h : InWind u t) :
    erasureGap u (V (-1)) (V 0) =
      ‖factor 1 1 2 t * (u.val (V (-1)) 2 + u.val (V 1) 2)‖^2 -
      ‖factor 1 1 2 t * u.val (V 1) 2‖^2 := by
  rw [erasureGap,h.input,h.erase.input,Z_norm,Z_norm,omitRows_apply,omitRows_apply]
  simp [Rows.pair,V]

end
end APulso.Interference.Cosine
