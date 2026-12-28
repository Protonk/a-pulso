import APulso.VanishingCentre

/-! For launch rows −1, 0 and 1 there is a fixed finite test, even
when the central limit vanishes. The recurrence retains rows outside
the three as soon as they are excited. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure APulso.Brocot Set Filter Topology
open Complex (I)
noncomputable section

namespace ThreeRows
variable (p : Profile)

def triple (a b w : ℂ) : Profile where
  c j := if j = 0 then a else if j = -1 then I*w else if j = 1 then I*(b-w) else 0
  width := 1
  off j hj := by simp [show j ≠ 0 by omega,show j ≠ -1 by omega,show j ≠ 1 by omega]

def bracket (x y : ℂ) := (star x * y).re

def atZero (a b w : ℂ) (n : ℕ) := Contact.order (triple a b w).z n 0

variable (a b w : ℂ)

set_option maxHeartbeats 2000000 in
theorem first_four :
    atZero a b w 0 = bracket a w ∧
    atZero a b w 1 = -‖a‖^2 - 4 * bracket a w + bracket b w ∧
    atZero a b w 2 = 8 * ‖a‖^2 - 3 * bracket a b + 13 * bracket a w - 10 * bracket b w ∧
    atZero a b w 3 =
      -39 * ‖a‖^2 + 44 * bracket a b - 14 * bracket a w - 3 * ‖b‖^2 + 70 * bracket b w := by
  norm_num [atZero,Contact.order,Contact.terms,Contact.layer_step,Contact.layer_zero,
    start,triple,bracket,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

set_option maxHeartbeats 4000000 in
theorem four : atZero a b w 4 =
    64 * ‖a‖^2 - 396 * bracket a b - 288 * bracket a w + 68 * ‖b‖^2 - 360 * bracket b w := by
  norm_num [atZero,Contact.order,Contact.terms,Contact.layer_step,Contact.layer_zero,
    start,triple,bracket,Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Five observations also determine all five real products
appearing in the calculation. They do not fix a common phase. -/
theorem recover {x y z : ℂ} (same : ∀ n ≤ 4, atZero a b w n = atZero x y z n) :
    ‖a‖^2 = ‖x‖^2 ∧ bracket a b = bracket x y ∧ bracket a w = bracket x z ∧
      ‖b‖^2 = ‖y‖^2 ∧ bracket b w = bracket y z := by
  obtain ⟨e,f,g,h⟩ := first_four a b w
  obtain ⟨u,v,r,s⟩ := first_four x y z
  have h0 := e.symm.trans ((same 0 (by decide)).trans u)
  have h1 := f.symm.trans ((same 1 (by decide)).trans v)
  have h2 := g.symm.trans ((same 2 (by decide)).trans r)
  have h3 := h.symm.trans ((same 3 (by decide)).trans s)
  have h4 := (four a b w).symm.trans ((same 4 (by decide)).trans (four x y z))
  refine ⟨?_,?_,h0,?_,?_⟩ <;> linarith only [h0,h1,h2,h3,h4]

theorem identity :
    6648 * atZero a b w 0 + 4780 * atZero a b w 1 + 1276 * atZero a b w 2 +
      150 * atZero a b w 3 + 7 * atZero a b w 4 = 26 * (‖a‖^2 + ‖b‖^2) := by
  obtain ⟨e,f,g,h⟩ := first_four a b w
  rw [e,f,g,h,four]
  ring

theorem positive_order (live : a ≠ 0 ∨ b ≠ 0) : ∃ n ≤ 4, 0 < atZero a b w n := by
  have pos : 0 < ‖a‖^2 + ‖b‖^2 := by
    rcases live with ha|hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hb))
  by_contra! h
  linarith only [identity a b w,pos,h 0 (by decide),h 1 (by decide),h 2 (by decide),
    h 3 (by decide),h 4 (by decide)]

theorem sharp :
    let d := atZero 1 (-2/3+I/3) (3*I)
    d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0 ∧ d 3 = 0 ∧ d 4 = 52/9 := by
  obtain ⟨e,f,g,h⟩ := first_four 1 (-2/3+I/3) (3*I)
  dsimp only
  rw [e,f,g,h,four]
  norm_num [bracket,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]

theorem silent_centre {t : ℝ} (ht : 0 ≤ t) : (triple 0 0 w).z 0 t = 0 := by
  let u := triple 0 0 0
  have eq : triple 0 0 w = u.edit 1 (I*w) := by
    unfold u triple edit
    congr 1
    funext j
    simp
    split_ifs <;> first | omega | ring
  have zero : u.z 0 t = 0 := by
    have e (j) : u.c j = 0 * u.c j + 0 * u.c j := by simp [u,triple]
    simpa using combine_row (p := u) (q := u) (r := u) 0 0 e 0 ht
  rw [eq,← zero]
  simp only [z,trace_eq]
  exact congrArg (fun v => v 2) (u.edit_film 1 (I*w) t ht)

theorem uniform : ∃ n ≤ 4,
    (26/12861) * (‖a‖^2 + ‖b‖^2) ≤ atZero a b w n := by
  by_contra! h
  linarith only [identity a b w,h 0 (by decide),h 1 (by decide),h 2 (by decide),
    h 3 (by decide),h 4 (by decide)]

theorem represent (hp : p.width = 1) :
    p = triple (p.c 0) (-I * (p.c (-1) + p.c 1)) (-I * p.c (-1)) := by
  rcases p with ⟨c,m,off⟩
  change m = 1 at hp
  subst m
  unfold triple
  congr 1
  funext j
  simp only
  split_ifs with h k l
  · rw [h]
  · subst j
    linear_combination c (-1) * Complex.I_sq
  · subst j
    linear_combination c 1 * Complex.I_sq
  exact off _ (by omega)

/-- The first five readings contain a positive one whenever the recipient
is occupied at even a single date. Only the launch support is restricted. -/
theorem detects (hp : p.width = 1) {t : ℝ} (ht : 0 ≤ t) (seen : p.z 0 t ≠ 0) :
    ∃ n ≤ 4, 0 < Contact.order p.z n 0 := by
  rw [represent p hp] at seen ⊢
  apply positive_order
  by_contra! empty
  rw [empty.1,empty.2] at seen
  exact seen (silent_centre _ ht)

end ThreeRows
end
end APulso.Interference.Cosine.Profile
