import APulso.ThreeRows

/-! With four measurements the centre square orders all possible tables.
If the two recipient coordinates lie on a line, they are at the bottom
of this order. The left entry need not lie on the same line. -/

namespace APulso.Interference.Cosine.Profile.ThreeRows
noncomputable section

def area (a b : ℂ) := ‖a‖^2 * ‖b‖^2 - bracket a b ^ 2

theorem area_eq (a b : ℂ) :
    area a b = (a.re*b.im - a.im*b.re)^2 := by
  simp [area,bracket,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
  ring

def Four (a b w x y z : ℂ) := ∀ n ≤ 3, atZero a b w n = atZero x y z n

variable {a b w x y z : ℂ}

theorem four_iff (d : ℝ) (hd : ‖x‖^2 = ‖a‖^2 + d) :
    Four a b w x y z ↔
      bracket x z = bracket a w ∧ bracket y z = bracket b w + d ∧
      bracket x y = bracket a b - 2*d/3 ∧ ‖y‖^2 = ‖b‖^2 + 5*d/9 := by
  obtain ⟨e,f,g,h⟩ := first_four a b w
  obtain ⟨u,v,r,s⟩ := first_four x y z
  constructor
  · intro same
    have h0 := e.symm.trans ((same 0 (by decide)).trans u)
    have h1 := f.symm.trans ((same 1 (by decide)).trans v)
    have h2 := g.symm.trans ((same 2 (by decide)).trans r)
    have h3 := h.symm.trans ((same 3 (by decide)).trans s)
    refine ⟨h0.symm,?_,?_,?_⟩ <;> linarith only [hd,h0,h1,h2,h3]
  rintro ⟨p,q,i,j⟩ n hn
  interval_cases n <;> simp only [e,f,g,h,u,v,r,s,hd,p,q,i,j] <;> ring

private theorem opens {a b : ℂ} {d : ℝ} (hd : 0 < d) :
    0 < (‖a‖^2+d) * (‖b‖^2+5*d/9) - (bracket a b-2*d/3)^2 := by
  have h : 0 ≤ area a b := by rw [area_eq]; exact sq_nonneg _
  have eq :
      (‖a‖^2+d) * (‖b‖^2+5*d/9) - (bracket a b-2*d/3)^2 =
      area a b + d * (‖b + 2/3*a‖^2 + ‖a‖^2/9) + d^2/9 := by
    simp [area,bracket,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  rw [eq]
  positivity

theorem minimum (same : Four a b w x y z) (line : area a b = 0) : ‖a‖^2 ≤ ‖x‖^2 := by
  by_contra! lt
  let d := ‖a‖^2 - ‖x‖^2
  have rev : Four x y z a b w := fun n hn => (same n hn).symm
  obtain ⟨_,_,left,right⟩ := (four_iff d (by dsimp [d]; ring)).mp rev
  have pos := opens (a := x) (b := y) (show 0 < d from sub_pos.mpr lt)
  unfold area at line
  rw [right,left,show ‖a‖^2 = ‖x‖^2 + d by dsimp [d]; ring] at line
  exact pos.ne' line

theorem on_line (same : Four a b w x y z) (p : area a b = 0) (q : area x y = 0) :
    ‖a‖^2 = ‖x‖^2 ∧ bracket a b = bracket x y ∧ bracket a w = bracket x z ∧
      ‖b‖^2 = ‖y‖^2 ∧ bracket b w = bracket y z := by
  have rev : Four x y z a b w := fun n hn => (same n hn).symm
  have eq := le_antisymm (minimum same p) (minimum rev q)
  obtain ⟨e,f,g,h⟩ := (four_iff 0 (by rw [add_zero,eq])).mp same
  exact ⟨eq,by simpa using g.symm,e.symm,by simpa using h.symm,by simpa using f.symm⟩

private theorem fill (A B C U V : ℝ) (ha : 0 < A) (det : 0 < A*C-B^2) :
    ∃ x y z : ℂ, ‖x‖^2 = A ∧ bracket x y = B ∧ ‖y‖^2 = C ∧
      bracket x z = U ∧ bracket y z = V := by
  let r := Real.sqrt A
  let s := B/r
  have hr : r^2 = A := Real.sq_sqrt ha.le
  have nz : r ≠ 0 := (Real.sqrt_pos_of_pos ha).ne'
  have b : r*s = B := mul_div_cancel₀ _ nz
  have pos : 0 < C-s^2 := by
    apply pos_of_mul_pos_right _ ha.le
    rw [← hr,← b] at det
    rw [← hr]
    linarith only [show r^2*(C-s^2) = r^2*C-(r*s)^2 by ring,det]
  let t := Real.sqrt (C-s^2)
  have ht : t^2 = C-s^2 := Real.sq_sqrt pos.le
  have tn : t ≠ 0 := (Real.sqrt_pos_of_pos pos).ne'
  refine ⟨⟨r,0⟩,⟨s,t⟩,⟨U/r,(V-s*(U/r))/t⟩,?_⟩
  simp [Complex.sq_norm,Complex.normSq_apply,bracket,Complex.mul_re,b,
    mul_div_cancel₀ _ nz,mul_div_cancel₀ _ tn]
  constructor <;> nlinarith only [hr,ht]

/-- With no line condition an arbitrarily larger centre square is
consistent with the same four exact readings. -/
theorem larger (a b w : ℂ) {d : ℝ} (hd : 0 < d) :
    ∃ x y z : ℂ, ‖x‖^2 = ‖a‖^2 + d ∧ Four a b w x y z := by
  obtain ⟨x,y,z,e,f,g,h,u⟩ := fill _ _ _ (bracket a w) (bracket b w+d)
    (by positivity) (opens (a := a) (b := b) hd)
  exact ⟨x,y,z,e,(four_iff d e).mpr ⟨h,u,f,g⟩⟩

theorem three_fail : (∀ n ≤ 2, atZero 1 (-2/3) 0 n = atZero 0 1 (-1) n) ∧
    area 1 (-2/3) = 0 ∧ area 0 1 = 0 := by
  obtain ⟨e,f,g,_⟩ := first_four 1 (-2/3) 0
  obtain ⟨u,v,r,_⟩ := first_four 0 1 (-1)
  refine ⟨?_,?_,?_⟩
  · intro n hn
    interval_cases n <;> simp only [e,f,g,u,v,r] <;> norm_num [bracket,Complex.mul_re]
  · norm_num [area_eq]
  norm_num [area_eq]

end
end APulso.Interference.Cosine.Profile.ThreeRows
