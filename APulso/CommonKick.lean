import APulso.OuterPair

namespace APulso.Interference.Cosine.Profile.Products
open ThreeRows
noncomputable section
variable {m : ℕ} {w d : LaunchData m}

theorem commonKick_iff (w u v : LaunchData m) :
    gram (u+w) - gram (v+w) = gram u - gram v ↔ cross w (u-v) = 0 := by
  rw [map_sub, sub_eq_zero]
  have add (x : LaunchData m) : gram (x+w) = gram x + gram w + cross w x := by
    funext i j
    simp [gram,cross,bracket,Complex.mul_re]
    ring
  rw [add, add v]
  constructor
  · intro h
    apply sub_eq_zero.mp
    calc
      cross w u - cross w v = (gram u + gram w + cross w u - (gram v + gram w + cross w v)) - (gram u - gram v) := by abel
      _ = 0 := sub_eq_zero.mpr h
  · intro h
    rw [h]
    abel

def kickTurn (w : LaunchData m) (t : ℝ) : LaunchData m := fun j => t * Complex.I * w j

theorem perp_multiple {x y : ℂ} (hx : x ≠ 0) (h : bracket x y = 0) :
    ∃ t : ℝ, y = t * Complex.I * x := by
  simp [bracket,Complex.mul_re] at h
  by_cases a : x.re = 0
  · have b : x.im ≠ 0 := fun b => hx (Complex.ext a b)
    refine ⟨-y.re / x.im, ?_⟩
    simp [a] at h
    apply Complex.ext <;> simp [a,h.resolve_left b, b]
  · refine ⟨y.im / x.re, ?_⟩
    apply Complex.ext <;> simp <;> field_simp; linarith

theorem cross_iff_residual (hw : w (front 0) ≠ 0) :
    cross w d = 0 ↔ ∃ t : ℝ, ∃ e : LaunchData m,
      d = e + kickTurn w t ∧ e (front 0) = 0 ∧
      (∀ j, bracket (w (front 0)) (e j) = 0) ∧
      (∀ i j, bracket (w (front i)) (e j) = 0 ∧ bracket (e (front i)) (w j) = 0) := by
  have rot (t : ℝ) : cross w (kickTurn w t) = 0 := by
    funext i j
    simp [cross,kickTurn,bracket,Complex.mul_re,Complex.mul_im]
    ring
  constructor
  · intro h
    have z := congrFun (congrFun h 0) (front 0)
    simp [cross,bracket,Complex.mul_re] at z
    obtain ⟨t,ht⟩ := perp_multiple (y := d (front 0)) hw (by simp [bracket,Complex.mul_re]; linarith)
    let e := d - kickTurn w t
    have he : cross w e = 0 := by simp [e,rot,h]
    have zero : e (front 0) = 0 := by simp [e,kickTurn,ht]
    have orth (j) : bracket (w (front 0)) (e j) = 0 := by
      simpa [cross,zero,bracket] using congrFun (congrFun he 0) j
    refine ⟨t,e,(sub_add_cancel _ _).symm,zero,orth,?_⟩
    intro i j
    obtain ⟨a,ha⟩ := perp_multiple hw (orth (front i))
    obtain ⟨b,hb⟩ := perp_multiple hw (orth j)
    have diag := congrFun (congrFun he i) (front i)
    have pair := congrFun (congrFun he i) j
    change bracket _ _ + bracket _ _ = 0 at diag pair
    by_cases az : a = 0
    · simp [ha,az,bracket] at pair ⊢
      exact pair
    have p : bracket (w (front i)) (e j) = 0 := by
      rw [ha] at diag
      rw [hb]
      simp [bracket,Complex.mul_re,Complex.mul_im] at diag ⊢
      apply mul_left_cancel₀ az
      linear_combination b / 2 * diag
    exact ⟨p,by linarith⟩
  · rintro ⟨t,e,rfl,_,_,h⟩
    rw [map_add,rot,add_zero]
    funext i j
    change bracket _ _ + bracket _ _ = 0
    rw [(h i j).1,(h i j).2,add_zero]

theorem cross_iff_turn (hw : w (front 0) ≠ 0) (i : Fin (m+1))
    (hi : bracket (w (front i)) (Complex.I * w (front 0)) ≠ 0) :
    cross w d = 0 ↔ ∃ t, d = kickTurn w t := by
  rw [cross_iff_residual hw]
  constructor
  · rintro ⟨t,e,rfl,_,orth,h⟩
    have zero : e = 0 := by
      funext j
      obtain ⟨a,ha⟩ := perp_multiple hw (orth j)
      have p := (h i j).1
      rw [ha] at p
      have z : a * bracket (w (front i)) (Complex.I * w (front 0)) = 0 := by
        simp [-mul_eq_zero,bracket,Complex.mul_re,Complex.mul_im] at p ⊢
        linear_combination p
      simp [ha,(mul_eq_zero.mp z).resolve_right hi]
    exact ⟨t,by rw [zero,zero_add]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,0,by simp [bracket]⟩

end
end APulso.Interference.Cosine.Profile.Products
