import Water.Stress

/-! One normal sweep into a resting cell. The neighbour's two
layer velocities are signed inward. The test stops before the
transverse sweep and mixing. -/

namespace Water.Face
open Set
noncomputable section

/-- Gravity, central depth, neighbouring depth and two layer velocities. -/
def normal (g d h u v : ℝ) : ℝ :=
  let m := h * middle u v
  let s := h * middle u (-v)
  let speed := max (Real.sqrt (g*d)) (|m/h| + |s/h| + Real.sqrt (g*h))
  let p := amplitudes (m/h) (s/h)
  (h * Stress.meanSquare p.1 p.2 + g*(d^2 + h^2)/2 + speed*m)/2

theorem layer_speed (u v : ℝ) : |middle u v| + |middle u (-v)| = max |u| |v| := by
  unfold middle
  rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rcases le_total |u| |v| with le|le
  · rw [max_eq_right le]
    rcases le_total 0 v with hv|hv
    · rw [abs_of_nonneg hv] at le ⊢
      rw [abs_of_nonneg (by linarith [(abs_le.mp le).1] : 0 ≤ u+v),
        abs_of_nonpos (by linarith [(abs_le.mp le).2] : u + -v ≤ 0)]
      ring
    rw [abs_of_nonpos hv] at le ⊢
    rw [abs_of_nonpos (by linarith [(abs_le.mp le).2] : u+v ≤ 0),
      abs_of_nonneg (by linarith [(abs_le.mp le).1] : 0 ≤ u + -v)]
    ring
  rw [max_eq_left le]
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu] at le ⊢
    rw [abs_of_nonneg (by linarith [(abs_le.mp le).1] : 0 ≤ u+v),
      abs_of_nonneg (by linarith [(abs_le.mp le).2] : 0 ≤ u + -v)]
    ring
  rw [abs_of_nonpos hu] at le ⊢
  rw [abs_of_nonpos (by linarith [(abs_le.mp le).2] : u+v ≤ 0),
    abs_of_nonpos (by linarith [(abs_le.mp le).1] : u + -v ≤ 0)]
  ring

/-- Both the fitted stress and the momentum jump use the layer signs. -/
def candidate (g d h u v : ℝ) :=
  let speed := max (Real.sqrt (g*d)) (max |u| |v| + Real.sqrt (g*h))
  let p := amplitudes (middle u v) (middle u (-v))
  (h * Stress.meanSquare p.1 p.2 + g*(d^2+h^2)/2 + speed*(h*middle u v))/2

theorem normal_eq (g d : ℝ) {h : ℝ} (pos : 0 < h) (u v : ℝ) :
    normal g d h u v = candidate g d h u v := by
  simp only [normal,candidate,mul_div_cancel_left₀ _ pos.ne',layer_speed]

def choices (g d h a b : ℝ) : Set ℝ :=
  {candidate g d h a b, candidate g d h a (-b),
    candidate g d h (-a) b, candidate g d h (-a) (-b)}

theorem complete (g d : ℝ) {h a b : ℝ} (pos : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    x ∈ choices g d h a b ↔ ∃ u v, |u| = a ∧ |v| = b ∧ normal g d h u v = x := by
  simp only [choices,mem_insert_iff,mem_singleton_iff,normal_eq g d pos]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨a,b,abs_of_nonneg ha,abs_of_nonneg hb,rfl⟩
    · exact ⟨a,-b,abs_of_nonneg ha,by simpa using abs_of_nonneg hb,rfl⟩
    · exact ⟨-a,b,by simpa using abs_of_nonneg ha,abs_of_nonneg hb,rfl⟩
    exact ⟨-a,-b,by simpa using abs_of_nonneg ha,by simpa using abs_of_nonneg hb,rfl⟩
  rintro ⟨u,v,rfl,rfl,rfl⟩
  rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv <;>
    simp [abs_of_nonneg,abs_of_nonpos,hu,hv]

theorem still_iff (A B : Set ℝ) {r : ℝ} (hr : 0 < r) :
    (∃ x ∈ A, ∃ y ∈ B, r*(x-y) = 0) ↔ (A ∩ B).Nonempty := by
  simp only [mul_eq_zero,hr.ne',false_or,sub_eq_zero]
  exact ⟨fun ⟨x,hx,y,hy,e⟩ => ⟨x,hx,e.symm ▸ hy⟩,fun ⟨x,hx,hy⟩ => ⟨x,hx,x,hy,rfl⟩⟩

end
end Water.Face

namespace Water.Sweep

/-- The pool's fitted normal flux into a resting receiver. -/
theorem into_rest (g d h u v : ℝ) :
    let m := h * middle u v
    let s := h * middle u (-v)
    let a := max (Real.sqrt (g*d)) (speed abs Real.sqrt g h (m/h) (s/h))
    let p := amplitudes (m/h) (s/h)
    normal g a h d m 0 (h * Stress.meanSquare p.1 p.2) 0 = Face.normal g d h u v := by
  simp only [Face.normal,normal,speed]
  ring

end Water.Sweep
