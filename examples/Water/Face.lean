import Water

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
  (flux m s (m/h) (s/h) + g*(d^2 + h^2)/2 + speed*m)/2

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

/-- Only the last summand needs the signs. -/
def candidate (g d h a b sum : ℝ) :=
  let speed := max (Real.sqrt (g*d)) (max a b + Real.sqrt (g*h))
  (h*(a^2+b^2) + g*(d^2+h^2) + speed*h*sum)/4

theorem normal_eq (g d : ℝ) {h : ℝ} (pos : 0 < h) (u v : ℝ) :
    normal g d h u v = candidate g d h |u| |v| (u+v) := by
  simp only [normal,candidate,flux,mul_div_cancel_left₀ _ pos.ne',layer_speed,sq_abs]
  unfold middle
  ring

def choices (g d h a b : ℝ) : Set ℝ :=
  candidate g d h a b '' {a+b,a-b,-a+b,-a-b}

theorem complete (g d : ℝ) {h a b : ℝ} (pos : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    x ∈ choices g d h a b ↔ ∃ u v, |u| = a ∧ |v| = b ∧ normal g d h u v = x := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    simp only [mem_insert_iff,mem_singleton_iff] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · exact ⟨a,b,by simp [normal_eq g d pos,abs_of_nonneg ha,abs_of_nonneg hb]⟩
    · exact ⟨a,-b,by simp [normal_eq g d pos,abs_of_nonneg ha,abs_of_nonneg hb,sub_eq_add_neg]⟩
    · exact ⟨-a,b,by simp [normal_eq g d pos,abs_of_nonneg ha,abs_of_nonneg hb]⟩
    exact ⟨-a,-b,by simp [normal_eq g d pos,abs_of_nonneg ha,abs_of_nonneg hb,sub_eq_add_neg]⟩
  rintro ⟨u,v,rfl,rfl,rfl⟩
  refine ⟨u+v,?_,(normal_eq g d pos u v).symm⟩
  rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv <;>
    simp [abs_of_nonneg,abs_of_nonpos,hu,hv,sub_eq_add_neg]

theorem still_iff (A B : Set ℝ) {r : ℝ} (hr : 0 < r) :
    (∃ x ∈ A, ∃ y ∈ B, r*(x-y) = 0) ↔ (A ∩ B).Nonempty := by
  simp only [mul_eq_zero,hr.ne',false_or,sub_eq_zero]
  exact ⟨fun ⟨x,hx,y,hy,e⟩ => ⟨x,hx,e.symm ▸ hy⟩,fun ⟨x,hx,hy⟩ => ⟨x,hx,x,hy,rfl⟩⟩

end
end Water.Face
