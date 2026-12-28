import Water.Station

/-! A resting cell, one active face in the last sweep, and no spill.
The two transverse momenta are read after exchange and mixing.
The experiment checks the face data separately. -/

namespace Water.Arrival
noncomputable section

/-- A finite coast cannot erase the pair of moments. -/
theorem step_injective {t : ℝ} (ht : 0 ≤ t) : Function.Injective (step t) := by
  rintro ⟨m,s⟩ ⟨M,S⟩
  obtain ⟨a,b,p⟩ := spans m s
  obtain ⟨c,d,q⟩ := spans M S
  rw [← p, ← q, (column a b t ht).2.2, (column c d t ht).2.2]
  intro same
  have h := congrArg (fun x : ℝ × ℝ => amplitudes x.1 x.2) same
  simp only [Station.decode, Prod.mk.injEq] at h
  rw [mul_right_cancel₀ (Real.exp_ne_zero _) h.1, mul_right_cancel₀ (Real.exp_ne_zero _) h.2]

/-- The two net transverse momentum fluxes are u and v. The cell
starts with zero transverse motion. h is the depth after transport,
e the upper depth minus the lower depth and r the time step divided
by the mesh spacing. -/
def finish (t h r e u v : ℝ) : ℝ × ℝ :=
  let m := r * (u+v)
  let s := r * (u-v)
  step t (m, exchange abs h m s e)

theorem finish_zero_iff {t h r : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (hr : 0 < r)
    (e u v : ℝ) : finish t h r e u v = (0,0) ↔ u = 0 ∧ v = 0 := by
  have zero : step t (0,0) = (0,0) := by simp [step, meanStep, shearStep]
  unfold finish
  rw [← zero, (step_injective ht).eq_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨m,s⟩
    rw [m] at s
    have den : h + |e| ≠ 0 := by positivity
    simp [exchange, den, hh.ne', hr.ne'] at s
    have sum := (mul_eq_zero.mp m).resolve_left hr.ne'
    constructor <;> linarith
  rintro ⟨rfl,rfl⟩
  simp [exchange]

/-- Twice the layer's volume flux is q, signed inward. Outgoing water
takes its transverse velocity from the still cell. -/
def incoming (q velocity : ℝ) : ℝ :=
  if 0 < q then q * velocity / 2 else 0

theorem incoming_zero_iff (q v : ℝ) : incoming q v = 0 ↔ q ≤ 0 ∨ v = 0 := by
  by_cases h : 0 < q
  · simp [incoming, h, h.ne', not_le.mpr h]
  simp [incoming, h, le_of_not_gt h]

/-- On the active face f is the inward volume flux and c its layer
contrast. If both neighbouring layers move transversely, the cell
stays transversely still exactly when neither layer flows in. -/
theorem one_face_iff {t h r u v : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (hr : 0 < r)
    (hu : u ≠ 0) (hv : v ≠ 0) (f c : ℝ) :
    finish t h r (r*c) (incoming (f+c) u) (incoming (f-c) v) = (0,0) ↔
      f + |c| ≤ 0 := by
  rw [finish_zero_iff ht hh hr, incoming_zero_iff, incoming_zero_iff]
  simp only [hu, hv, or_false]
  rw [abs_eq_max_neg, add_max, max_le_iff, sub_eq_add_neg]

end
end Water.Arrival
