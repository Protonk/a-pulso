import Water

/-! The exchange before contact in waterworks/contest.ml. Work in one
half at a time, with equal slab masses. Keep both velocity components
together. The dye and the depth stay in place. -/

namespace Water.Exchange
noncomputable section

abbrev Velocity := ℝ × ℝ

def total (f : Velocity → ℝ) (vs : List Velocity) :=
  vs.foldl (fun s v => s + f v) 0

/-- Take f to be either component, either square, or the product uv.
Only the first two additions of the half are involved. -/
theorem swap (f : Velocity → ℝ) (a b : Velocity) (vs : List Velocity) :
    total f (a :: b :: vs) = total f (b :: a :: vs) := by
  simp only [total, List.foldl_cons, zero_add]
  rw [add_comm (f a) (f b)]

/-- Kinetic energy in units of one slab's mass after adding d to
every velocity in the half. -/
def energy (d : Velocity) := total (fun v => ((v.1 + d.1)^2 + (v.2 + d.2)^2)/2)

def work (d : Velocity) (vs : List Velocity) := energy d vs - energy 0 vs

/-- For the same contact increment, the exchanged half ends with the
same energy and receives the same signed work in real arithmetic. -/
theorem contact (d a b : Velocity) (vs : List Velocity) :
    energy d (a :: b :: vs) = energy d (b :: a :: vs) ∧
    work d (a :: b :: vs) = work d (b :: a :: vs) := by
  have same (e : Velocity) : energy e (a :: b :: vs) = energy e (b :: a :: vs) :=
    swap _ a b vs
  exact ⟨same d, congrArg₂ (· - ·) (same d) (same 0)⟩

end
end Water.Exchange
