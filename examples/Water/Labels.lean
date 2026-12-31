import Water.Ordering

/-! Two labels at the centre of the 128-slab example. Use old slab
thicknesses as units, zero at the restored midpoint, positive down.
P and Q mark provisional donors 62 and 63 at unit concentration.
A pair gives amounts in recipients 63 and 64, numbering from zero. -/

namespace Water.Labels
open Basin Water.Ordering
noncomputable section

def H (r : ℝ) := 1 + r
def gap (r : ℝ) := (123*r - 4)/4

def amounts (h a b : ℝ) := (overlap a b (-h) 0, overlap a b 0 h)

/-- Q ends at the old upper half's excess. P ends where Q begins. -/
def edge (swap : Bool) (r : ℝ) := excess (deep swap) r - depth r (5/4)
def P (swap : Bool) (r : ℝ) :=
  amounts (H r) (edge swap r - depth r (second swap)) (edge swap r)
def Q (swap : Bool) (r : ℝ) :=
  amounts (H r) (edge swap r) (excess (deep swap) r)

theorem interface (swap : Bool) (r : ℝ) : edge swap r = gap r := by
  rw [edge, (deep_sizes swap r).2, depth, gap]
  ring

theorem ruler {q : ℝ} (hq : 0 < q) (k : ℝ) :
    4*q*gap (k/q) = 123*k - 4*q := by
  unfold gap
  field_simp

private theorem cover {h a x b : ℝ} (ha : a ≤ -h) (hb : h ≤ b)
    (lo : -h ≤ x) (hi : x ≤ h) :
    amounts h a x = (h - max 0 (-x), max 0 x) ∧
    amounts h x b = (max 0 (-x), h - max 0 x) := by
  have hh : 0 ≤ h := by linarith
  have az : a ≤ 0 := by linarith
  have bz : 0 ≤ b := by linarith
  simp only [amounts, overlap, max_eq_right ha, max_eq_right az,
    min_eq_left hi, min_eq_right hb, min_eq_right bz, max_eq_left lo,
    sub_zero, zero_sub, max_comm x 0]
  rw [max_eq_right (sub_nonneg.mpr (le_min lo (by linarith))),
      max_eq_right (sub_nonneg.mpr (max_le hh hi))]
  rw [show min x 0 = -max 0 (-x) by simp [min_def, max_def]; split_ifs <;> linarith]
  exact ⟨Prod.ext (by dsimp; ring) rfl, rfl⟩

section
variable {r : ℝ} (lo : 1/31 ≤ r) (hi : r ≤ 2/61)
include lo hi

/-- The two donors cover both recipients throughout this closed range.
At the tie neither touches the interior of the opposite recipient. -/
theorem first (swap : Bool) :
    P swap r = (H r - max 0 (-gap r), max 0 (gap r)) ∧
    Q swap r = (max 0 (-gap r), H r - max 0 (gap r)) := by
  rw [P, Q, interface, (deep_sizes swap r).2]
  apply cover
  · cases swap <;> norm_num [second, depth, gap, H] <;> linarith
  all_goals simp only [H, gap]; linarith

theorem crossing (swap : Bool) :
    (P swap r).2 - (Q swap r).1 = gap r ∧
    (P swap r).2 * (Q swap r).1 = 0 ∧
    (0 < (P swap r).2 ↔ 4/123 < r) ∧ (0 < (Q swap r).1 ↔ r < 4/123) := by
  rw [(first lo hi swap).1, (first lo hi swap).2]
  simp only [lt_max_iff, lt_self_iff_false, false_or]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [max_def]
    split_ifs <;> linarith
  · rcases le_total (gap r) 0 with h | h
    · rw [max_eq_left h, zero_mul]
    · rw [max_eq_left (neg_nonpos.mpr h), mul_zero]
  all_goals unfold gap; constructor <;> intro <;> linarith

end

/-! Prescribe a second deformation at fixed concentration. Only the
two central cells change width. E stretches the upper cell by 3/2
and the lower by 1/2. M interchanges those factors. -/

inductive Branch | E | M

/-- A material point x relative to the old cut. The two outer
endpoints stay fixed and zero moves to h/2 or -h/2. -/
def stretch (b : Branch) (h x : ℝ) :=
  match b with
  | .E => (h - 3*max 0 (-x) + max 0 x)/2
  | .M => (-h - max 0 (-x) + 3*max 0 x)/2

/-- One concentration per cell. Multiply each overlap by the old
concentration in that cell, then add the two contributions. -/
def homogeneous (b : Branch) (h : ℝ) (a : ℝ × ℝ) :=
  let y := stretch b h 0
  let u := amounts h (-h) y
  let v := amounts h y h
  (u.1 * (a.1/h) + v.1 * (a.2/h), u.2 * (a.1/h) + v.2 * (a.2/h))

theorem averaging {h : ℝ} (hh : 0 < h) (a : ℝ × ℝ) :
    homogeneous .E h a = (a.1, (a.1+a.2)/2) ∧
    homogeneous .M h a = ((a.1+a.2)/2, a.2) := by
  have at_cut (x : ℝ) (l : -h ≤ x) (u : x ≤ h) :=
    cover (le_refl (-h)) (le_refl h) l u
  obtain ⟨e,f⟩ := at_cut (h/2) (by linarith) (by linarith)
  obtain ⟨m,n⟩ := at_cut (-h/2) (by linarith) (by linarith)
  simp only [homogeneous, stretch, neg_zero, max_self, mul_zero, sub_zero, add_zero,
    e, f, m, n, max_eq_left (show -(h/2) ≤ 0 by linarith),
    max_eq_right (show 0 ≤ h/2 by linarith), max_eq_left (show -h/2 ≤ 0 by linarith),
    max_eq_right (show 0 ≤ -(-h/2) by linarith)]
  constructor <;> apply Prod.ext <;> dsimp <;> field_simp <;> ring

/-- Keep each piece in place within its cell instead. P still lies
above Q and their new boundary is the image of the old one. -/
def ordered (b : Branch) (swap : Bool) (r : ℝ) :=
  let y := stretch b (H r) (edge swap r)
  (amounts (H r) (-H r) y, amounts (H r) y (H r))

section
variable {r : ℝ} (lo : 1/31 ≤ r) (hi : r ≤ 2/61)
include lo hi

theorem mixed (swap : Bool) :
    homogeneous .E (H r) (P swap r) = ((P swap r).1, 127*r/8) ∧
    homogeneous .E (H r) (Q swap r) = ((Q swap r).1, 1-119*r/8) ∧
    homogeneous .M (H r) (P swap r) = (127*r/8, (P swap r).2) ∧
    homogeneous .M (H r) (Q swap r) = (1-119*r/8, (Q swap r).2) := by
  have hh : 0 < H r := by unfold H; linarith
  have balance := (crossing lo hi swap).1
  rw [(first lo hi swap).1, (first lo hi swap).2] at balance ⊢
  simp only [(averaging hh _).1, (averaging hh _).2, Prod.mk.injEq, true_and, and_true]
  dsimp only [gap] at balance
  unfold H gap
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem retained (swap : Bool) :
    ordered .E swap r =
      ((H r, 127*r/8 - (Q swap r).1), (0, 1-119*r/8 + (Q swap r).1)) ∧
    ordered .M swap r =
      ((127*r/8 + (P swap r).2, 0), (1-119*r/8 - (P swap r).2, H r)) := by
  let e := stretch .E (H r) (gap r)
  let m := stretch .M (H r) (gap r)
  have range : (0 ≤ e ∧ e ≤ H r) ∧ (-H r ≤ m ∧ m ≤ 0) := by
    simp only [e, m, stretch, H, gap, max_def]
    split_ifs <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨⟨e₀,e₁⟩,m₀,m₁⟩ := range
  have hh : 0 < H r := by unfold H; linarith
  have at_cut (x : ℝ) (l : -H r ≤ x) (u : x ≤ H r) :=
    cover (le_refl (-H r)) (le_refl (H r)) l u
  obtain ⟨ep,eq⟩ := at_cut e (by linarith) e₁
  obtain ⟨mp,mq⟩ := at_cut m m₀ (by linarith)
  dsimp only [ordered]
  rw [interface, ep, eq, mp, mq, max_eq_left (neg_nonpos.mpr e₀), max_eq_right e₀,
    max_eq_right (neg_nonneg.mpr m₁), max_eq_left m₁]
  simp only [sub_zero, Prod.mk.injEq, true_and, and_true]
  have balance := (crossing lo hi swap).1
  rw [(first lo hi swap).1, (first lo hi swap).2] at balance ⊢
  dsimp only [gap] at balance
  dsimp only [e, m, stretch, H, gap]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Extra P in cell 63 when the pieces survive the first remap. -/
def extra (b : Branch) (swap : Bool) (r : ℝ) :=
  (ordered b swap r).1.1 - (homogeneous b (H r) (P swap r)).1

theorem extra_eq (swap : Bool) :
    extra .E swap r = (Q swap r).1 ∧ extra .M swap r = (P swap r).2 := by
  unfold extra
  rw [(retained lo hi swap).1, (retained lo hi swap).2, (mixed lo hi swap).1,
    (mixed lo hi swap).2.2.1, (first lo hi swap).1, (first lo hi swap).2]
  constructor <;> dsimp <;> ring

theorem detects (swap : Bool) :
    (0 < extra .E swap r ↔ r < 4/123) ∧ (0 < extra .M swap r ↔ 4/123 < r) ∧
    (extra .E swap r = 0 ∧ extra .M swap r = 0 ↔ r = 4/123) := by
  rw [(extra_eq lo hi swap).1, (extra_eq lo hi swap).2]
  obtain ⟨diff, _, p, q⟩ := crossing lo hi swap
  refine ⟨q, p, ?_⟩
  constructor
  · rintro ⟨hq,hp⟩
    unfold gap at diff
    linarith
  · intro h
    rw [(first lo hi swap).1, (first lo hi swap).2, h]
    norm_num [gap]

end

/-! The binary64 grid near 4/123 has spacing 2⁻⁵⁷. First interpret
each grid point as exact. For an unknown original input, assume
only the stated half-spacing bound on rounding. -/

def stored (i : ℤ) : ℝ := (4686672782954663 + (i : ℝ)) / 2^57
def radius : ℝ := 1/2^58

theorem residual (i : ℤ) :
    4 * (2:ℝ)^57 * gap (stored i) = 61 + 123*(i:ℝ) := by
  rw [stored, ruler (by positivity)]
  ring

/-- Both sides of the event occur strictly inside the central
rounding interval. The stored value itself lies on the P side. -/
theorem central :
    stored 0 - radius < 4/123 ∧ 4/123 < stored 0 ∧ stored 0 < stored 0 + radius := by
  norm_num [stored, radius]

/-- Even allowing both endpoints, the neighbouring rounding intervals
lie entirely on opposite sides of the event. -/
theorem neighbours {x : ℝ} {i : ℤ} (bound : |x - stored i| ≤ radius) :
    (i < 0 → x < 4/123) ∧ (0 < i → 4/123 < x) := by
  obtain ⟨a,b⟩ := abs_le.mp bound
  unfold stored radius at a b
  constructor
  · intro h
    have : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    linarith
  · intro h
    have : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    linarith

end
end Water.Labels
