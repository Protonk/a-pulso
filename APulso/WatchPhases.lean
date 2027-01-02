import APulso.Balanced
import APulso.WhoRang

/-! Each watch samples once in an open interval. Every cell carries
one translate of the same pulse, either at the sample or after it. -/

namespace APulso.WatchWater
open Set
noncomputable section

variable {m : ℕ} {H t : ℝ}

/-- The sample lies a quarter of the way through the cell. -/
def early (H : ℝ) (i : Fin m) : ℝ := (i.val + 1/4 : ℝ) * H / m

/-- Move the same pulse to this point to miss the sample. -/
def late (H : ℝ) (i : Fin m) : ℝ := (i.val + 3/4 : ℝ) * H / m

private theorem date_mem (hH : 0 < H) (i : Fin m) {d : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) :
    (i.val + d : ℝ) * H / m ∈ Ioo (0:ℝ) H := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have dp := hd.1
  refine ⟨by positivity, (div_lt_iff₀ hm).mpr ?_⟩
  rw [mul_comm H]
  exact mul_lt_mul_of_pos_right (by linarith [hd.2]) hH

theorem early_mem (hH : 0 < H) (i : Fin m) : early H i ∈ Ioo (0:ℝ) H :=
  date_mem hH i (by norm_num)

theorem late_mem (hH : 0 < H) (i : Fin m) : late H i ∈ Ioo (0:ℝ) H :=
  date_mem hH i (by norm_num)

theorem early_lt_late (hH : 0 < H) (i : Fin m) : early H i < late H i := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  unfold early late
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hH) hm

theorem early_strictMono (hH : 0 < H) (m : ℕ) : StrictMono (early (m := m) H) := by
  intro i j hij
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have h : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (add_lt_add_left h _) hH) hm

private def pulse (x : ℝ) := max 0 (1 - x^2) ^ 2

private def slope (x : ℝ) := 2 * max 0 (1 - x^2) * -(2*x)

private theorem pulse_rate (x : ℝ) : HasDerivAt pulse (slope x) x := by
  have h : HasDerivAt (fun y : ℝ => 1 - y^2) (-(2*x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  exact (Nine.square_pos_part (1 - x^2)).comp x h

private theorem pulse_range (x : ℝ) : pulse x ∈ Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have h : max 0 (1 - x^2) ≤ 1 := max_le zero_le_one (by linarith [sq_nonneg x])
  exact pow_le_one₀ (le_max_left _ _) h

private theorem pulse_zero {x : ℝ} (hx : 1 ≤ |x|) : pulse x = 0 ∧ slope x = 0 := by
  have hz : 1 - x^2 ≤ 0 := by nlinarith [sq_abs x]
  simp [pulse, slope, max_eq_left hz]

private theorem slope_bound (x : ℝ) : |slope x| ≤ 2 := by
  rcases le_total 1 |x| with h | h
  · simp [(pulse_zero h).2]
  have hx : 0 ≤ 1 - x^2 := by nlinarith [sq_abs x, abs_nonneg x]
  rw [slope, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * max 0 (1 - x^2)),
    max_eq_right hx, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [sq_nonneg (|x| - (1 - x^2)), sq_abs x, mul_nonneg (sq_nonneg x) hx]

/- In units of H/(8m) a cell is eight units wide. The pulse has
radius one and is centred two or six units after the left endpoint. -/
private def cell (i : Fin m) : Set ℝ := Ioo (8*i.val : ℝ) (8*i.val + 8)

private def center (mask : Fin m → Bool) (i : Fin m) : ℝ :=
  8*i.val + if mask i then 2 else 6

private def train (f : ℝ → ℝ) (mask : Fin m → Bool) (z : ℝ) : ℝ :=
  ∑ i, f (z - center mask i)

private theorem cell_unique {i j : Fin m} {z : ℝ} (hi : z ∈ cell i) (hj : z ∈ cell j) :
    i = j := by
  have order {i j : Fin m} (hi : z ∈ cell i) (hj : z ∈ cell j) : j ≤ i := by
    by_contra! h
    have lt : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from h)
    linarith [hi.2, hj.1]
  exact le_antisymm (order hj hi) (order hi hj)

private theorem off_cell (mask : Fin m → Bool) {z : ℝ} {i : Fin m} (h : z ∉ cell i) :
    pulse (z - center mask i) = 0 ∧ slope (z - center mask i) = 0 := by
  apply pulse_zero
  by_contra! hs
  obtain ⟨hl, hr⟩ := abs_lt.mp hs
  apply h
  unfold center at hl hr
  rw [cell, mem_Ioo]
  split_ifs at hl hr <;> constructor <;> linarith

private theorem in_cell (mask : Fin m → Bool) {z : ℝ} {i : Fin m} (h : z ∈ cell i) :
    train pulse mask z = pulse (z - center mask i) ∧
    train slope mask z = slope (z - center mask i) := by
  have off (j : Fin m) (ne : j ≠ i) : z ∉ cell j := fun hj => ne (cell_unique hj h)
  exact ⟨Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
           (fun j _ ne => (off_cell mask (off j ne)).1),
         Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
           (fun j _ ne => (off_cell mask (off j ne)).2)⟩

private theorem in_gap (mask : Fin m → Bool) {z : ℝ} (h : ∀ i : Fin m, z ∉ cell i) :
    train pulse mask z = 0 ∧ train slope mask z = 0 :=
  ⟨Finset.sum_eq_zero fun i _ => (off_cell mask (h i)).1,
   Finset.sum_eq_zero fun i _ => (off_cell mask (h i)).2⟩

private theorem bounds (mask : Fin m → Bool) (z : ℝ) :
    train pulse mask z ∈ Icc (0:ℝ) 1 ∧ |train slope mask z| ≤ 2 := by
  by_cases h : ∃ i : Fin m, z ∈ cell i
  · obtain ⟨i, hi⟩ := h
    rw [(in_cell mask hi).1, (in_cell mask hi).2]
    exact ⟨pulse_range _, slope_bound _⟩
  · obtain ⟨a, b⟩ := in_gap mask (not_exists.mp h)
    simp [a, b]

private def scale (H : ℝ) (m : ℕ) : ℝ := 8*m / H

private theorem train_rate (mask : Fin m → Bool) (z : ℝ) :
    HasDerivAt (train pulse mask) (train slope mask z) z := by
  unfold train
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [mul_one, Function.comp_def] using! (pulse_rate (z - center mask i)).comp z
    ((hasDerivAt_id' z).sub_const (center mask i))

/-- One pulse per cell. The mask selects which pulses meet their watches.
The empty list gives the zero excursion. -/
def phasePlan (_hH : 0 < H) (mask : Fin m → Bool) : Excursion where
  x t := train pulse mask (scale H m * t)
  speed t := train slope mask (scale H m * t) * scale H m
  rate t := by
    simpa only [mul_one, Function.comp_def] using! (train_rate mask (scale H m * t)).comp t
      ((hasDerivAt_id' t).const_mul (scale H m))
  continuous := by unfold train slope; fun_prop
  range t := (bounds mask _).1

theorem phasePlan_empty (hH : 0 < H) (mask : Fin 0 → Bool) (t : ℝ) :
    (phasePlan hH mask).x t = 0 ∧ (phasePlan hH mask).speed t = 0 := by
  simp [phasePlan, train]

theorem phasePlan_early (hH : 0 < H) (mask : Fin m → Bool) (i : Fin m) :
    (phasePlan hH mask).x (early H i) = if mask i then 1 else 0 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have eq : scale H m * early H i = 8*i.val + 2 := by
    unfold scale early
    field_simp
    ring
  have hi : (8*i.val + 2 : ℝ) ∈ cell i := by rw [cell, mem_Ioo]; constructor <;> linarith
  change train pulse mask _ = _
  rw [eq, (in_cell mask hi).1]
  cases h : mask i <;> norm_num [pulse, center, h, max_def]

theorem phasePlan_late (hH : 0 < H) (mask : Fin m → Bool) (i : Fin m) :
    (phasePlan hH mask).x (late H i) = if mask i then 0 else 1 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have eq : scale H m * late H i = 8*i.val + 6 := by
    unfold scale late
    field_simp
    ring
  have hi : (8*i.val + 6 : ℝ) ∈ cell i := by rw [cell, mem_Ioo]; constructor <;> linarith
  change train pulse mask _ = _
  rw [eq, (in_cell mask hi).1]
  cases h : mask i <;> norm_num [pulse, center, h, max_def]

private theorem outside (hH : 0 < H) (ht : t ∉ Ioo 0 H) (i : Fin m) :
    scale H m * t ∉ cell i := by
  intro hi
  apply ht
  have sp : 0 ≤ scale H m := by unfold scale; positivity
  have eq : scale H m * H = 8*m := by unfold scale; field_simp
  have bound : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have pos : (0:ℝ) ≤ i.val := by positivity
  exact ⟨lt_of_mul_lt_mul_left (by rw [mul_zero]; linarith [hi.1]) sp,
    lt_of_mul_lt_mul_left (by rw [eq]; linarith [hi.2]) sp⟩

theorem phasePlan_outside (hH : 0 < H) (mask : Fin m → Bool) (ht : t ∉ Ioo 0 H) :
    (phasePlan hH mask).x t = 0 :=
  (in_gap mask (outside hH ht)).1

theorem phasePlan_speed_outside (hH : 0 < H) (mask : Fin m → Bool) (ht : t ∉ Ioo 0 H) :
    (phasePlan hH mask).speed t = 0 := by
  change train slope mask _ * scale H m = 0
  rw [(in_gap mask (outside hH ht)).2, zero_mul]

/-- Only one translated pulse can contribute to the speed at any date. -/
theorem phasePlan_speed (hH : 0 < H) (mask : Fin m → Bool) (t : ℝ) :
    |(phasePlan hH mask).speed t| ≤ 16*m/H := by
  have sp : 0 ≤ scale H m := by unfold scale; positivity
  change |train slope mask _ * scale H m| ≤ _
  rw [abs_mul, abs_of_nonneg sp]
  calc
    _ ≤ 2 * scale H m := mul_le_mul_of_nonneg_right (bounds mask _).2 sp
    _ = _ := by unfold scale; ring

/-- One untranslated pulse in physical time. -/
def phasePulse (H : ℝ) (m : ℕ) (t : ℝ) := pulse (scale H m * t)

theorem phasePulse_cont (H : ℝ) (m : ℕ) : Continuous (phasePulse H m) := by
  unfold phasePulse pulse
  fun_prop

theorem phasePulse_range (H : ℝ) (m : ℕ) (t : ℝ) : phasePulse H m t ∈ Icc (0:ℝ) 1 :=
  pulse_range _

theorem phasePulse_top (H : ℝ) (m : ℕ) : phasePulse H m 0 = 1 := by
  norm_num [phasePulse, pulse]

def phaseCenter (H : ℝ) (mask : Fin m → Bool) (i : Fin m) :=
  if mask i then early H i else late H i

private theorem scaled_center (hH : 0 < H) (mask : Fin m → Bool) (i : Fin m) :
    scale H m * phaseCenter H mask i = center mask i := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  unfold phaseCenter center scale early late
  split_ifs <;> field_simp <;> ring

theorem phasePulse_off (hH : 0 < H) (mask : Fin m → Bool) (i : Fin m)
    (ht : t + phaseCenter H mask i ∉ Ioo 0 H) : phasePulse H m t = 0 := by
  have zero := (off_cell mask (outside hH ht i)).1
  rwa [mul_add, scaled_center hH, add_sub_cancel_right] at zero

/-- After subtracting the common baseline, even a nonlinear reading
splits as a sum of translates. No two pulses overlap. -/
theorem phasePlan_sum (hH : 0 < H) (mask : Fin m → Bool) (B : ℝ → ℝ) (t : ℝ) :
    B ((phasePlan hH mask).x t) = B 0 +
      ∑ i, (B (phasePulse H m (t - phaseCenter H mask i)) - B 0) := by
  simp only [phasePulse, mul_sub, scaled_center hH, phasePlan]
  by_cases h : ∃ i : Fin m, scale H m * t ∈ cell i
  · obtain ⟨i, hi⟩ := h
    rw [(in_cell mask hi).1, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · ring
    · intro j _ ne
      rw [(off_cell mask (show scale H m * t ∉ cell j from
        fun hj => ne (cell_unique hj hi))).1, sub_self]
  · have off := not_exists.mp h
    rw [(in_gap mask off).1, Finset.sum_eq_zero, add_zero]
    intro i _
    rw [(off_cell mask (off i)).1, sub_self]

end
end APulso.WatchWater
