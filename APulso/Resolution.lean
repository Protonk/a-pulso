import APulso.Heat

/-! Explicit tolerances for the limiting gap between the switch-off
values at rest and on the surviving low sine. -/

namespace APulso.Modes

private theorem gap_lower {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have pos : 0 < 1 + x := by positivity
  have bound : 1 + x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  rw [Real.exp_neg, show x / (1 + x) = 1 - (1 + x)⁻¹ by field_simp; ring]
  exact sub_le_sub_left (inv_anti₀ pos bound) _

/-- A radius-dependent tolerance strictly below half the limiting gap. -/
theorem resolution {r : ℝ} (hr : 0 < r) (small : r ≤ 1/24) :
    2*(r^2/100000) < 1 - Real.exp (-((r/128)^2)/2) := by
  rw [neg_div]
  apply lt_of_lt_of_le _ (gap_lower (by positivity))
  apply (lt_div_iff₀ (by positivity)).mpr
  have upper : (r / 128)^2 / 2 ≤ 1/2 := by
    have h : r / 128 ≤ 1 := by linarith
    nlinarith [sq_le_sq₀ (by positivity) zero_le_one |>.mpr h]
  calc
    _ ≤ 2*(r^2/100000) * (1 + 1/2) := by gcongr
    _ < _ := by linarith [sq_pos_of_pos hr]

theorem example_resolution :
    2*(1/10^8) < 1 - Real.exp (-(((1/24)/128)^2)/2) :=
  lt_trans (by norm_num) (resolution (r := 1/24) (by norm_num) le_rfl)

/-- The surviving low mode decays at rate two over a further wait s. -/
theorem wait_resolution {r s : ℝ} (hr : 0 < r) (small : r ≤ 1/24) (hs : 0 ≤ s) :
    2*((Real.exp (-2*s)*r)^2/100000) <
      1 - Real.exp (-((Real.exp (-2*s)*(r/128))^2)/2) := by
  have decay : Real.exp (-2*s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [← mul_div_assoc (Real.exp (-2*s)) r 128]
  exact resolution (mul_pos (Real.exp_pos _) hr) ((mul_le_of_le_one_left hr.le decay).trans small)

/-- A single tolerance works uniformly through one further time unit. -/
theorem example_wait_resolution {s : ℝ} (hs : 0 ≤ s) (stop : s ≤ 1) :
    2*(1/10^10) < 1 - Real.exp (-((Real.exp (-2*s)*((1/24)/128))^2)/2) := by
  have lower : 1/12 ≤ Real.exp (-2*s) := by
    calc
      _ ≤ (2/3 : ℝ)^6 := by norm_num
      _ ≤ Real.exp (-1/3)^6 := by
        gcongr
        linarith [Real.add_one_le_exp (-1/3)]
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        push_cast
        linarith
  apply lt_trans _ (wait_resolution (r := 1/24) (by norm_num) le_rfl hs)
  calc
    _ < 2 * (((1/12 : ℝ) * (1/24))^2/100000) := by norm_num
    _ ≤ _ := by gcongr

end APulso.Modes
