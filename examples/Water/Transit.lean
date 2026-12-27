import Water.Spill

/-! For a packet crossing one face of the standard pool, the time on the
rim limits the head at release. This gives bounds without a volume meter. -/

namespace Water.Spill
open Real

/-- H is the head above the crest before spill, l the loss at one face,
and b the surviving depth. The last term in the travel time is free fall. -/
theorem transit {H l b exit : ℝ}
    (head : 0 < H) (loss : 0 < l) (cap : l ≤ H) (depth : b = 1.46 + H - l)
    (outward : √(2 * 9.81 * H / 3) ≤ exit)
    (travel : 0.9 ≤ 0.68 / (√(2 * 9.81 * H / 3) + exit) +
      √(2 * (1.46 - 0.016) / 9.81)) :
    fraction b l ∈ Set.Icc (1/2 : ℝ) 1 ∧
      clock (0.09 * 1.12^2) (1/120) b ∈ Set.Icc (0 : ℝ) 0.001 := by
  let u := √(2 * 9.81 * H / 3)
  change u ≤ exit at outward
  have hu : 0 < u := by unfold u; positivity
  have fall : √(2 * (1.46 - 0.016) / 9.81 : ℝ) < 0.55 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have rim : 0.35 < 0.68 / (u + exit) := by unfold u; linarith
  have pos : 0 < u + exit := by linarith
  have slow : u < 1 := by
    rw [lt_div_iff₀ pos] at rim
    linarith
  have small : H < 0.16 := by
    have sq : u ^ 2 = 2 * 9.81 * H / 3 := Real.sq_sqrt (by positivity)
    nlinarith
  have deep : 1.46 ≤ b := by linarith
  have hb : 0 < b := by linarith
  refine ⟨⟨?_, (fraction_bounds hb loss.le (by linarith)).2⟩, ?_⟩
  · unfold fraction
    rw [le_div_iff₀ (by positivity)]
    linarith
  · unfold clock
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- For a short mixing clock and a fraction r of at least one half,
the velocity threshold for zero contrast stays within two percent of one. -/
theorem threshold {t r : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/1000))
    (hr : r ∈ Set.Icc (1/2:ℝ) 1) :
    let a := slow exp t
    let b := fast exp t
    let c := middle a b
    let d := crossWeight (√2) a b
    0 < determinant c d * r ∧ |-weight c d r / (determinant c d * r) - 1| ≤ 1/50 := by
  intro a b c d
  have hab : b ≤ a := exp_le_exp.mpr (by linarith [ht.1])
  have ha : a ≤ 1 := exp_le_one_iff.mpr (by linarith [ht.1])
  have hb : 991/1000 ≤ b := by
    unfold b fast
    linarith [ht.2, add_one_le_exp (-9*t)]
  have hd : 0 ≤ d := by
    unfold d crossWeight
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sqrt_nonneg _)) (by norm_num)
  have hcd : b ≤ c-d := by
    unfold c middle d crossWeight
    have hs : √2 ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hab)]
  have cap : d ≤ 9/2000 := by unfold c middle at hcd; linarith
  have hc : c ≤ 1 := by unfold c middle; linarith
  have det : determinant c d = exp (-10*t) := by
    rw [(heat ht.1 hr.2).2]
    unfold slow fast
    rw [← exp_add]
    congr 1
    ring
  have lower : 99/100 ≤ determinant c d := by
    rw [det]
    linarith [add_one_le_exp (-10*t), ht.2]
  have upper : determinant c d ≤ 1 := by
    rw [det]
    exact exp_le_one_iff.mpr (by linarith [ht.1])
  have pos : 0 < determinant c d * r := mul_pos (by linarith) (by linarith [hr.1])
  refine ⟨pos, ?_⟩
  rw [div_sub_one pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_le]
  unfold weight
  have rp : 0 ≤ r := by linarith [hr.1]
  constructor
  · linarith [hr.1, mul_le_mul_of_nonneg_right (hb.trans hcd) rp,
      mul_le_mul_of_nonneg_right upper rp, mul_le_mul_of_nonneg_right lower rp]
  · linarith [mul_le_mul_of_nonneg_right (le_trans (sub_le_self c hd) hc) rp,
      mul_le_mul_of_nonneg_right lower rp]

section
variable {R : Type} [Add R] [Div R] [OfNat R 50]

/-- Pay for the whole possible range of the multiplicative threshold. -/
def signError (absolute : R → R) (M μ ν : R) := ν + μ + (absolute M + μ) / 50
end

/-- Transfer a sign without using either depth. Here M and w are the
measured mean and the speed inferred from the landing. -/
theorem sign_test {m s c d r v M w μ ν : ℝ}
    (h : s = r*(v-m)) (pos : 0 < divisor c d r)
    (det : 0 < determinant c d * r)
    (near : |-weight c d r / (determinant c d * r) - 1| ≤ 1/50)
    (mean : |meanStep c d m s - M| ≤ μ) (packet : |v-w| ≤ ν) :
    (signError abs M μ ν < w-M → 0 < shearStep c d m s) ∧
    (w-M < -signError abs M μ ν → shearStep c d m s < 0) := by
  let K := -weight c d r / (determinant c d * r)
  let y := meanStep c d m s
  have size : |y| ≤ |M| + μ := by
    have z := abs_add_le M (y-M)
    rw [add_sub_cancel] at z
    exact z.trans (add_le_add le_rfl mean)
  have err : |v - K*y - (w-M)| ≤ signError abs M μ ν := by
    rw [show v - K*y - (w-M) = (v-w) - (y-M) - (K-1)*y by ring]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add packet mean)) ?_)
    rw [abs_mul, mul_comm, div_eq_mul_one_div]
    exact mul_le_mul size near (abs_nonneg _) (by linarith [abs_nonneg y])
  have id : shearStep c d m s =
      (determinant c d * r) * (v-K*y) / divisor c d r := by
    rw [recover h pos, decode]
    congr 1
    rw [mul_sub, ← mul_assoc _ K, show determinant c d * r * K = -weight c d r by
      exact mul_div_cancel₀ _ det.ne']
    unfold y
    ring
  rw [id]
  constructor
  · intro larger
    exact div_pos (mul_pos det (by linarith only [larger, (abs_le.mp err).1])) pos
  · intro smaller
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg det
      (by linarith only [smaller, (abs_le.mp err).2])) pos

/-- One comparison from the packet label, bin, elapsed ticks and the
rounded survivor mean. Neither depth occurs in the two decision tests.
The motion at release follows the noncorner refill and the mixing law
of Water.local_coast. The bin and clock bounds are sensor hypotheses. -/
theorem late_sign {H l b exit T M S start t x dt dx y μ : ℝ}
    (head : 0 < H) (loss : 0 < l) (cap : l ≤ H) (depth : b = 1.46 + H - l)
    (outward : √(2 * 9.81 * H / 3) ≤ exit)
    (travel : T = 0.68 / (√(2 * 9.81 * H / 3) + exit) +
      √(2 * (1.46 - 0.016) / 9.81))
    (time : |T-t| ≤ dt) (late : 0.9 ≤ t-dt)
    (position : |landing start T ((M+S)/(b+l)) - x| ≤ dx) :
    let v := (M+S)/(b+l)
    let τ := clock (0.09 * 1.12^2) (1/120) b
    let p := step τ ((M-l*v)/b, refill (b+l) M S l (l*v) / b)
    let w := (x-start)/t
    let e := signError abs y μ (driftError abs t w dx dt)
    |p.1-y| ≤ μ → (e < w-y → 0 < p.2) ∧ (w-y < -e → p.2 < 0) := by
  intro v τ p w e meter
  have hb : 0 < b := by linarith
  have hT : 0.9 ≤ T := by linarith [(abs_le.mp time).1]
  rw [travel] at hT
  obtain ⟨hr, ht⟩ := transit head loss cap depth outward hT
  have short : τ ∈ Set.Icc (0:ℝ) (1/1000) := ⟨ht.1, by unfold τ; linarith [ht.2]⟩
  have coeff := threshold short hr
  exact sign_test (after_spill hb loss.le M S) (heat ht.1 hr.2).1 coeff.1 coeff.2
    meter (flight time (by linarith) position)

end Water.Spill
