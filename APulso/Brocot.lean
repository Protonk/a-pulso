import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Filter Topology
noncomputable section
namespace APulso.Brocot

/-- Width of a Farey interval with endpoint denominators q and s. -/
def width (q s : ℝ) := 1 / (q * s)

/-- Squared chord divided by interval length, using the half-angle formula
for the unit circle parametrized by exp(i z t). -/
def chord (z h : ℝ) := h * (z ^ 2 * Real.sinc (z * h / 2) ^ 2)

/-- Each mediant creates children with denominators (q,q+s) and (q+s,s).
The difference of child and parent energies is the squared residual. -/
def tree (z : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, q, s => chord z (width q s)
  | n + 1, q, s => tree z n q (q+s) + tree z n (q+s) s

def cost (n : ℕ) (z : ℝ) := tree z n 1 1

theorem split_scalar (a b m q s : ℝ) :
    q * (q+s) * (m-a)^2 + (q+s) * s * (b-m)^2 =
    q*s*(b-a)^2 + ((q+s)*m-q*a-s*b)^2 := by ring

private theorem bounds (z c : ℝ) (n : ℕ) (q s : ℝ)
    (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hc : ∀ h, 0 < h → h ≤ 1 / (q*s+n) → c ≤ z^2 * Real.sinc (z*h/2)^2) :
    width q s * c ≤ tree z n q s ∧ tree z n q s ≤ width q s * z^2 := by
  have hp : 0 < q := by linarith
  have hr : 0 < s := by linarith
  induction n generalizing q s with
  | zero =>
    have hw : 0 < width q s := by unfold width; positivity
    refine ⟨mul_le_mul_of_nonneg_left (hc _ hw (by simp [width])) hw.le, ?_⟩
    simp only [tree, chord]
    apply mul_le_mul_of_nonneg_left _ hw.le
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (z * width q s / 2)) 2)
  | succ n ih =>
    have hl := ih q (q+s) hq (by linarith) (fun h hh he =>
      hc h hh (he.trans (one_div_le_one_div_of_le (by positivity)
        (by push_cast; nlinarith)))) hp (by positivity)
    have hu := ih (q+s) s (by linarith) hs (fun h hh he =>
      hc h hh (he.trans (one_div_le_one_div_of_le (by positivity)
        (by push_cast; nlinarith)))) (by positivity) hr
    have hw : width q s = width q (q+s) + width (q+s) s := by
      unfold width
      field_simp
      ring
    rw [tree, hw, add_mul, add_mul]
    exact ⟨add_le_add hl.1 hu.1, add_le_add hl.2 hu.2⟩

private theorem rootBounds (n : ℕ) (z c : ℝ)
    (hc : ∀ h : ℝ, 0 < h → h ≤ 1 / (1+n) → c ≤ z^2 * Real.sinc (z*h/2)^2) :
    c ≤ cost n z ∧ cost n z ≤ z^2 := by
  simpa [cost, width] using bounds z c n 1 1 le_rfl le_rfl (by simpa using hc)

theorem cost_nonneg (n : ℕ) (z : ℝ) : 0 ≤ cost n z :=
  (rootBounds n z 0 (by intros; positivity)).1

theorem cost_le (n : ℕ) (z : ℝ) : cost n z ≤ z^2 :=
  (rootBounds n z 0 (by intros; positivity)).2

private theorem sinc_half (x : ℝ) (hx : |x| ≤ Real.pi / 2) : 1/2 ≤ Real.sinc x := by
  have he : Real.sinc |x| = Real.sinc x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,Real.sinc_neg]
  rw [← he]
  by_cases h : x = 0
  · norm_num [h]
  have pos := abs_pos.mpr h
  rw [Real.sinc_of_ne_zero pos.ne',le_div_iff₀ pos]
  apply le_trans _ (Real.mul_le_sin pos.le hx)
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ Real.pi_pos).mpr
    (by linarith [Real.pi_le_four])) pos.le

/-- At depth 2M every leaf has width at most 1/(1+2M). Each frequency
through M retains at least a quarter of its limiting squared slope. -/
theorem cost_capture (M : ℕ) (x : ℝ) (hx : |x| ≤ M) :
    (2*Real.pi*x)^2 / 4 ≤ cost (2*M) (2*Real.pi*x) := by
  apply (rootBounds _ _ _ ?_).1
  intro h hp hs
  have le : 2 * |x| * h ≤ 1 := by
    push_cast at hs
    have hh := (le_div_iff₀ (by positivity)).mp hs
    nlinarith
  have angle : |2*Real.pi*x*h/2| ≤ Real.pi / 2 := by
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos Real.pi_pos,abs_of_pos
      (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_left le Real.pi_pos.le]
  have b := pow_le_pow_left₀ (by norm_num) (sinc_half _ angle) 2
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg (2*Real.pi*x))]

theorem cost_limit (z : ℝ) : Tendsto (fun n => cost n z) atTop (𝓝 (z^2)) := by
  have ht : Tendsto (fun h : ℝ => z^2 * Real.sinc (z*h/2)^2) (𝓝 0) (𝓝 (z^2)) := by
    have h : Continuous (fun h : ℝ => z^2 * Real.sinc (z*h/2)^2) := by
      fun_prop
    simpa using h.tendsto 0
  have hm : Tendsto (fun n : ℕ => 1 / (1+(n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ 1 + n by linarith) tendsto_natCast_atTop_atTop)
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc =>
    Eventually.of_forall fun n => lt_of_le_of_lt (cost_le n z) hc⟩
  obtain ⟨d, hd, hd'⟩ := exists_between hc
  obtain ⟨ε, he, hb⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (lt_mem_nhds hd'))
  filter_upwards [hm.eventually (gt_mem_nhds he)] with n hn
  apply hd.trans_le
  apply (rootBounds n z d ?_).1
  intro h hh hh'
  exact (hb (by rw [Real.dist_eq, sub_zero, abs_of_pos hh]; exact hh'.trans_lt hn)).le


private theorem circle (x y : ℝ) :
    (Real.cos y - Real.cos x)^2 + (Real.sin y - Real.sin x)^2 =
      4 * Real.sin ((y-x)/2)^2 := by
  have h := Real.cos_two_mul ((y-x)/2)
  rw [show 2*((y-x)/2) = y-x by ring, Real.cos_sub] at h
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y,
    Real.sin_sq_add_cos_sq ((y-x)/2)]

theorem chord_eq (z a b : ℝ) (hab : a < b) :
    chord z (b-a) = ((Real.cos (z*b) - Real.cos (z*a))^2 +
      (Real.sin (z*b) - Real.sin (z*a))^2) / (b-a) := by
  rw [circle, ← mul_sub, chord]
  by_cases hz : z = 0
  · simp [hz]
  have hh : 0 < b-a := sub_pos.mpr hab
  rw [Real.sinc_apply, if_neg (by exact div_ne_zero (mul_ne_zero hz hh.ne') two_ne_zero)]
  field_simp
  ring

/-- The cumulative sum written explicitly as refinements above the original chord. -/
def gains (z : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, q, s =>
    (chord z (width q (q+s)) + chord z (width (q+s) s) - chord z (width q s)) +
      gains z n q (q+s) + gains z n (q+s) s

theorem tree_eq (z : ℝ) (n : ℕ) (q s : ℝ) :
    tree z n q s = chord z (width q s) + gains z n q s := by
  induction n generalizing q s with
  | zero => simp [tree, gains]
  | succ n ih => rw [tree, gains, ih, ih]; ring


private theorem tree_uniform (n : ℕ) (q s : ℝ) (hq : 0 < q) (hs : 0 < s) :
    ∃ C : ℝ, ∀ z : ℝ, tree z n q s ≤ C := by
  induction n generalizing q s with
  | zero =>
    refine ⟨4 / width q s, fun z => ?_⟩
    have hw : 0 < width q s := by unfold width; positivity
    rw [tree, ← sub_zero (width q s), chord_eq z 0 _ hw, circle, sub_zero]
    apply div_le_div_of_nonneg_right _ hw.le
    exact mul_le_of_le_one_right (by norm_num) (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one
        ((z * width q s - z * 0) / 2)) 2)
  | succ n ih =>
    obtain ⟨A, ha⟩ := ih q (q+s) hq (by positivity)
    obtain ⟨B, hb⟩ := ih (q+s) s (by positivity) hs
    exact ⟨A+B, fun z => by rw [tree]; exact add_le_add (ha z) (hb z)⟩

theorem cost_uniform (n : ℕ) : ∃ C : ℝ, ∀ z : ℝ, cost n z ≤ C :=
  tree_uniform n 1 1 one_pos one_pos

theorem periodic_root (k : ℤ) : cost 0 (2 * Real.pi * k) = 0 := by
  simp only [cost, tree, width, one_mul, div_one]
  rw [← sub_zero (1 : ℝ), chord_eq _ _ _ zero_lt_one, circle]
  simp [show 2 * Real.pi * (k : ℝ) / 2 = k * Real.pi by ring, Real.sin_int_mul_pi]

def residual (f : ℝ → ℝ) (a m b q s : ℝ) :=
  (q+s)*f m - q*f a - s*f b

private theorem weighted (z a b q s : ℝ) (hq : 0 < q) (hs : 0 < s)
    (h : b-a = width q s) :
    chord z (width q s) = q*s*((Real.cos (z*b)-Real.cos (z*a))^2 +
      (Real.sin (z*b)-Real.sin (z*a))^2) := by
  have hab : a < b := sub_pos.mp (by rw [h]; unfold width; positivity)
  rw [← h, chord_eq _ _ _ hab, h, width, one_div, div_inv_eq_mul]
  ring

theorem gain_eq (z a m b q s : ℝ) (hq : 0 < q) (hs : 0 < s)
    (hl : m-a = width q (q+s)) (hr : b-m = width (q+s) s) :
    chord z (width q (q+s)) + chord z (width (q+s) s) - chord z (width q s) =
      residual (fun t => Real.cos (z*t)) a m b q s ^ 2 +
      residual (fun t => Real.sin (z*t)) a m b q s ^ 2 := by
  have hab : b-a = width q s := by
    rw [show b-a = (m-a)+(b-m) by ring, hl, hr]
    unfold width
    field_simp
    ring
  rw [weighted z a m _ _ hq (by positivity) hl,
    weighted z m b _ _ (by positivity) hs hr, weighted z a b _ _ hq hs hab]
  unfold residual
  ring

theorem cost_mono (z : ℝ) : Monotone (fun n => cost n z) := by
  suffices h : ∀ n : ℕ, ∀ q s : ℝ, 0 < q → 0 < s →
      tree z n q s ≤ tree z (n+1) q s from
    monotone_nat_of_le_succ (fun n => h n 1 1 one_pos one_pos)
  intro n
  induction n with
  | zero =>
    intro q s hq hs
    have he := gain_eq z 0 (width q (q+s)) (width q (q+s) + width (q+s) s)
      q s hq hs (sub_zero _) (by ring)
    simp only [tree]
    exact sub_nonneg.mp (he.symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))
  | succ n ih =>
    intro q s hq hs
    change tree z (n+1) q s ≤ tree z (n+1) q (q+s) + tree z (n+1) (q+s) s
    rw [tree]
    exact add_le_add (ih q (q+s) hq (by positivity)) (ih (q+s) s (by positivity) hs)

end APulso.Brocot
