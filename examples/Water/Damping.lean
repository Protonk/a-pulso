import Water.DepthProbe

/-! Damping in one column of n equal slabs. The two horizontal
components share the clock after discharge. The OCaml kernel accepts
nonnegative times. The real formulas extend to every time and make
no claim about rounding or exponential underflow. -/

namespace Water.Damping
open Real Finset
noncomputable section

def width (n : ℕ) : ℝ := π / (2*n)
def freq (k : ℕ) : ℝ := 2*k + 1
def basis (n k j : ℕ) := cos (freq k * (j + 1/2) * width n)
def factor (t : ℝ) (k : ℕ) := APulso.HeatLine.decay (freq k) t

def forward (n : ℕ) (u : ℕ → ℝ) (k : ℕ) :=
  2/(n:ℝ) * ∑ j ∈ range n, basis n k j * u j

def damp (n : ℕ) (t : ℝ) (u : ℕ → ℝ) (j : ℕ) :=
  if t = 0 then u j else
    ∑ k ∈ range n, basis n j k * (forward n u k * factor t k)

/-- One factor per mode. The in-place kernel uses distinct arrays
and reads both original components before reconstruction. -/
def paired (n : ℕ) (t : ℝ) (u v : ℕ → ℝ) (j : ℕ) :=
  if t = 0 then (u j, v j) else
    ∑ k ∈ range n,
      let d := factor t k
      (basis n j k * (forward n u k * d), basis n j k * (forward n v k * d))

theorem components (n : ℕ) (t : ℝ) (u v : ℕ → ℝ) (j : ℕ) :
    paired n t u v j = (damp n t u j, damp n t v j) := by
  by_cases h : t = 0
  · simp [paired, damp, h]
  apply Prod.ext <;> simp only [paired, damp, if_neg h, Prod.fst_sum, Prod.snd_sum]

/-- Projecting onto any fixed horizontal direction commutes with the
paired update. The same clock and basis enter both components. -/
theorem project (n : ℕ) (t a b : ℝ) (u v : ℕ → ℝ) (j : ℕ) :
    a * (paired n t u v j).1 + b * (paired n t u v j).2 =
      damp n t (fun i => a*u i + b*v i) j := by
  have linear (k : ℕ) :
      forward n (fun i => a*u i + b*v i) k = a * forward n u k + b * forward n v k := by
    simp only [forward, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [components]
  by_cases h : t = 0
  · simp [damp, h]
  simp only [damp, if_neg h, linear, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem factor_eq (k : ℕ) (t s : ℝ) : factor t k = factor s k ↔ t = s := by
  have hp : 0 < freq k := by unfold freq; positivity
  rw [factor, factor, APulso.HeatLine.decay, APulso.HeatLine.decay, exp_eq_exp]
  exact mul_right_inj' (neg_ne_zero.mpr (pow_ne_zero _ hp.ne'))

theorem faster {t : ℝ} (ht : 0 < t) {k l : ℕ} (h : k < l) : factor t l < factor t k := by
  have hk : 0 < freq k := by unfold freq; positivity
  have hkl : freq k < freq l := by unfold freq; gcongr
  apply exp_lt_exp.mpr
  exact mul_lt_mul_of_pos_right (neg_lt_neg (by nlinarith)) ht

/-- The slab average differs from its midpoint sample by a factor
depending on the mode and the resolution, common to all slabs. -/
theorem slab (n k j : ℕ) :
    Stress.average (fun z => cos (freq k*z)) (j * width n) ((j+1) * width n) =
      2 * sin (freq k * width n / 2) / (freq k * width n) * basis n k j := by
  rw [DepthProbe.modeAverage_eq _ _ _ (by unfold freq; positivity), DepthProbe.modeAverage,
    sin_sub_sin, basis, div_mul_eq_mul_div]
  ring_nf

/-! To test changing the shared clock, isolate one actual retained
mode. The product of two odd cosines involves two even frequencies. -/

private def evenWave (n q j : ℕ) := cos ((2*j+1)*(q*width n))

private theorem even_sum {n q : ℕ} (hq : q < 2*n) :
    ∑ j ∈ range n, evenWave n q j = if q = 0 then (n:ℝ) else 0 := by
  by_cases hz : q = 0
  · simp [hz, evenWave]
  have hn : 0 < n := by omega
  let x := q * width n
  have angle : x < π := by
    unfold x width
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hq) pi_pos
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi (by unfold x width; positivity) angle
  let f (i : ℕ) := sin (2*i*x)
  have strip (j : ℕ) : 2 * sin x * evenWave n q j = f (j+1) - f j := by
    change 2 * sin x * cos ((2*j+1)*x) = _
    unfold f
    rw [sin_sub_sin]
    push_cast
    ring_nf
  rw [if_neg hz]
  apply mul_left_cancel₀ (show 2 * sin x ≠ 0 by positivity)
  rw [mul_zero, mul_sum]
  simp_rw [strip]
  have last : 2*n*x = (q:ℝ)*π := by unfold x width; field_simp
  rw [sum_range_sub f]
  simp [f, last]

private theorem ordered_sum {n k l : ℕ} (hk : k < n) (le : l ≤ k) :
    ∑ j ∈ range n, basis n k j * basis n l j = if k = l then (n:ℝ)/2 else 0 := by
  have pair (j : ℕ) : basis n k j * basis n l j =
      (evenWave n (k-l) j + evenWave n (k+l+1) j)/2 := by
    unfold basis evenWave freq
    rw [Stress.product, Nat.cast_sub le]
    push_cast
    ring_nf
  simp_rw [pair]
  rw [← sum_div, sum_add_distrib, even_sum (by omega), even_sum (by omega)]
  simp only [show k-l = 0 ↔ k = l by omega, Nat.succ_ne_zero, ↓reduceIte, add_zero]
  split <;> simp

theorem orthogonal {n k l : ℕ} (hk : k < n) (hl : l < n) :
    ∑ j ∈ range n, basis n k j * basis n l j = if k = l then (n:ℝ)/2 else 0 := by
  rcases le_total l k with le | le
  · exact ordered_sum hk le
  simp_rw [mul_comm (basis n k _)]
  simp only [ordered_sum hl le, eq_comm (a := l)]

/-- The symmetric reconstruction used by the column damps an isolated
retained mode by its own factor, including the highest retained mode. -/
theorem isolated {n k : ℕ} (hk : k < n) (a t : ℝ) (j : ℕ) :
    damp n t (fun i => a * basis n k i) j = a * basis n k j * factor t k := by
  by_cases zero : t = 0
  · simp [zero, damp, factor, APulso.HeatLine.decay]
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have get (l : ℕ) (hl : l < n) :
      forward n (fun i => a * basis n k i) l = if l = k then a else 0 := by
    simp only [forward, mul_left_comm (basis n l _) a, ← mul_sum, orthogonal hl hk]
    split
    · field_simp
    · simp
  have symm : basis n j k = basis n k j := by unfold basis freq; ring_nf
  rw [damp, if_neg zero, sum_eq_single_of_mem k (mem_range.mpr hk)]
  · rw [get k hk, if_pos rfl, symm]
    ring
  intro l hl ne
  rw [get l (mem_range.mp hl), if_neg ne, zero_mul, mul_zero]

/-- In particular, the input may be prepared from exact slab averages. -/
theorem prepared {n k : ℕ} (hk : k < n) (t : ℝ) (j : ℕ) :
    let u := fun i : ℕ =>
      Stress.average (fun z => cos (freq k*z)) (i * width n) ((i+1) * width n)
    damp n t u j = u j * factor t k := by
  dsimp only
  simp_rw [slab]
  exact isolated hk _ _ _

/-- Equality on every column requires equal clocks. Already the
surface slab of the first mode distinguishes different times. -/
theorem same {n : ℕ} (hn : 0 < n) (t s : ℝ) :
    (∀ u : ℕ → ℝ, ∀ j < n, damp n t u j = damp n s u j) ↔ t = s := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have seen : 0 < basis n 0 0 := by
    have bound : width n ≤ π / 2 := by
      unfold width
      exact div_le_div_of_nonneg_left pi_pos.le (by norm_num)
        (by have : (1:ℝ) ≤ n := by exact_mod_cast hn
            linarith)
    have pos : 0 < width n := by unfold width; positivity
    apply cos_pos_of_mem_Ioo
    simp only [Set.mem_Ioo, freq, Nat.cast_zero, mul_zero, zero_add, one_mul]
    constructor <;> linarith [pi_pos]
  have test := h (fun i => 1 * basis n 0 i) 0 hn
  rw [isolated hn, isolated hn, one_mul, mul_right_inj' seen.ne'] at test
  exact (factor_eq 0 t s).mp test

/-- For a common positive duration, changes in the mixing rate must
track squared depth to allow reuse on arbitrary inputs. -/
theorem share {n : ℕ} (hn : 0 < n) {dt h g : ℝ} (hd : 0 < dt) (hh : 0 < h) (hg : 0 < g)
    (r s : ℝ) :
    (∀ u : ℕ → ℝ, ∀ j < n, damp n (clock r dt h) u j = damp n (clock s dt g) u j) ↔
      r*g^2 = s*h^2 := by
  rw [same hn, clock, clock, div_eq_div_iff (by positivity) (by positivity)]
  rw [← mul_left_inj' hd.ne' (a := r*g^2)]
  ring_nf

/-- Reuse the first clock on both inputs. This exactly characterizes
when the result agrees with separate updates for every pair. -/
theorem reuse {n : ℕ} (hn : 0 < n) {dt h g : ℝ} (hd : 0 < dt) (hh : 0 < h) (hg : 0 < g)
    (r s : ℝ) :
    (∀ u v : ℕ → ℝ, ∀ j < n, paired n (clock r dt h) u v j =
      (damp n (clock r dt h) u j, damp n (clock s dt g) v j)) ↔ r*g^2 = s*h^2 := by
  simp only [components, Prod.mk.injEq, true_and, forall_const]
  exact share hn hd hh hg r s

end
end Water.Damping
