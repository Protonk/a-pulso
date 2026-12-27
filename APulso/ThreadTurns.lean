import APulso.ThreadHistory
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Real.Irrational

/-! Read the vertical position modulo the period, with no turn count.
A single trace can miss distinct positions. Two exact readings can determine
all lifted positions. This recovery is unstable for unbounded prehistories. -/

namespace APulso.Thread
open Nine Toromi.SuccessorProcedure Real Set
noncomputable section

/-- The vertical position on the torus, forgetting complete turns. -/
def wrapped (b : ℝ → ℝ) (v : ℝ → State) (r t : ℝ) : Angle :=
  (movie b v r t 2 : ℝ)

theorem wrapped_eq {b c : ℝ → ℝ} {v w : ℝ → State} {r t : ℝ} :
    wrapped b v r t = wrapped c w r t ↔
    ∃ n : ℤ, movie b v r t 2 - movie c w r t 2 = 2 * π * n :=
  Angle.angle_eq_iff_two_pi_dvd_sub

theorem quarter_irrational : Irrational (cos (π/4)) := by
  rw [cos_pi_div_four]
  simpa using irrational_sqrt_two.div_natCast (show (2:ℕ) ≠ 0 by decide)

private theorem no_common_turn {L x : ℝ} (hx : Irrational x)
    (h : ∃ n : ℤ, L = 2 * π * n) (k : ∃ m : ℤ, L * x = 2 * π * m) : L = 0 := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨m,hm⟩ := k
  by_cases hn : n = 0
  · simp [hn]
  rw [mul_assoc] at hm
  exact ((hx.intCast_mul hn).ne_int m (mul_left_cancel₀ (by positivity) hm)).elim

variable {b b' c g k : ℝ → ℝ} {T : ℝ} {v w : ℝ → State} {S : Set ℝ}

/-- The two wrapped heights may be read at different clocks. -/
theorem Covers.two_wrapped (cover : Covers S)
    (hv : Transverse b g (1/2) T 4 v) (hw : Transverse c k (1/2) T 4 w)
    (seen : SameSpeeds S T v w) {q τ υ : ℝ} (hq : q ∈ Icc (-π/2) (3*π/2))
    (irr : Irrational (cos q)) (hτ : τ ∈ Icc (1/2:ℝ) T) (hυ : υ ∈ Icc (1/2:ℝ) T)
    (first : wrapped b v 0 τ = wrapped c w 0 τ) (second : wrapped b v q υ = wrapped c w q υ) :
    ∀ r ∈ Icc (-π/2) (3*π/2), ∀ t ∈ Icc (1/2:ℝ) T, movie b v r t = movie c w r t := by
  rw [wrapped_eq] at first second
  have h0 : 0 ∈ Icc (-π/2) (3*π/2) := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  simp only [cover.height_gap hv hw seen h0 hτ,cos_zero,mul_one] at first
  simp only [cover.height_gap hv hw seen hq hυ] at second
  have zero := no_common_turn irr first second
  intro r hr t ht
  have z := cover.height_gap hv hw seen hr ht
  rw [zero,zero_mul] at z
  ext j
  fin_cases j
  · rfl
  · rfl
  · exact sub_eq_zero.mp z

/-- A single wrapped recording, even throughout the replay, can miss a
difference in the positions on the torus. -/
theorem one_wrapped (db : ∀ t, HasDerivAt b (b' t) t) (cb : Continuous b')
    (hv : Transverse b (b'+b) (1/2) T 4 v) (q : ℝ) :
    ∃ c c' : ℝ → ℝ, (∀ t, HasDerivAt c (c' t) t) ∧ Continuous c' ∧ c 0 = b 0 ∧
      (∀ t, 1/2 ≤ t → (c'+c) t = (b'+b) t) ∧ Transverse c (c'+c) (1/2) T 4 v ∧
      ∀ t ∈ Icc (1/2:ℝ) T, wrapped c v q t = wrapped b v q t ∧
        (wrapped c v 0 t ≠ wrapped b v 0 t ∨ wrapped c v (π/4) t ≠ wrapped b v (π/4) t) := by
  obtain ⟨L,ne,n,turn⟩ : ∃ L : ℝ, L ≠ 0 ∧ ∃ n : ℤ, L*cos q = 2 * π * n := by
    by_cases h : cos q = 0
    · exact ⟨1,one_ne_zero,0,by simp [h]⟩
    exact ⟨2*π/cos q,div_ne_zero (by positivity) h,1,by simp [div_mul_cancel₀ _ h]⟩
  obtain ⟨c,c',dc,cc,init,_,future,hw,gap⟩ := shift_movie db cb hv L
  refine ⟨c,c',dc,cc,init,fun t ht => (future t ht).2,hw,fun t ht => ?_⟩
  refine ⟨wrapped_eq.mpr ⟨n,(gap q t ht).trans turn⟩,?_⟩
  by_contra! h
  have a0 := wrapped_eq.mp h.1
  have a1 := wrapped_eq.mp h.2
  simp only [gap 0 t ht,cos_zero,mul_one] at a0
  simp only [gap (π/4) t ht] at a1
  exact ne (no_common_turn quarter_irrational a0 a1)

/-- Scaling the angle first forces arbitrarily late approximate returns. -/
theorem near_turns (x : ℝ) {ε : ℝ} (he : 0 < ε) (M : ℝ) :
    ∃ n : ℕ, M < (n:ℝ) ∧ ∃ m : ℤ, |(n:ℝ)*x - (m:ℝ)| < ε := by
  obtain ⟨d,hd⟩ := exists_nat_gt M
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
  have pos : 0 < N := by exact_mod_cast (show (0:ℝ) < N from lt_trans (by positivity) hN)
  obtain ⟨k,hk,_,bound⟩ := Real.exists_nat_abs_mul_sub_round_le (d*x) pos
  refine ⟨k*d, hd.trans_le (by exact_mod_cast Nat.le_mul_of_pos_left d hk), round (k*(d*x)), ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  apply bound.trans_lt
  rw [div_lt_iff₀ (by positivity), mul_comm]
  exact (div_lt_iff₀ he).mp (by linarith : 1 / ε < (N:ℝ) + 1)

/-- The circular readings can agree at zero and be arbitrarily close at
the second label while the lifted heights are arbitrarily far apart.
All speeds agree throughout the replay. -/
theorem wrapped_unbounded (db : ∀ t, HasDerivAt b (b' t) t) (cb : Continuous b')
    (hv : Transverse b (b'+b) (1/2) T 4 v) (q M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ c c' : ℝ → ℝ, (∀ t, HasDerivAt c (c' t) t) ∧ Continuous c' ∧ c 0 = b 0 ∧
      (∀ t, 1/2 ≤ t → (c'+c) t = (b'+b) t) ∧ Transverse c (c'+c) (1/2) T 4 v ∧
      ∃ m : ℤ, ∀ t ∈ Icc (1/2:ℝ) T, wrapped c v 0 t = wrapped b v 0 t ∧
        |movie c v q t 2 - movie b v q t 2 - 2*π*m| < ε ∧
        M < movie c v 0 t 2 - movie b v 0 t 2 := by
  have pos : 0 < 2*π := by positivity
  obtain ⟨n,large,m,close⟩ := near_turns (cos q) (div_pos he pos) (M/(2*π))
  obtain ⟨c,c',dc,cc,init,_,future,hw,gap⟩ := shift_movie db cb hv (2*π*n)
  refine ⟨c,c',dc,cc,init,fun t ht => (future t ht).2,hw,m,fun t ht => ?_⟩
  rw [wrapped_eq, gap 0 t ht,cos_zero,mul_one,gap q t ht]
  refine ⟨⟨n,by simp⟩,?_,(div_lt_iff₀' pos).mp large⟩
  rw [mul_assoc (2*π),← mul_sub,abs_mul,abs_of_pos pos]
  exact (lt_div_iff₀' pos).mp close

end
end APulso.Thread
