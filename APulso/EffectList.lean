import APulso.Incoming

/-! The same convolution of squared amplitudes bounds incoming terms
and outgoing effects, even on a list chosen with the pair in view. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Toromi.GlobalControl Finset
open scoped InnerProductSpace
noncomputable section

theorem effect_bound (u : State) (k : Lattice) {f : Coeffs} (hf : admissible f) (q : Lattice) :
    |effect u k f q| ≤
      profile 1 u.val q * ‖f k‖ * (‖u.val (k-q)‖ + ‖u.val (-k-q)‖) := by
  let v := pairStep k hf
  have h : LocalH3.envelope v.val u.val q ≤
      ‖f k‖ * (‖u.val (k-q)‖ + ‖u.val (-k-q)‖) := by
    unfold LocalH3.envelope
    have out (p : Lattice) (hp : p ∉ (Rows.pair k).keys) :
        ‖v.val p‖ * ‖u.val (q-p)‖ = 0 := by
      change ‖pairPart k f p‖ * _ = _
      simp [pairPart,hp]
    rw [tsum_eq_sum out]
    have term (p : Lattice) (hp : p ∈ (Rows.pair k).keys) :
        ‖v.val p‖ * ‖u.val (q-p)‖ = ‖f p‖ * ‖u.val (p-q)‖ := by
      change ‖pairPart k f p‖ * _ = _
      rw [pairPart,if_pos hp,← neg_sub p q,mirror_norm u.property.1]
    rw [sum_congr rfl term,mul_add]
    change (∑ p ∈ ({k,-k} : Finset Lattice), _) ≤ _
    by_cases hz : k = -k
    · rw [← hz,pair_eq_singleton,sum_singleton]
      exact le_add_of_nonneg_right (by positivity)
    · rw [sum_pair hz,mirror_norm hf]
  have p := (paired_mode v u q).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have l : 0 ≤ length q := norm_nonneg _
  rw [effect,profile,pow_one]
  split
  · rw [abs_zero]; positivity
  · refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
    exact (mul_le_mul_of_nonneg_left p (norm_nonneg _)).trans_eq (by ring)

theorem effect_list (u : State) (k : Lattice) {f : Coeffs} (hf : admissible f)
    (S : Finset Lattice) :
    (∑ q ∈ S, |effect u k f q|) ^ 2 ≤ 4 * S.card * ‖f k‖ ^ 2 * inputSquares u k := by
  let a (p q : Lattice) := profile 1 u.val q ^ 2 * ‖u.val (p-q)‖ ^ 2
  have each (q : Lattice) :
      effect u k f q ^ 2 ≤ 2 * ‖f k‖ ^ 2 * (a k q + a (-k) q) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (effect_bound u k hf q) 2
    rw [sq_abs,mul_pow] at h
    apply h.trans
    have b (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
    apply (mul_le_mul_of_nonneg_left (b _ _) (sq_nonneg _)).trans
    unfold a
    exact le_of_eq (by ring)
  apply (abs_list (effect u k f) S).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := S) fun q _ => each q)
    (Nat.cast_nonneg _)).trans
  rw [← mul_sum,sum_add_distrib]
  have h : (∑ q ∈ S, a k q) + (∑ q ∈ S, a (-k) q) ≤ inputSquares u k + inputSquares u k := by
    apply add_le_add (inputSquares_bound u k S)
    exact (inputSquares_bound u (-k) S).trans_eq (inputSquares_neg u k)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (Nat.cast_nonneg _)).trans
  exact le_of_eq (by ring)

/-- The omitted pair may be known before anyone chooses which rows to observe. -/
def Spread (u : State) (k : Lattice) (N : ℕ) (L : ℝ) : Prop :=
  4 * L ^ 2 * N * inputSquares u k < length k ^ 2 * gain u k

namespace Spread
variable {u : State} {k : Lattice} {N : ℕ} {L : ℝ} (h : Spread u k N L)
include h

theorem grows : 0 < gain u k := by
  have := inputSquares_nn u k
  exact pos_of_mul_pos_right (show 0 < length k ^ 2 * gain u k from
    lt_of_le_of_lt (by positivity) h) (sq_nonneg _)

theorem work : 0 < motionWork u k := by
  have := inputSquares_nn u k
  rw [motionWork_gain]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (lt_of_le_of_lt (by positivity) h)

omit h in
theorem motion_large : length k ^ 2 * gain u k ≤ motionWork u k := by
  rw [motionWork_gain]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem input_large : length k ^ 2 * gain u k ≤ ‖bilinear u.val u.val k‖ ^ 2 := by
  have w : 0 < rowWork u k := h.grows.trans_le (sub_le_self _ (by positivity))
  exact motion_large.trans (sub_le_self _ (mul_nonneg (sq_nonneg _) w.le))

theorem interference : 4 * L ^ 2 * N * inputSquares u k < ‖bilinear u.val u.val k‖ ^ 2 :=
  lt_of_lt_of_le h h.input_large

theorem receives (S : Finset Lattice) (hn : S.card ≤ N) :
    2 * L * (∑ q ∈ S, ‖incoming u k q‖) < ‖bilinear u.val u.val k‖ := by
  have := inputSquares_nn u k
  have b := (incoming_list u k S).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) this)
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [mul_pow,mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans_lt
    (by rw [← mul_assoc]; exact h.interference)

theorem small_list {f : Coeffs} (hf : admissible f) {W : ℝ} (d : ‖f k‖ ^ 2 ≤ W)
    (large : length k ^ 2 * gain u k ≤ W) (S : Finset Lattice) (hn : S.card ≤ N) :
    L * (∑ q ∈ S, |effect u k f q|) < W := by
  have c := inputSquares_nn u k
  have small : 4 * L ^ 2 * N * inputSquares u k < W := lt_of_lt_of_le h large
  have p : 0 < W := lt_of_le_of_lt (by positivity) small
  apply lt_of_pow_lt_pow_left₀ 2 p.le
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (effect_list u k hf S) (sq_nonneg L)).trans_lt
  calc
    _ ≤ L ^ 2 * (4 * N * W * inputSquares u k) := by gcongr
    _ = 4 * L ^ 2 * N * inputSquares u k * W := by ring
    _ < _ := by rw [sq W]; exact mul_lt_mul_of_pos_right small p

theorem sends (S : Finset Lattice) (hn : S.card ≤ N) :
    L * (∑ q ∈ S, |motionEffect u k q|) < motionWork u k := by
  apply h.small_list (field_legal u) _ motion_large S hn
  rw [motionWork_gain]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) h.grows.le)

theorem sends_input (S : Finset Lattice) (hn : S.card ≤ N) :
    L * (∑ q ∈ S, |effect u k (bilinear u.val u.val) q|) < ‖bilinear u.val u.val k‖ ^ 2 :=
  h.small_list (nonlinear_legal u) le_rfl h.input_large S hn

theorem outside (hL : 1 ≤ L) (S : Finset Lattice) (hn : S.card ≤ N) :
    ∃ q ∉ S, motionEffect u k q < 0 := by
  have small := h.sends S hn
  have b := motionEffect_sum u k
  by_contra! no
  have mask : HasSum (fun q => if q ∈ S then -|motionEffect u k q| else 0)
      (∑ q ∈ S, -|motionEffect u k q|) := by
    have a := hasSum_sum (s := S) (fun q _ => hasSum_ite_eq q (-|motionEffect u k q|))
    simpa only [sum_ite_eq] using a
  have lower := hasSum_le (by
    intro q
    split
    · exact neg_abs_le _
    · exact no q ‹_›) mask b
  rw [sum_neg_distrib] at lower
  have p := h.work
  nlinarith only [lower,small,p,mul_le_mul_of_nonneg_right hL
    (show 0 ≤ ∑ q ∈ S, |motionEffect u k q| by positivity)]

end Spread
end
end APulso.Brocot
