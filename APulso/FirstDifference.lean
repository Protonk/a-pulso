import APulso.OneClock
import APulso.StripBound

/-! A first one-sided difference is visible at one clock. The difference
can be arbitrarily small or flat at its onset and may oscillate later. -/

namespace APulso.Nine
open Toromi.SuccessorProcedure Set Filter Spread
open scoped Topology
noncomputable section

variable {a b : ℝ → ℝ} {s B d H : ℝ}

/-- A wide enough strip leaves the early source more effective
transfer time than is available to the late source on the full lattice. -/
theorem Spread.head_start (s H : ℝ) (Bd : B < d) :
    ∃ M : ℕ, 1 < (M:ℝ) ∧ clock s d H < retention M * clock s B H := by
  have good : clock s d H < clock s B H := by
    unfold clock
    gcongr
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (clock s B H / (clock s B H - clock s d H)))
  obtain ⟨m,h⟩ := max_lt_iff.mp hM
  refine ⟨M,m,?_⟩
  have p : 0 < (M:ℝ) := by linarith
  rw [retention, div_mul_eq_mul_div, lt_div_iff₀ p]
  linarith [(div_lt_iff₀ (sub_pos.mpr good)).mp h]

private theorem eventually_larger {X Y C : ℝ} (z : 0 ≤ X) (xy : X < Y) (c : 0 < C) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * X^n < C * Y^n := by
  have p := z.trans_lt xy
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg z p.le) ((div_lt_one p).mpr xy)).const_mul K
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_lt_const c] with n hn
  rwa [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos p n)] at hn

/-- The earlier of two nonnegative inputs dominates every sufficiently
high pair of transfer orders, regardless of the size of the later one. -/
theorem Spread.early_wins (ca : Continuous a) (cb : Continuous b)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (sB : s < B) (Bd : B < d) (dh : d ≤ H)
    (hit : ∃ x ∈ Icc s B, 0 < a x) (late : EqOn b 0 (Icc s d)) :
    ∀ᶠ n : ℕ in atTop, pair b s n 1 H < pair a s n 1 H := by
  obtain ⟨M,hM,gap⟩ := head_start s H Bd
  obtain ⟨c,hc,hc'⟩ := early_bound ca ha sB (Bd.le.trans dh) hit hM
  obtain ⟨K,hK⟩ := late_bound cb hb (sB.trans Bd).le dh late M
  let D := Real.exp ((1+(M:ℝ)^2)*(B-H))
  have pt : 0 < tent M 1 := by simpa [tent] using hM
  have pos : 0 < D * c * tent M 1 := by unfold D; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_larger (clock_nonneg s dh) gap pos K)
  apply eventually_atTop.2
  refine ⟨M+N,fun k hk => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ k by omega)
  apply (hK n 1 H (right_mem_Icc.mpr dh)).trans_lt
  apply lt_of_lt_of_le _ (hc' n 1 H (right_mem_Icc.mpr (Bd.le.trans dh)))
  have eq := hN n (by omega)
  rw [mul_pow] at eq
  unfold volumeTerm
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_lt_div_of_pos_right _ (by positivity)
  unfold D at eq
  linarith only [eq]

/-- A one-sided beginning forces *every* sufficiently high even transfer
order in the readout row to have the same strict sign. -/
theorem high_orders_positive (ca : Continuous a) (dh : d ≤ H)
    (pos : ∀ x ∈ Icc s d, 0 ≤ a x) (hit : ∃ x ∈ Ico s d, 0 < a x) :
    ∀ᶠ n : ℕ in atTop, 0 < order a s (2*n) 1 H := by
  let p := fun x => max (a x) 0
  let q := fun x => max (-a x) 0
  have cp : Continuous p := ca.max continuous_const
  have cq : Continuous q := ca.neg.max continuous_const
  have hp (x) : 0 ≤ p x := le_max_right _ _
  have hq (x) : 0 ≤ q x := le_max_right _ _
  have diff : a = p-q := by
    funext x
    simp only [p,q,Pi.sub_apply]
    rcases le_total (a x) 0 with h|h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  obtain ⟨x,hx,h⟩ := hit
  obtain ⟨B,xB,Bd⟩ := exists_between hx.2
  have phit : ∃ y ∈ Icc s B, 0 < p y :=
    ⟨x, ⟨hx.1,xB.le⟩, h.trans_le (le_max_left _ _)⟩
  have zero : EqOn q 0 (Icc s d) :=
    fun y hy => max_eq_right (neg_nonpos.mpr (pos y hy))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (early_wins cp cq hp hq (hx.1.trans_lt xB) Bd dh phit zero)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hi := hN (2*n) (by omega)
  rw [pair, pair, order_parity p s (2*n+1) 1 (by omega), order_parity q s (2*n+1) 1 (by omega),
      add_zero, add_zero] at hi
  rw [diff, order_sub cp cq]
  exact sub_pos.mpr hi

/-- At a single terminal clock, all sufficiently small nonzero kicks
separate profiles with a one-sided first difference. -/
theorem first_difference {u v : ℝ → ℝ → State}
    (ca : Continuous a) (cb : Continuous b) (dh : d ≤ H)
    (dom : ∀ x ∈ Icc s d, b x ≤ a x) (hit : ∃ x ∈ Ico s d, b x < a x)
    (hu : ∀ᶠ ε in 𝓝[≠] (0:ℝ), RowSystem (change (u ε) a ε) a ε s H)
    (hv : ∀ᶠ ε in 𝓝[≠] (0:ℝ), RowSystem (change (v ε) b ε) b ε s H) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), test (u ε H) ≠ test (v ε H) := by
  have st : s ≤ H := by
    obtain ⟨x,hx,_⟩ := hit
    exact hx.1.trans (hx.2.le.trans dh)
  have high := high_orders_positive (ca.sub cb) dh (fun x hx => sub_nonneg.mpr (dom x hx))
    (hit.imp (fun x hx => ⟨hx.1,sub_pos.mpr hx.2⟩))
  obtain ⟨n,hn⟩ := high.exists
  apply not_frequently.mp
  exact fun eq => hn.ne' ((one_clock_iff ca cb st hu hv).mp eq n)

end
end APulso.Nine
