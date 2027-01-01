import APulso.TallySpectrum
import APulso.TallyFloorEnergy
import APulso.TallyWorkScales

/-! A score bound with minimum duration d controls outputs through
2N when dN² ≤ K². The price depends on K and the run. It is uniform
in the duration, the clock and the finite list of outputs. -/

namespace APulso.CutFlow
open Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure TerminalRows Real Set
noncomputable section

structure FloorSpectrum (u : ℝ → State) (r T d L K C : ℝ) : Prop where
  one : 1 ≤ C
  scale : 1 ≤ L
  tail : ∀ z ∈ Ico r T, ∀ N : ℝ, 1 ≤ N → d*N^2 ≤ K^2 → ∀ F : Finset Lattice,
    (∀ p ∈ F, N ≤ length p) → N * (∑ p ∈ F, ‖(u z).val p‖^2) ≤ C*L
  diss : ∀ x y, r ≤ x → x < y → y < T → d ≤ y-x →
    (∫ q in x..y, Brocot.slopeSize (u q)) ≤ C*L*√(y-x)
  work : ∀ z ∈ Ico r T, ∀ N : ℝ, 1 ≤ N → d*N^2 ≤ K^2 → ∀ F : Finset Lattice,
    (∀ p ∈ F, length p ≤ 2*N) → (∑ p ∈ F, |LineWork.work (u z) p|) ≤ C*L*√L*N
  clock : ∀ z ∈ Ico r T, ∀ N : ℝ, 1 ≤ N → d*N^2 ≤ K^2 → ∀ F : Finset Lattice,
    (∀ p ∈ F, length p ≤ 2*N) → (∑ p ∈ F, ‖bilinear (u z).val (u z).val p‖^2) ≤ C*L^2*N^3
  slope : ∀ z ∈ Ico r T, ∀ N : ℝ, 1 ≤ N → d*N^2 ≤ K^2 → ∀ F : Finset Lattice,
    (∀ p ∈ F, length p ≤ 2*N) →
      (∑ p ∈ F, ‖bilinear (u z).val (u z).val p‖^2) ≤ C*N*Brocot.slopeSize (u z)^2

variable {u g : ℝ → State} {s r T d L K C N : ℝ}

/-- Enlarge the tail constant by 4K to cover the input cutoff 4N. -/
theorem FloorEnergy.spectrum (h : FloorEnergy u r T d L C) (small : d ≤ 1) (ko : 1 ≤ K) :
    FloorSpectrum u r T d L K (360000*(4*K*C)^2) := by
  have co := h.one
  have cn := zero_le_one.trans co
  have ln := zero_le_one.trans h.scale
  have four : 1 ≤ 4*K := by linarith only [ko]
  have kc : K*C ≤ 4*K*C := mul_le_mul_of_nonneg_right (by linarith only [ko]) cn
  have co' := one_le_mul_of_one_le_of_one_le four co
  have big : K*C ≤ 360000*(4*K*C)^2 :=
    (kc.trans (le_self_pow₀ co' (by decide))).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  have grow := (le_mul_of_one_le_left cn ko).trans big
  have estimates (z) (hz : z ∈ Ico r T) (N) (no : 1 ≤ N) (fits : d*N^2 ≤ K^2) :=
    spectrum_of_tail_through (u z) co' h.scale no fun R ro le =>
      h.tail_scaled small four z hz R ro (by
        rcases le_total d 0 with dn|dp
        · exact (mul_nonpos_of_nonpos_of_nonneg dn (sq_nonneg _)).trans (sq_nonneg _)
        calc
          _ ≤ d*(4*N)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans ro) le 2) dp
          _ = 4^2*(d*N^2) := by ring
          _ ≤ 4^2*K^2 := mul_le_mul_of_nonneg_left fits (sq_nonneg _)
          _ = _ := (mul_pow ..).symm)
  refine ⟨co.trans grow,h.scale,?_,?_,?_,?_,?_⟩
  · exact fun z hz R ro fits F high => (h.tail_scaled small ko z hz R ro fits F high).trans
      (mul_le_mul_of_nonneg_right big ln)
  · exact fun x y rx xy yt long => (h.diss x y rx xy yt long).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right grow ln) (sqrt_nonneg _))
  · exact fun z hz N no fits F low => (estimates z hz N no fits F low).1
  · exact fun z hz N no fits F low => (estimates z hz N no fits F low).2.1
  · exact fun z hz N no fits F low => (estimates z hz N no fits F low).2.2

/-- The child may have a larger clock. Only its earlier interval must
be at least d long. -/
theorem FloorSpectrum.window {a t b L' C' : ℝ} {F : Finset Lattice}
    (h : FloorSpectrum u r T d L K C) (raise : L ≤ L') (grow : C ≤ C')
    (ra : r ≤ a) (early : a < t) (tb : t ≤ b) (bt : b < T) (long : d ≤ t-a)
    (no : 1 ≤ N) (fits : d*N^2 ≤ K^2) (low : ∀ p ∈ F, length p ≤ 2*N) :
    WindowBounds u a t b L' C' N F := by
  have cp := zero_lt_one.trans_le h.one
  have lp := zero_lt_one.trans_le h.scale
  have np := zero_lt_one.trans_le no
  have cp' := cp.trans_le grow
  have lp' := lp.trans_le raise
  refine ⟨h.one.trans grow,h.scale.trans raise,(h.diss a t ra early (tb.trans_lt bt) long).trans
    (by gcongr),?_,?_,?_⟩
  · intro x hx
    exact (h.slope x ⟨ra.trans hx.1,hx.2.trans_lt (tb.trans_lt bt)⟩ N no fits F low).trans
      (by gcongr)
  · intro y hy
    exact (h.clock y ⟨(ra.trans early.le).trans hy.1,hy.2.trans_lt bt⟩ N no fits F low).trans
      (by gcongr)
  · intro z hz
    refine (h.work z ⟨ra.trans hz.1,hz.2.trans_lt bt⟩ N no fits F low).trans ?_
    have twice : N ≤ 2*N := by linarith only [no]
    gcongr

variable {h P Q U V D : ℝ}

/-- The lower cutoff can pay for a tail of order P⁻². -/
theorem WorkScales.loss_floor (w : WorkScales u r T C h P Q U V D) :
    1 ≤ √h*P^2*Q := by
  have hp := sqrt_pos.mpr w.time
  have bp := zero_lt_one.trans_le w.band
  have size : 1 ≤ √h*P*√(P*U) := by
    apply le_of_mul_le_mul_left _ (mul_pos bp hp)
    rw [mul_one]
    refine ((le_div_iff₀ hp).mp w.narrow).trans_eq ?_
    rw [← w.balance]
    linear_combination -P*(P*U)*√(P*U) * sq_sqrt w.time.le
  have sq := one_le_pow₀ (n := 2) size
  rw [mul_pow,mul_pow,sq_sqrt bp.le] at sq
  refine sq.trans ?_
  calc
    _ = √h*P^2*(P*U*√h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp w.narrow) (by positivity)

theorem WorkScales.earlier_size (w : WorkScales u r T C h P Q U V D) :
    D ≤ 1 ∧ 1 ≤ Q/√V/√D := by
  have pp := zero_lt_one.trans_le w.frequency
  have vp := pos_of_mul_pos_left (zero_lt_one.trans_le w.reserve) (sqrt_nonneg _)
  have dp := w.lookback
  have root : V ≤ √V :=
    le_sqrt_of_sq_le (pow_le_of_le_one vp.le w.upper (by decide))
  have base : 1 ≤ P^2*√V := by
    have high : √P ≤ P := sqrt_le_iff.mpr ⟨pp.le,le_self_pow₀ w.frequency (by decide)⟩
    rw [mul_comm]
    exact w.reserve.trans (mul_le_mul root (high.trans (le_self_pow₀ w.frequency (by decide)))
      (sqrt_nonneg _) (sqrt_nonneg _))
  constructor
  · exact (le_mul_of_one_le_right dp.le base).trans_eq ((mul_assoc ..).symm.trans w.opening)
  have fit : √h*P ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_sqrt w.time.le,one_pow]
    exact w.lengths
  have qp : 1 ≤ Q*P := by
    have qn := (sqrt_nonneg _).trans w.scale
    refine w.loss_floor.trans ?_
    exact (le_of_eq (by ring)).trans (mul_le_of_le_one_left (mul_nonneg qn pp.le) fit)
  rw [one_le_div (sqrt_pos.mpr dp),le_div_iff₀ (sqrt_pos.mpr vp)]
  apply le_of_mul_le_mul_right _ pp
  refine le_trans ?_ qp
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,mul_pow,sq_sqrt dp.le,sq_sqrt vp.le,one_pow]
  exact (le_of_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left root (by positivity : 0 ≤ D*P^2)).trans_eq w.opening)

/-- Choose one constant before the four durations. Each clock controls
the same estimates, down to its own minimum duration. -/
theorem work_spectra (run : Run u g s T) (hr : r ∈ Ico s T) (co : 1 ≤ C) (ko : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {h P Q U V D : ℝ}, WorkScales u r T C h P Q U V D →
      FloorSpectrum u r T h (Q/√h) K B ∧
      FloorSpectrum u r T (1/P^2) (P*U) K B ∧
      FloorSpectrum u r T (1/P) (V*√P) K B ∧
      FloorSpectrum u r T D (Q/√V/√D) K B := by
  obtain ⟨A,ao,cap⟩ := floor_energy run hr
  have all {d L : ℝ} (small : d ≤ 1) (lo : 1 ≤ L) (clock : ClockFloor u r T d (C*L)) :=
    ((cap d (C*L) (one_le_mul_of_one_le_of_one_le co lo) clock).reweight co lo).spectrum small ko
  have large : 1 ≤ 4*K*(A*C) := one_le_mul_of_one_le_of_one_le
    (by linarith only [ko]) (one_le_mul_of_one_le_of_one_le ao co)
  refine ⟨360000*(4*K*(A*C))^2,
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ large),?_⟩
  intro h P Q U V D w
  have sq := one_le_pow₀ (n := 2) w.frequency
  have small := (le_mul_of_one_le_right w.time.le sq).trans w.lengths
  have last := w.earlier_size
  exact ⟨all small ((one_le_div (sqrt_pos.mpr w.time)).mpr w.scale) w.short,
    all (div_le_self zero_le_one sq) w.band w.cutoff,
    all (div_le_self zero_le_one w.frequency) w.reserve w.history,
    all last.1 last.2 w.earlier⟩

end
end APulso.CutFlow
