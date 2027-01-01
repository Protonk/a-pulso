import APulso.CutOutMatched
import APulso.CutMatchedMeasure

/-! Counting the same finite list through a time interval.
A missed endpoint forces a fixed cost in the integral of the
squared matched rate on arbitrarily late disjoint intervals. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open TerminalRows TerminalJoin Filter Set MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r t b K : ℝ}

/-- The positive part of a net loss costs at most the integrated
positive outward rate. Use one list throughout the interval. -/
private theorem peak_le_integral (run : Run u g s T) (st : s ≤ t) (tb : t ≤ b)
    (bt : b < T) (r : ℝ) (F : Finset Lattice) :
    IntervalIntegrable (fun q => ∑ p ∈ F, max (out (u q) {p}) 0) volume t b ∧
    (∑ p ∈ F, peakRow u r t b p) ≤ ∫ q in t..b, ∑ p ∈ F, max (out (u q) {p}) 0 := by
  have arc := (run.arc b ⟨st.trans tb,bt⟩).restrict st le_rfl
  have c (p : Lattice) : ContinuousOn (fun q => out (u q) {p}) (Icc t b) := by
    simp only [out,Finset.sum_singleton]
    exact (((OutputMass.row_cont arc.regular p).inner (𝕜 := ℝ)
      (PairDuhamel.nonlinear_cont arc p)).const_mul 2).neg
  let f (p : Lattice) (q : ℝ) := max (out (u q) {p}) 0
  have each (p) (_ : p ∈ F) : IntervalIntegrable (f p) volume t b :=
    ((c p).sup continuousOn_const).intervalIntegrable_of_Icc tb
  constructor
  · exact (continuousOn_finsetSum F fun p _ => (c p).sup continuousOn_const).intervalIntegrable_of_Icc tb
  rw [intervalIntegral.integral_finsetSum each]
  refine Finset.sum_le_sum fun p hp => (peakRow_le ..).trans (max_le ?_ ?_)
  · exact intervalIntegral.integral_mono_on tb ((c p).intervalIntegrable_of_Icc tb)
      (each p hp) (fun _ _ => le_max_left _ _)
  · exact intervalIntegral.integral_nonneg tb fun _ _ => le_max_right _ _

/-- Compare against any constant λ. This is the integrated inequality
2λm ≤ m² + λ² with the uniform price K of the four tests. -/
private theorem square_price (run : Run u g s T) (hr : r ∈ Ico s T)
    (rt : r < t) (tb : t ≤ b) (bt : b < T) (F : Finset Lattice)
    (cap : ∀ q ∈ Ioo r T, ∀ A : Finset Lattice,
      (∑ p ∈ A, max (out (u q) {p}) 0) ≤ (∑ p ∈ A, matched u g r q p) + K)
    (sm : IntervalIntegrable (fun q => (∑ p ∈ F, matched u g r q p)^2) volume t b)
    {L : ℝ} (pos : 0 < L) :
    2*L * (∑ p ∈ F, peakRow u r t b p) ≤
      (∫ q in t..b, (∑ p ∈ F, matched u g r q p)^2) + (L^2 + 2*L*K)*(b-t) := by
  obtain ⟨int,low⟩ := peak_le_integral run (hr.1.trans rt.le) tb bt r F
  have cmp := intervalIntegral.integral_mono_on tb (int.const_mul (2*L))
    (sm.add (intervalIntegrable_const (c := L^2 + 2*L*K))) (fun q hq => by
      have le := cap q ⟨rt.trans_le hq.1,hq.2.trans_lt bt⟩ F
      linarith only [mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 2*L),
        sq_nonneg ((∑ p ∈ F, matched u g r q p) - L)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add sm intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-t)] at cmp
  exact (mul_le_mul_of_nonneg_left low (by positivity)).trans cmp

/-- Keep a quarter of the time in reserve. -/
def quarterLeft (T t : ℝ) : ℝ := T - (T-t)/4

theorem quarterLeft_dates (lt : t < T) : t < quarterLeft T t ∧ quarterLeft T t < T := by
  unfold quarterLeft
  constructor <;> linarith

private theorem root_drop_quarter (lt : t < T) :
    Real.sqrt (T-t) - Real.sqrt (T-quarterLeft T t) = Real.sqrt (T-t) / 2 := by
  rw [quarterLeft,sub_sub_cancel,Real.sqrt_div (sub_nonneg.mpr lt.le),
    show Real.sqrt 4 = 2 by norm_num]
  ring

private theorem pay_square {ε ρ d P I : ℝ} (he : 0 < ε) (hp : 0 < ρ) (kn : 0 ≤ K)
    (short : d ≤ ρ^2) (small : K*ρ ≤ ε/4) (big : ε*(ρ/2) < P)
    (cost : ∀ L : ℝ, 0 < L → 2*L*P ≤ I+(L^2 + 2*L*K)*d) :
    (ε/4)^2 < I := by
  let L := ε/4/ρ
  have pos : 0 < L := by unfold L; positivity
  have eq : L*ρ = ε/4 := div_mul_cancel₀ _ hp.ne'
  have price : 2*L*P ≤ I+(L^2 + 2*L*K)*ρ^2 :=
    (cost L pos).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left short (by positivity)))
  rw [show (L^2 + 2*L*K)*ρ^2 = (L*ρ)^2 + 2*(L*ρ)*(K*ρ) by ring,eq] at price
  have grow := mul_lt_mul_of_pos_left big (by positivity : 0 < 2*L)
  rw [show 2*L*(ε*(ρ/2)) = ε*(L*ρ) by ring,eq] at grow
  linarith only [price,grow,mul_le_mul_of_nonneg_left small he.le]

/-- At one of the dates in (154), use just the interval from t
until a quarter of the remaining time is left. -/
private theorem square_of_peak (run : Run u g s T) (hr : r ∈ Ico s T)
    (rt : r < t) (lt : t < T) (F : Finset Lattice) {ε : ℝ}
    (he : 0 < ε) (kn : 0 ≤ K) (small : K * Real.sqrt (T-t) ≤ ε/4)
    (cap : ∀ q ∈ Ioo r T, ∀ A : Finset Lattice,
      (∑ p ∈ A, max (out (u q) {p}) 0) ≤ (∑ p ∈ A, matched u g r q p) + K)
    (sm : IntervalIntegrable (fun q => (∑ p ∈ F, matched u g r q p)^2) volume t (quarterLeft T t))
    (high : ∀ b, t < b → b < T →
      ε * (Real.sqrt (T-t) - Real.sqrt (T-b)) < ∑ p ∈ F, peakRow u r t b p) :
    (ε/4)^2 < ∫ q in t..quarterLeft T t, (∑ p ∈ F, matched u g r q p)^2 := by
  obtain ⟨tb,bt⟩ := quarterLeft_dates lt
  have big := high _ tb bt
  rw [root_drop_quarter lt] at big
  exact pay_square he (Real.sqrt_pos.mpr (sub_pos.mpr lt)) kn
    (by rw [Real.sq_sqrt (sub_nonneg.mpr lt.le)]; exact sub_le_sub bt.le le_rfl)
    small big (fun _ hL => square_price run hr rt tb.le bt F cap sm hL)

/-- The list precedes the erasures. Keep the remaining keys fixed
throughout the integral, retesting the signs at each date. -/
theorem matched_square_blocks (run : Run u g s T) {c : ℝ} (hc : 0 < c)
    (high : ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (T-t) * Brocot.slopeSize (u t))
    (hr : r ∈ Ico s T) (R : ℝ) :
    ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
      ∀ H : Finset Lattice, H.card * Real.sqrt (T-t) ≤ R →
        (c/64000)^2 < ∫ q in t..quarterLeft T t, (∑ p ∈ F \ H, matched u g r q p)^2 := by
  obtain ⟨K,kn,cap⟩ := out_matched_bound run hr
  let ε := c/1000/16
  have he : 0 < ε := by unfold ε; positivity
  have lim : Tendsto (fun t => K * Real.sqrt (T-t)) (𝓝[<] T) (𝓝 0) := by
    have idt : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    simpa using (idt.const_sub T).sqrt.const_mul K
  have small := lim.eventually (gt_mem_nhds (by positivity : 0 < ε/4))
  refine ((witness_bound_of_slope run hc high r hr R).and_eventually small).mono ?_
  rintro t ⟨⟨rt,lt,F,all⟩,late⟩
  refine ⟨rt,lt,F,fun H budget => ?_⟩
  obtain ⟨tb,bt⟩ := quarterLeft_dates lt
  rw [show c/64000 = ε/4 by unfold ε; ring]
  exact square_of_peak run hr rt lt _ he kn late.le cap
    (matched_sum_sq_integrable run hr rt.le tb.le bt _) (all H budget)

/-- If the scaled slope tends to infinity, a single such interval
can cost more than any prescribed amount. -/
theorem matched_square_large (run : Run u g s T)
    (high : Tendsto (fun t => Real.sqrt (T-t) * Brocot.slopeSize (u t)) (𝓝[<] T) atTop)
    (hr : r ∈ Ico s T) (R B : ℝ) :
    ∃ᶠ t in 𝓝[<] T, r < t ∧ t < T ∧ ∃ F : Finset Lattice,
      ∀ H : Finset Lattice, H.card * Real.sqrt (T-t) ≤ R →
        B < ∫ q in t..quarterLeft T t, (∑ p ∈ F \ H, matched u g r q p)^2 := by
  let c := (|B|+1)*64000
  have big : B < (c/64000)^2 := by
    rw [show c/64000 = |B|+1 by unfold c; ring]
    nlinarith only [sq_nonneg |B|,abs_nonneg B,le_abs_self B]
  refine (matched_square_blocks run (by unfold c; positivity : 0 < c)
    (high.eventually (eventually_ge_atTop c)) hr R).mono ?_
  rintro t ⟨rt,lt,F,all⟩
  exact ⟨rt,lt,F,fun H budget => big.trans (all H budget)⟩

end
end APulso.CutFlow
