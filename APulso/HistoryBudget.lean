import APulso.TallyRows
import APulso.HistoryScale

/-! A finite tail of dissipation pays for the history tests. On the
early interval charge the omitted work against the height at the split.
On the late interval charge it against net loss. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Real

/-- The price of rejecting terms is uniform in the finite set of
outputs at or above N. -/
structure BandError (u : ℝ → State) (s T : ℝ) (R : Lattice → ℝ → ℝ) : Prop where
  nn : ∀ p x, 0 ≤ R p x
  cont : ∀ b ∈ Ico s T, ∀ p, ContinuousOn (R p) (Icc s b)
  price : ∃ M > 0, ∀ y ∈ Ico s T, ∀ N : ℝ, 1 ≤ N → ∀ F : Finset Lattice,
    (∀ p ∈ F, N ≤ length p) → √N * (∑ p ∈ F, R p y) ≤ M * Brocot.slopeSize (u y)

variable {u g : ℝ → State} {s r a t b T α γ σ C K L N ε c : ℝ}
    {R : Lattice → ℝ → ℝ} {F : Finset Lattice}

theorem BandError.integrable (cost : BandError u s T R)
    (sa : s ≤ a) (ab : a ≤ b) (bt : b < T) (p : Lattice) :
    IntervalIntegrable (R p) volume a b :=
  ((cost.cont b ⟨sa.trans ab,bt⟩ p).mono (Icc_subset_Icc_left sa)).intervalIntegrable_of_Icc ab

/-- Uniform in both endpoints and all the rows. One copy of the
integrated slope tends to zero, the other is bounded by the clock. -/
theorem BandError.late (cost : BandError u s T R) (run : Run u g s T)
    (hr : r ∈ Ico s T) (cp : 0 < C) (ep : 0 < ε) :
    ∃ z < T, ∀ b L : ℝ, b < T → ClockEnergy u r b L C →
      ∀ x y, z < x → r ≤ x → x < y → y ≤ b →
      ∀ N : ℝ, 1 ≤ N → ∀ F : Finset Lattice, (∀ p ∈ F, N ≤ length p) →
        N*(∑ p ∈ F, ∫ w in x..y, R p w)^2 ≤ ε*(L*√(y-x)) := by
  obtain ⟨M,mp,price⟩ := cost.price
  have cont := intervalIntegral.continuousOn_primitive_interval' run.slope_integrable right_mem_uIcc
  rw [uIcc_of_le run.lt.le] at cont
  have lim := (cont T (right_mem_Icc.mpr run.lt.le)).mono_left
    (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT run.lt))
  have tail : Tendsto (fun x => ∫ w in x..T, Brocot.slopeSize (u w)) (𝓝[<] T) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same,neg_zero,← intervalIntegral.integral_symm T]
      using lim.neg
  obtain ⟨z,zt,small⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (tail.eventually (gt_mem_nhds (by positivity : 0 < ε/(M^2*C))))
  refine ⟨z,zt,?_⟩
  intro b L bt cap x y zx rx xy yb N no F high
  have sx := hr.1.trans rx
  have yt := yb.trans_lt bt
  have each (p) (_ : p ∈ F) := cost.integrable sx xy.le yt p
  have sum : IntervalIntegrable (fun w => ∑ p ∈ F, R p w) volume x y := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  let Y w := Brocot.slopeSize (u w)
  have hi : IntervalIntegrable Y volume x T := run.slope_integrable.mono_set (by
    rw [uIcc_of_le run.lt.le,uIcc_of_le (xy.trans yt).le]
    exact Icc_subset_Icc_left sx)
  have lo : IntervalIntegrable Y volume x y := hi.mono_set (by
    rw [uIcc_of_le xy.le,uIcc_of_le (xy.trans yt).le]
    exact Icc_subset_Icc_right yt.le)
  have le := intervalIntegral.integral_mono_on xy.le (sum.const_mul (√N)) (lo.const_mul M)
    (fun w hw => price w ⟨sx.trans hw.1,hw.2.trans_lt yt⟩ N no F high)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum each] at le
  have nn : 0 ≤ ∫ w in x..y, Y w :=
    intervalIntegral.integral_nonneg xy.le fun _ _ => sq_nonneg _
  have near : (∫ w in x..y, Y w) ≤ ε/(M^2*C) :=
    (intervalIntegral.integral_mono_interval le_rfl xy.le yt.le
      (Eventually.of_forall fun _ => sq_nonneg _) hi).trans
      (small (show x ∈ Ico z T from ⟨zx.le,xy.trans yt⟩)).le
  have sqle := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _)
    (Finset.sum_nonneg fun p _ => intervalIntegral.integral_nonneg xy.le
      fun w _ => cost.nn p w)) le 2
  rw [mul_pow,sq_sqrt (zero_le_one.trans no),mul_pow, sq (∫ w in x..y, Y w)] at sqle
  apply sqle.trans
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul near (cap.diss x y rx xy yb) nn (by positivity)) (sq_nonneg M)).trans_eq ?_
  field_simp

private theorem pay_side {P M e Q z ρ : ℝ} (np : 0 < N) (ep : 0 < e)
    (zp : 0 ≤ z) (small : N*P^2 ≤ ρ*e^2*Q)
    (price : ρ*(M^2*Q) ≤ N*z^2) :
    M*P ≤ e*z := by
  apply le_of_sq_le_sq _ (mul_nonneg ep.le zp)
  apply le_of_mul_le_mul_left _ np
  calc
    _ = M^2*(N*P^2) := by ring
    _ ≤ M^2*(ρ*e^2*Q) := by gcongr
    _ = e^2*(ρ*(M^2*Q)) := by ring
    _ ≤ e^2*(N*z^2) := by gcongr
    _ = _ := by ring

/-- An earlier deletion spends a loss moment. A later deletion spends
net loss directly. We can set both tolerances before the dates. -/
theorem BandError.budgets (cost : BandError u s T R) (run : Run u g s T)
    (hr : r ∈ Ico s T) (cp : 0 < C) (sp : 0 < σ) (ap : 0 < α) (gp : 0 < γ)
    (kp : 0 < K) (cp' : 0 < c) :
    ∃ z < T, ∀ a t b L N Z D : ℝ, z < a → r ≤ a → a < t → t < b → b < T →
      ClockEnergy u r b L C → 1 ≤ N → 0 < Z → 0 < D →
      N^2*(b-t) ≤ K^2 → γ ≤ L*(b-t)*N^2 → Z ≤ L*√(b-t) →
      Paying α (L*√(b-t)) (b-t) N Z → D ≤ 2*Z → σ^2*D ≤ 4*C*L^2*N^3*(b-t)^2 →
      (t-a)*N^4*Z^4 ≤ (32*C*L*D/σ)^2 →
      ∀ F : Finset Lattice, (∀ p ∈ F, N ≤ length p) →
        D*(∑ p ∈ F, ∫ x in a..t, R p x) ≤ c*Z^2 ∧
        (∑ p ∈ F, ∫ y in t..b, R p y) ≤ c*Z := by
  have op := octavePrice_pos ap sp cp
  have one : 0 < octavePrice α σ C * σ / (32*C) := by positivity
  have two := laterPrice_pos ap gp kp
  obtain ⟨x,xt,early⟩ := cost.late run hr cp (mul_pos one (sq_pos_of_pos cp'))
  obtain ⟨y,yt,late⟩ := cost.late run hr cp (mul_pos two (sq_pos_of_pos cp'))
  refine ⟨max x y,max_lt xt yt,?_⟩
  intro a t b L N Z D za ra at' tb bt cap no zp dp high low cheap pay coarse fine delay F band
  have np := zero_lt_one.trans_le no
  have lp := zero_lt_one.trans_le cap.scale
  have hp := sub_pos.mpr tb
  have price := octave_lower ap sp cp hp lp np zp dp pay coarse fine
  have left := earlier_price sp cp hp lp np zp dp (sub_nonneg.mpr at'.le) cheap price delay op
  have right := later_price ap gp kp hp cap.scale np zp high low pay
  constructor
  · apply pay_side np cp' (sq_nonneg _)
      (early b L bt cap a t ((le_max_left ..).trans_lt za) ra at' tb.le N no F band)
    rw [← pow_mul,← mul_assoc (D^2)]
    exact left
  · have endCost := late b L bt cap t b (((le_max_right ..).trans_lt za).trans at')
      (ra.trans at'.le) tb le_rfl N no F band
    simpa only [one_mul] using pay_side (M := 1) np cp' zp.le endCost
      (by simpa only [one_pow,one_mul] using right)

end
end APulso.CutFlow
