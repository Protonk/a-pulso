import APulso.TallyClock
import APulso.TallyEstimates

/-! The clock controls the energy on any finite selection of high rows.
Maximize this energy on a closed prefix, then look back one diffusion
time from the maximum. If the score bound is flat below duration d,
use only diffusion times and integration intervals of length at least d.
Setting d = 0 recovers the estimate on every subinterval. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r b d L A B : ℝ}

/-- Pay for the energy increase and one copy of heat on a finite list.
The other copy in the balance absorbs the force pairing. -/
private def HeatBound (u : ℝ → State) (r b d M : ℝ) : Prop :=
  ∀ x y, r ≤ x → x ≤ y → y ≤ b → ∀ F : Finset Lattice, (∀ p ∈ F, 1 ≤ length p) →
    (∑ p ∈ F, ‖(u y).val p‖^2) + (∫ q in x..y, ∑ p ∈ F, profile 1 (u q).val p^2) ≤
    (∑ p ∈ F, ‖(u x).val p‖^2) + M * max (√d) (√(y-x))

private theorem heat_of_clock (run : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ b ∈ Ico r T, ∀ d L : ℝ, 1 ≤ L →
      (∀ x y, r ≤ x → x < y → y ≤ b → score u x y ≤ L * max (√d) (√(y-x))) →
      HeatBound u r b d (A*L) := by
  obtain ⟨K,kn,force⟩ := force_squares run
  refine ⟨K*√(T-s)+1,le_add_of_nonneg_left (by positivity),?_⟩
  intro b hb d L one clk x y rx xy yb F high
  have lp := zero_lt_one.trans_le one
  rcases xy.eq_or_lt with eq|lt
  · rw [eq,intervalIntegral.integral_same,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  have sx := hr.1.trans rx
  have sy := sx.trans_lt lt
  have yt := yb.trans_lt hb.2
  have h := attained_prefix run ⟨sy,yt⟩
  have each (p) (_ : p ∈ F) : IntervalIntegrable (fun q => profile 1 (u q).val p^2)
      volume x y := by
    simpa only [Finset.sum_singleton] using heat_integrable h ⟨sx,lt⟩ {p}
  have cost := Finset.sum_le_sum (s := F) (fun p hp =>
    gain_row h ⟨sx,lt⟩ p zero_le_one (one_le_pow₀ (high p hp)))
  rw [h.trace_eq (v := u) (fun _ _ => rfl) (run.arc y ⟨sy.le,yt⟩)] at cost
  simp only [one_mul,Finset.sum_add_distrib] at cost
  rw [intervalIntegral.integral_finsetSum each]
  have work := ((gains h ⟨sx,lt⟩).sum_le_tsum F (fun _ _ => gain_nn ..)).trans
    (clk x y rx lt yb)
  have charge : K*(y-x) ≤ K*√(T-s)*L*max (√d) (√(y-x)) := by
    calc
      _ = K*√(y-x)*√(y-x) := by rw [mul_assoc,mul_self_sqrt (sub_nonneg.mpr xy)]
      _ ≤ _ := mul_le_mul
        ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sub_le_sub yt.le sx)) kn).trans
          (le_mul_of_one_le_right (by positivity) one)) (le_max_right ..) (sqrt_nonneg _) (by positivity)
  linarith only [cost,work,(force x y sx xy yt.le F).trans charge]

private theorem key_of_high {R : ℝ} (rp : 0 < R) {p : Lattice} (high : R ≤ length p) :
    1 ≤ length p := by
  apply frequency_gap
  rintro rfl
  simpa [length,vector] using rp.trans_le high

/-- At a maximum either we can see the initial date, or the previous
R⁻² units contain a full copy of the maximum less its allowed increase. -/
private theorem tail_of_heat (run : Run u g s T) (hr : r ∈ Ico s T)
    (hb : b ∈ Ico r T) (one : 1 ≤ L) (an : 0 ≤ A) (heat : HeatBound u r b d (A*L))
    (t : ℝ) (ht : t ∈ Icc r b) (R : ℝ) (rp : 0 < R) (fits : d ≤ 1/R^2) (F : Finset Lattice)
    (high : ∀ p ∈ F, R ≤ length p) :
    R * (∑ p ∈ F, ‖(u t).val p‖^2) ≤ (Brocot.slopeSize (u r)+2*A)*L := by
  let E (z : ℝ) := ∑ p ∈ F, ‖(u z).val p‖^2
  let Y (z : ℝ) := ∑ p ∈ F, profile 1 (u z).val p^2
  have arc := (run.arc b ⟨hr.1.trans hb.1,hb.2⟩).restrict hr.1 le_rfl
  have c : ContinuousOn E (Icc r b) :=
    continuousOn_finsetSum F fun p _ => (OutputMass.row_cont arc.regular p).norm.pow 2
  obtain ⟨y,hy,peak⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ c
  have keys (p) (hp : p ∈ F) := key_of_high rp (high p hp)
  have lp := zero_lt_one.trans_le one
  let D := A*L/R
  have price : R*D = A*L := mul_div_cancel₀ _ rp.ne'
  have budget (z) (rz : r ≤ z) (zy : z ≤ y) (short : y-z ≤ 1/R^2) :
      E y + (∫ q in z..y, Y q) ≤ E z + D := by
    have root : max (√d) (√(y-z)) ≤ 1/R := max_le
      (sqrt_le_iff.mpr ⟨by positivity,by rwa [one_div_pow]⟩)
      (sqrt_le_iff.mpr ⟨by positivity,by rwa [one_div_pow]⟩)
    refine (heat z y rz zy hy.2 F keys).trans (add_le_add le_rfl ?_)
    simpa only [mul_one_div,D] using mul_le_mul_of_nonneg_left root
      (mul_nonneg an lp.le)
  have floor' (z) (rz : r ≤ z) (zy : z ≤ y) (short : y-z ≤ 1/R^2) :
      E y - D ≤ E z := by
    have nn : 0 ≤ ∫ q in z..y, Y q := intervalIntegral.integral_nonneg zy
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [nn,budget z rz zy short]
  refine (mul_le_mul_of_nonneg_left (show E t ≤ E y from peak ht) rp.le).trans ?_
  have init : Brocot.slopeSize (u r) ≤ Brocot.slopeSize (u r)*L :=
    le_mul_of_one_le_right (sq_nonneg _) one
  rcases le_total (y-r) (1/R^2) with short|long
  · have start : R*E r ≤ Brocot.slopeSize (u r) :=
      (mul_le_mul_of_nonneg_right ((le_max_right 1 R).trans
        (le_self_pow₀ (le_max_left ..) (by decide : 2 ≠ 0)))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (high_energy_le_slope _
          (zero_le_one.trans (le_max_left ..)) F (fun p hp => max_le (keys p hp) (high p hp)))
    linarith only [mul_le_mul_of_nonneg_left (floor' r le_rfl hy.1 short) rp.le,
      start.trans init,price,mul_nonneg an lp.le]
  let x := y-1/R^2
  have rx : r ≤ x := by unfold x; linarith only [long]
  have xy : x < y := sub_lt_self _ (by positivity)
  have len : y-x = 1/R^2 := sub_sub_cancel ..
  have integ : IntervalIntegrable Y volume x y :=
    heat_integrable (attained_prefix run ⟨hr.1.trans_lt (rx.trans_lt xy),hy.2.trans_lt hb.2⟩)
      ⟨hr.1.trans rx,xy⟩ F
  have pay := intervalIntegral.integral_mono_on xy.le
    (intervalIntegrable_const (c := R^2*(E y-D))) integ (fun z hz => by
      have low := floor' z (rx.trans hz.1) hz.2 ((sub_le_sub_left hz.1 y).trans_eq len)
      refine (mul_le_mul_of_nonneg_left low (sq_nonneg _)).trans ?_
      unfold E Y
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [profile,pow_one,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rp.le (high p hp) 2) (sq_nonneg _))
  rw [intervalIntegral.integral_const,smul_eq_mul,len,← mul_assoc,one_div_mul_cancel
    (pow_ne_zero 2 rp.ne'),one_mul] at pay
  have top : E x ≤ E y := peak ⟨rx,xy.le.trans hy.2⟩
  have small : E y ≤ 2*D := by linarith only [pay,budget x rx xy.le len.le,top]
  linarith only [mul_le_mul_of_nonneg_left small rp.le,price,
    (show 0 ≤ Brocot.slopeSize (u r) from sq_nonneg _).trans init]

/-- Split at the frequency whose diffusion time equals the duration.
On long intervals this frequency can be below one. -/
private theorem diss_of_tail (run : Run u g s T) (hr : r ∈ Ico s T)
    (hb : b ∈ Ico r T) (one : 1 ≤ L) (bn : 0 ≤ B) (heat : HeatBound u r b d (A*L))
    (tail : ∀ z ∈ Icc r b, ∀ R : ℝ, 0 < R → d ≤ 1/R^2 → ∀ F : Finset Lattice,
      (∀ p ∈ F, R ≤ length p) → R * (∑ p ∈ F, ‖(u z).val p‖^2) ≤ B*L)
    (x y : ℝ) (rx : r ≤ x) (xy : x < y) (yb : y ≤ b) (long : d ≤ y-x) :
    (∫ q in x..y, Brocot.slopeSize (u q)) ≤ (B+A+4*B)*L*√(y-x) := by
  have sx := hr.1.trans rx
  have yt := yb.trans_lt hb.2
  have h : Run u g x y :=
    ⟨xy,run.force.mono (Icc_subset_Icc sx yt.le),fun t ht =>
      (run.arc t ⟨sx.trans ht.1,ht.2.trans yt⟩).restrict sx le_rfl⟩
  let R := 1/√(y-x)
  have dp := sqrt_pos.mpr (sub_pos.mpr xy)
  have rp : 0 < R := one_div_pos.mpr dp
  have prod : R*√(y-x) = 1 := div_mul_cancel₀ _ dp.ne'
  have fits : d ≤ 1/R^2 := by
    unfold R
    rwa [one_div_pow,one_div_one_div,sq_sqrt (sub_nonneg.mpr xy.le)]
  have high (F : Finset Lattice) (far : ∀ p ∈ F, R ≤ length p) :
      (∫ q in x..y, ∑ p ∈ F, profile 1 (u q).val p^2) ≤ (B+A)*L*√(y-x) := by
    have paid := heat x y rx xy.le yb F fun p hp => key_of_high rp (far p hp)
    rw [max_eq_right (sqrt_le_sqrt long)] at paid
    have price := mul_le_mul_of_nonneg_right
      (tail x ⟨rx,xy.le.trans yb⟩ R rp fits F far) dp.le
    rw [mul_right_comm,prod,one_mul] at price
    have nn : 0 ≤ ∑ p ∈ F, ‖(u y).val p‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [nn,paid,price]
  have low (F : Finset Lattice) (near : ∀ p ∈ F, length p ≤ R) :
      (∫ q in x..y, ∑ p ∈ F, profile 1 (u q).val p^2) ≤ 4*B*L*√(y-x) := by
    have cap := intervalIntegral.integral_mono_on xy.le (heat_integrable h ⟨le_rfl,xy⟩ F)
      (intervalIntegrable_const (c := 4*(B*L)*R)) (fun z hz =>
        low_slope_of_tail_through _ (fun q hq le =>
          tail z (Icc_subset_Icc rx yb hz) q (zero_lt_one.trans_le hq)
            (fits.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
              (zero_le_one.trans hq) le 2))))
          (mul_nonneg bn (zero_le_one.trans one)) rp.le F near)
    rw [intervalIntegral.integral_const,smul_eq_mul] at cap
    refine cap.trans_eq ?_
    calc
      _ = 4*B*(R*√(y-x))*L*√(y-x) := by
        nth_rw 1 [← mul_self_sqrt (sub_nonneg.mpr xy.le)]
        ring
      _ = _ := by rw [prod,mul_one]
  apply le_of_tendsto (heat_limit h)
  refine Eventually.of_forall fun F => ?_
  let P (p : Lattice) := R ≤ length p
  have cap := add_le_add
    (high (F.filter P) fun _ hp => (Finset.mem_filter.mp hp).2)
    (low (F.filter (fun p => ¬ P p)) fun _ hp => le_of_not_ge (Finset.mem_filter.mp hp).2)
  rw [← intervalIntegral.integral_add (heat_integrable h ⟨le_rfl,xy⟩ _)
    (heat_integrable h ⟨le_rfl,xy⟩ _)] at cap
  simp_rw [Finset.sum_filter_add_sum_filter_not] at cap
  exact cap.trans_eq (by ring)

/-- On a closed prefix the minimum duration restricts the frequency
cutoffs for energy and the lengths of integration for dissipation. -/
theorem prefix_floor_energy (run : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b ∈ Ico r T, ∀ d L : ℝ, 1 ≤ L →
      (∀ x y, r ≤ x → x < y → y ≤ b → score u x y ≤ L * max (√d) (√(y-x))) →
      (∀ z ∈ Icc r b, ∀ R : ℝ, 1 ≤ R → d*R^2 ≤ 1 → ∀ F : Finset Lattice,
        (∀ p ∈ F, R ≤ length p) → R * (∑ p ∈ F, ‖(u z).val p‖^2) ≤ C*L) ∧
      ∀ x y, r ≤ x → x < y → y ≤ b → d ≤ y-x →
        (∫ q in x..y, Brocot.slopeSize (u q)) ≤ C*L*√(y-x) := by
  obtain ⟨A,ha,pay⟩ := heat_of_clock run hr
  let B := Brocot.slopeSize (u r) + 2*A
  let C := B+A+4*B
  have an := zero_le_one.trans ha
  have large : 1 ≤ B := by
    unfold B
    linarith only [ha,show 0 ≤ Brocot.slopeSize (u r) from sq_nonneg _]
  have bn := zero_le_one.trans large
  have bc : B ≤ C :=
    (le_add_of_nonneg_right an).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨C,large.trans bc,?_⟩
  intro b hb d L one clk
  have heat := pay b hb d L one clk
  have tail := tail_of_heat run hr hb one an heat
  refine ⟨?_,diss_of_tail run hr hb one bn heat tail⟩
  intro y hy R hR fits F high
  have rp := zero_lt_one.trans_le hR
  exact (tail y hy R rp ((le_div_iff₀ (sq_pos_of_pos rp)).mpr fits) F high).trans
    (mul_le_mul_of_nonneg_right bc (zero_le_one.trans one))

/-- A single constant depending on the run and r works for every
attained prefix and every square-root clock on that prefix. -/
theorem clock_energy (run : Run u g s T) (hr : r ∈ Ico s T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b ∈ Ioo r T, ∀ L : ℝ, 1 ≤ L → WorkClock u r b L →
      ClockEnergy u r b L C := by
  obtain ⟨C,one,cap⟩ := prefix_floor_energy run hr
  refine ⟨C,one,?_⟩
  intro b hb L lo clk
  obtain ⟨tail,diss⟩ := cap b ⟨hb.1.le,hb.2⟩ 0 L lo (fun x y rx xy yb => by
    rw [sqrt_zero,max_eq_right (sqrt_nonneg _)]
    exact clk x y rx xy yb)
  exact ⟨one,lo,fun y hy R hR => tail y hy R hR (by simp),
    fun x y rx xy yb => diss x y rx xy yb (sub_nonneg.mpr xy.le)⟩

end
end APulso.CutFlow
