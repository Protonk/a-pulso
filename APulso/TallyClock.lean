import APulso.CutWitness

/-! Choose a late interval whose total net gains pay a fixed fraction
of the square-root bound on the entire attained prefix. Keeping the
first half can leave room for another interval of the same length. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.GlobalControl
open TerminalRows TerminalJoin Real Set Filter
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r a b L : ℝ}

/-- Use the same constant on every earlier interval, however short. -/
def WorkClock (u : ℝ → State) (r b L : ℝ) : Prop :=
  ∀ x y, r ≤ x → x < y → y ≤ b → score u x y ≤ L * √(y-x)

/-- On attained intervals gains and losses have the same total.
Charge the losses to the opening energy and the full payment list. -/
theorem attained_score_bound (run : Run u g s T) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, s ≤ x → x < y → y < T → score u x y ≤ C := by
  let P (p : Lattice) := ∫ q in s..T, payment (u q) (g q) p
  let C := RelayLate.reserve (u s) g s T + ∑' p, P p
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro x y sx xy yt
  have h := attained_prefix run ⟨sx.trans_lt xy,yt⟩
  have cost : score u x y ≤ energy (u x) + ∑' p, P p := by
    refine hasSum_le ?_ (attained_losses run sx xy yt) ((LineSupply.energy_sum (u x)).add
      (paid run).hasSum)
    intro p
    have paid_y := intervalIntegral.integral_mono_interval le_rfl h.lt.le yt.le
      (Eventually.of_forall fun _ => payment_nn ..) (payment_integrable run ⟨le_rfl,run.lt⟩ p)
    apply max_le
    · linarith only [(abs_le.mp (balance_error_le h ⟨sx,xy⟩ p)).2,paid_y,
        sq_nonneg ‖trace u y p‖]
    exact add_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg run.lt.le
      (fun _ _ => payment_nn ..))
  exact cost.trans ((add_le_add (run.energy_le ⟨sx,xy.trans yt⟩) le_rfl).trans (le_max_right ..))

/-- Each closed prefix has a linear absolute work bound. -/
private theorem prefix_clock (run : Run u g s T) (hr : r ∈ Ico s T)
    (rb : r < b) (bt : b < T) : ∃ L, 1 ≤ L ∧ WorkClock u r b L := by
  have sb := hr.1.trans_lt rb
  obtain ⟨C,cn,cap⟩ := totalAbs_linear_of_joins (attained_prefix run ⟨sb,bt⟩)
    ⟨u,fun _ _ => rfl,run.arc b ⟨sb.le,bt⟩⟩
  refine ⟨max 1 (C * √(b-r)),le_max_left ..,?_⟩
  intro x y rx xy yb
  have sx := hr.1.trans rx
  have bound := cap x ⟨sx,xy.trans_le yb⟩ y ⟨xy.le,yb⟩
  rw [attained_totalAbs run sx xy (yb.trans_lt bt)] at bound
  have nn : 0 ≤ score u x y := tsum_nonneg fun _ => gain_nn ..
  calc
    score u x y ≤ C * (y-x) := by linarith only [bound,nn]
    _ = C * √(y-x) * √(y-x) := by rw [mul_assoc, Real.mul_self_sqrt (sub_nonneg.mpr xy.le)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub yb rx)) cn).trans
        (le_max_right ..)) (Real.sqrt_nonneg _)

/-- A bounded starting date also bounds the quotient when the end of
the interval approaches the missing date. -/
private theorem early_clock (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (atop : a < T) :
    ∃ K, 1 ≤ K ∧ ∀ x y, r ≤ x → x ≤ a → x < y → y < T → score u x y ≤ K * √(y-x) := by
  obtain ⟨z,az,zt⟩ := exists_between atop
  obtain ⟨L,one,clock⟩ := prefix_clock run hr (ra.trans_lt az) zt
  obtain ⟨C,cp,cap⟩ := attained_score_bound run
  refine ⟨max L (C / √(z-a)),one.trans (le_max_left ..),?_⟩
  intro x y rx xa xy yt
  by_cases yz : y ≤ z
  · exact (clock x y rx xy yz).trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (Real.sqrt_nonneg _))
  have za := Real.sqrt_pos.mpr (sub_pos.mpr az)
  refine (cap x y (hr.1.trans rx) xy yt).trans ?_
  calc
    C = C / √(z-a) * √(z-a) := (div_mul_cancel₀ _ za.ne').symm
    _ ≤ _ := mul_le_mul (le_max_right ..) (Real.sqrt_le_sqrt (sub_le_sub (le_of_not_ge yz) xa))
      za.le (zero_le_one.trans (one.trans (le_max_left ..)))

/-- Once K fails on a prefix, approach the supremum there closely
enough to beat both K and seven eighths of the prefix bound. -/
private theorem near_clock (run : Run u g s T) (hr : r ∈ Ico s T)
    {x K : ℝ} (one : 1 ≤ K) (rx : r ≤ x) (xb : x < b) (bt : b < T)
    (big : K * √(b-x) < score u x b) :
    ∃ t y L, r ≤ t ∧ t < y ∧ y ≤ b ∧ 1 ≤ L ∧ WorkClock u r b L ∧
      K * √(y-t) < score u t y ∧ 7/8 * L * √(y-t) < score u t y := by
  let D := {z : ℝ | ∃ p q, r ≤ p ∧ p < q ∧ q ≤ b ∧ score u p q / √(q-p) = z}
  have first : score u x b / √(b-x) ∈ D := ⟨x,b,rx,xb,le_rfl,rfl⟩
  obtain ⟨C,_,cap⟩ := prefix_clock run hr (rx.trans_lt xb) bt
  have bounded : BddAbove D := by
    refine ⟨C,?_⟩
    rintro _ ⟨p,q,rp,pq,qb,rfl⟩
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr pq))).mpr (cap p q rp pq qb)
  have large : K < sSup D :=
    ((lt_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr xb))).mpr big).trans_le
      (le_csSup bounded first)
  have close : 7/8 * sSup D < sSup D := by linarith only [one,large]
  obtain ⟨_,⟨t,y,rt,ty,yb,rfl⟩,high⟩ := exists_lt_of_lt_csSup
    (show D.Nonempty from ⟨_,first⟩) (max_lt large close)
  have pay {c : ℝ} (hc : c < score u t y / √(y-t)) : c * √(y-t) < score u t y :=
    (lt_div_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr ty))).mp hc
  refine ⟨t,y,sSup D,rt,ty,yb,one.trans large.le,?_,pay ((le_max_left ..).trans_lt high),
    pay ((le_max_right ..).trans_lt high)⟩
  intro p q rp pq qb
  exact (div_le_iff₀ (Real.sqrt_pos.mpr (sub_pos.mpr pq))).mp
    (le_csSup bounded ⟨p,q,rp,pq,qb,rfl⟩)

/-- On a miss a single positive fraction works arbitrarily late. The
clock controls all earlier intervals through b and the chosen interval
can be repeated in the time still available before T. -/
theorem missed_clock (run : Run u g s T) (hr : r ∈ Ico s T) (miss : ¬ Joins u g s T) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ a₀ < T, ∃ t b L : ℝ, a₀ < t ∧ r < t ∧ t < b ∧ b < T ∧
      b-t ≤ T-b ∧ 1 ≤ L ∧ WorkClock u r b L ∧ κ*(L*√(b-t)) ≤ score u t b := by
  have root : 1 < √(2:ℝ) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  by_cases bounded : ∃ L, 1 ≤ L ∧ ∀ x y, r ≤ x → x < y → y < T →
      score u x y ≤ L * √(y-x)
  · obtain ⟨L,one,clock⟩ := bounded
    have lp := zero_lt_one.trans_le one
    have pp := peakThreshold_pos
    have gap := sub_pos.mpr root
    refine ⟨4 * peakThreshold * (√2-1) / L,by positivity,?_⟩
    intro a₀ aT
    obtain ⟨t,high,ht⟩ := ((missed_score_bound run miss).and_eventually
      (Ioo_mem_nhdsLT (max_lt aT hr.2))).exists
    let b := (T+t)/2
    have tb : t < b := by unfold b; linarith only [ht.2]
    have bt : b < T := by unfold b; linarith only [ht.2]
    have room : b-t = T-b := by unfold b; ring
    refine ⟨t,b,L,(le_max_left ..).trans_lt ht.1,(le_max_right ..).trans_lt ht.1,
      tb,bt,room.le,one,fun x y rx xy yb =>
      clock x y rx xy (yb.trans_lt bt),?_⟩
    refine le_trans ?_ (high b tb bt).le
    rw [← mul_assoc,div_mul_cancel₀ _ lp.ne',show T-t = 2*(b-t) by linarith only [room],
      Real.sqrt_mul (by norm_num),← room]
    exact le_of_eq (by ring)
  push Not at bounded
  have kp : 0 < 7/8 * √(2:ℝ) - 1 := by
    nlinarith only [root,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨_,kp,?_⟩
  intro a₀ aT
  obtain ⟨K,one,early⟩ := early_clock run hr (le_max_left ..) (max_lt hr.2 aT)
  obtain ⟨x,z,rx,xz,zt,big⟩ := bounded K one
  obtain ⟨t,y,L,rt,ty,yz,hl,clock,late,high⟩ := near_clock run hr one rx xz zt big
  have start : max r a₀ < t := lt_of_not_ge fun h =>
    late.not_ge (early t y rt h ty (yz.trans_lt zt))
  let b := (t+y)/2
  have tb : t < b := by unfold b; linarith only [ty]
  have by' : b < y := by unfold b; linarith only [ty]
  have yt := yz.trans_lt zt
  have half : b-t = y-b := by unfold b; ring
  refine ⟨t,b,L,(le_max_right ..).trans_lt start,(le_max_left ..).trans_lt start,tb,
    by'.trans yt,half.le.trans (sub_le_sub_right yt.le b),hl,fun p q rp pq qb =>
      clock p q rp pq (qb.trans (by'.le.trans yz)),?_⟩
  have st := hr.1.trans rt
  have split := extra_nonneg (attained_prefix run ⟨st.trans_lt ty,yt⟩)
    ⟨st,ty⟩ ⟨tb.le,by'⟩
  unfold extra at split
  rw [show y-t = 2*(b-t) by linarith only [half],Real.sqrt_mul (by norm_num)] at high
  have tail := clock b y (rt.trans tb.le) by' yz
  rw [← half] at tail
  linarith only [high,split,tail]

end
end APulso.CutFlow
