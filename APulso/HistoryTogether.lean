import APulso.HistorySelect
import APulso.HistoryGuard
import APulso.TallyTogether

/-! The same rows pass the two strict tests throughout a pair of
open intervals. For every pair of dates in them, net gain exceeds
the integrated error between those dates. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s r a t b T σ L C K α N Z D l x y : ℝ}
  {R P : Lattice → ℝ → ℝ} {p : Lattice} {F S : Finset Lattice}

/-- The continuous formula for the rate is needed only where the
original strip is positive. -/
private theorem guard_near (cost : BandError u s T R) (lp : 0 < l)
    (cr : ContinuousAt (R p) x) (near : 0 < P p x → ∀ᶠ q in 𝓝 x, 0 < P p q)
    {f : ℝ → ℝ} (cont : ContinuousAt f x) (eq : ∀ q, 0 < P p q → P p q = f q)
    (pos : 0 < protectedRate R l P p x) :
    ∀ᶠ q in 𝓝 x, 0 < protectedRate R l P p q := by
  have gap := protectedRate_pos lp pos
  have px := pos_of_mul_pos_right ((cost.nn p x).trans_lt gap) lp.le
  rw [eq x px] at gap
  filter_upwards [near px, cr.tendsto.eventually_lt (cont.const_mul l).tendsto gap] with q hq h
  change R p q < l * f q at h
  rw [← eq q hq] at h
  exact lt_max_of_lt_left (sub_pos.mpr ((div_lt_iff₀' lp).mpr h))

private theorem guarded_strips_near (run : Run u g s T) (hr : r ∈ Ico s T) (bt : b < T)
    (cost : BandError u s T R) (lp : 0 < l) (hx : x ∈ Ioo r b) (t σ : ℝ) (p : Lattice) :
    (0 < protectedRate R l (lowerStrip u g r t σ) p x →
      ∀ᶠ q in 𝓝 x, 0 < protectedRate R l (lowerStrip u g r t σ) p q) ∧
    (0 < protectedRate R l (upperStrip u g r t σ) p x →
      ∀ᶠ q in 𝓝 x, 0 < protectedRate R l (upperStrip u g r t σ) p q) := by
  have rb := hx.1.trans hx.2
  have hb : b ∈ Ico s T := ⟨hr.1.trans rb.le,bt⟩
  have arc := (run.arc b hb).restrict hr.1 le_rfl
  have near := Icc_mem_nhds hx.1 hx.2
  have cr := (cost.cont b hb p).continuousAt (Icc_mem_nhds (hr.1.trans_lt hx.1) hx.2)
  have work : ContinuousOn (fun q => LineWork.work (u q) p) (Icc r b) :=
    ((OutputMass.row_cont arc.regular p).inner (𝕜 := ℝ)
      (PairDuhamel.nonlinear_cont arc p)).const_mul 2
  have w := (work.continuousAt near).tendsto
  have v := ((rowRate_cont run hr.1 rb.le bt p).continuousAt near).tendsto
  have both := strips_near run hr bt hx t σ p
  constructor
  · refine guard_near cost lp cr both.1 (f := fun q =>
      max (min (LineWork.work (u q) p) (rowRate u g q p)) 0)
      ((w.min v).max tendsto_const_nhds) ?_
    intro q
    unfold lowerStrip receiving
    split_ifs <;> simp
  · refine guard_near cost lp cr both.2 (f := fun q =>
      max (min (-LineWork.work (u q) p) (-rowRate u g q p)) 0)
      ((w.neg.min v.neg).max tendsto_const_nhds) ?_
    intro q
    unfold upperStrip matched
    split_ifs <;> simp

/-- Over any shorter interval crossing t, the two bills together
cost at most three thousandths of the scaled energy at t. -/
private theorem guarded_net (run : Run u g s T) (hr : r ∈ Ico s T)
    (h : GuardedBand u g r a t b T σ L C K α N Z D R l F) (cost : BandError u s T R)
    (lp : 0 < l) (hl : l < 1) (hp : p ∈ F) (hx : x ∈ Ioo a t) (hy : y ∈ Ioo t b)
    (earlier : 0 < lowerStrip u g r t σ p x) (later : 0 < upperStrip u g r t σ p y) :
    (∫ q in x..y, R p q) < gain u x y p ∧ 0 < ‖(u y).val p‖^2 - ‖(u x).val p‖^2 ∧
    99/200 * ‖(u y).val p‖^2 + rowError u g x y p + (∫ q in x..y, R p q)/l <
      ‖(u y).val p‖^2 - ‖(u x).val p‖^2 := by
  have sa := hr.1.trans h.ra
  have xy := hx.2.trans hy.1
  have row := h.rows p hp
  have height := strip_loss_le run hr (h.ra.trans h.early.le) h.late.le h.attained
    h.small row.lost row.tiny
  have budget := strip_budget h.margin height row.tiny
  have sub := intervalIntegral.integral_mono_interval hx.1.le xy.le hy.2.le
    (Eventually.of_forall (cost.nn p))
    (cost.integrable sa (h.early.trans h.late).le h.attained p)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cost.integrable sa h.early.le (h.late.trans h.attained) p)
    (cost.integrable (sa.trans h.early.le) h.late.le h.attained p)] at sub
  have bill := sub.trans (add_le_add (h.bills p hp).1 (h.bills p hp).2)
  have price : (∫ q in x..y, R p q) ≤ 3*σ*‖(u t).val p‖^2/1000 := by
    have save := mul_le_mul_of_nonneg_right hl.le (mul_nonneg h.margin.le
      (add_nonneg (sq_nonneg ‖(u t).val p‖) row.lost.le))
    linarith only [bill, save, mul_le_mul_of_nonneg_left height h.margin.le]
  have scaled : (∫ q in x..y, R p q)/l ≤ 3*σ*‖(u t).val p‖^2/1000 := by
    apply (div_le_iff₀ lp).mpr
    linarith only [bill, mul_le_mul_of_nonneg_left height (mul_pos lp h.margin).le]
  unfold lowerStrip at earlier
  unfold upperStrip at later
  split at earlier <;> [rename_i low; exact (lt_irrefl _ earlier).elim]
  split at later <;> [rename_i high; exact (lt_irrefl _ later).elim]
  have rise : σ*‖(u t).val p‖^2/2 < ‖(u y).val p‖^2 - ‖(u x).val p‖^2 := by
    linarith only [low.2,high.1]
  refine ⟨lt_max_of_lt_left ?_, (half_pos (mul_pos h.margin
    ((half_pos row.lost).trans_le height))).trans rise,?_⟩
  · have work := row_out_le run hr (h.ra.trans hx.1.le) xy.le (hy.2.trans h.attained) p
    linarith only [work, rise, price, budget, sq_nonneg ‖(u r).val p‖,
      mul_nonneg h.margin.le (sq_nonneg ‖(u t).val p‖)]
  · have part := rowError_part run hr (h.ra.trans hx.1.le) xy.le (hy.2.trans h.attained).le p
    linarith only [part, budget, scaled, low.2, high.1, sq_nonneg ‖(u r).val p‖]

/-- At every choice of dates in the two common intervals, each row
in S clears both pointwise charges and the intervening total charge. Even
after paying for the force and scaling the omission charge by 1/l,
there is room for 99/200 of the final square. -/
def ProtectedTogether (u g : ℝ → State) (r a t b x y : ℝ)
    (E : Lattice → ℝ) (R : Lattice → ℝ → ℝ) (l : ℝ) (S : Finset Lattice) : Prop :=
  ∃ i j i' j', x ∈ Ioo i j ∧ y ∈ Ioo i' j' ∧
    Ioo i j ⊆ Ioo a t ∧ Ioo i' j' ⊆ Ioo t b ∧
    ∀ p ∈ S, ∀ x' ∈ Ioo i j, ∀ y' ∈ Ioo i' j',
      R p x' < l * receiving u g r x' p ∧ R p y' < l * matched u g r y' p ∧
      E p < ‖(u x').val p‖^2 ∧ (∫ q in x'..y', R p q) < gain u x' y' p ∧
      0 < ‖(u y').val p‖^2 - ‖(u x').val p‖^2 ∧
      99/200 * ‖(u y').val p‖^2 + rowError u g x' y' p + (∫ q in x'..y', R p q)/l <
        ‖(u y').val p‖^2 - ‖(u x').val p‖^2

theorem protected_together {E : Lattice → ℝ} (run : Run u g s T) (hr : r ∈ Ico s T)
    (h : GuardedBand u g r a t b T σ L C K α N Z D R l F) (cost : BandError u s T R)
    (lp : 0 < l) (hl : l < 1) (hx : x ∈ Ioo a t) (hy : y ∈ Ioo t b) (sub : S ⊆ F)
    (reserve : ∀ i ∈ F, E i ≤ σ*‖(u t).val i‖^2/4)
    (active : ∀ p ∈ S, 0 < protectedEarly u g r a t σ L R l p x ∧
      0 < protectedRate R l (upperStrip u g r t σ) p y) :
    ProtectedTogether u g r a t b x y E R l S := by
  have left : x ∈ Ioo r b := ⟨h.ra.trans_lt hx.1,hx.2.trans h.late⟩
  have right : y ∈ Ioo r b := ⟨(h.ra.trans_lt h.early).trans hy.1,hy.2⟩
  have weight := receiptWeight_one u a t x (zero_lt_one.trans_le h.cap.scale)
  obtain ⟨i,j,hit,inside,lo⟩ := common_interval S
    (protectedRate R l (lowerStrip u g r t σ)) hx fun p hp =>
    (guarded_strips_near run hr h.attained cost lp left t σ p).1
      ((active p hp).1.trans_le (div_le_self (protectedRate_nn ..) weight))
  obtain ⟨i',j',hit',inside',hi⟩ := common_interval S
    (protectedRate R l (upperStrip u g r t σ)) hy fun p hp =>
    (guarded_strips_near run hr h.attained cost lp right t σ p).2 (active p hp).2
  refine ⟨i,j,i',j',hit,hit',inside,inside',?_⟩
  intro p hp x' hx' y' hy'
  have early := lo p hp x' hx'
  have late := hi p hp y' hy'
  have paid := early.trans_le (protectedRate_le cost lp (lowerStrip_nn ..))
  have above : E p < ‖(u x').val p‖^2 := by
    unfold lowerStrip at paid
    split at paid
    · rename_i inside
      exact (reserve p (sub hp)).trans_lt inside.1
    exact (lt_irrefl _ paid).elim
  exact ⟨(protectedRate_pos lp early).trans_le (mul_le_mul_of_nonneg_left (lowerStrip_le ..) lp.le),
    (protectedRate_pos lp late).trans_le (mul_le_mul_of_nonneg_left (upperStrip_le ..) lp.le),
    above,guarded_net run hr h cost lp hl (sub hp) (inside hx') (inside' hy') paid
      (late.trans_le (protectedRate_le cost lp (upperStrip_nn ..)))⟩

end
end APulso.CutFlow
