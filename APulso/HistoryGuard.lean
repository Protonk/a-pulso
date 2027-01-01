import APulso.HistoryBudget
import APulso.TallyWitness

/-! Charge the error to each strip before weighting the earlier rate.
The smaller rates can use the same rectangle normalizers. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set Filter MeasureTheory
noncomputable section

def protectedRate (R : Lattice → ℝ → ℝ) (l : ℝ) (P : Lattice → ℝ → ℝ)
    (p : Lattice) (x : ℝ) : ℝ :=
  max (P p x - R p x/l) 0

def protectedEarly (u g : ℝ → State) (r a t σ L : ℝ)
    (R : Lattice → ℝ → ℝ) (l : ℝ) (p : Lattice) (x : ℝ) : ℝ :=
  protectedRate R l (lowerStrip u g r t σ) p x / receiptWeight u a t L x

variable {u g : ℝ → State} {s r a t b T σ L l : ℝ}
  {F : Finset Lattice} {U : Lattice → ℝ} {R P : Lattice → ℝ → ℝ}
  {p : Lattice} {x : ℝ}

theorem protectedRate_nn (R : Lattice → ℝ → ℝ) (l : ℝ) (P : Lattice → ℝ → ℝ)
    (p : Lattice) (x : ℝ) : 0 ≤ protectedRate R l P p x :=
  le_max_right ..

theorem protectedEarly_nn (u g : ℝ → State) (r a t σ : ℝ)
    (R : Lattice → ℝ → ℝ) (l : ℝ) (p : Lattice) (x : ℝ) :
    0 ≤ protectedEarly u g r a t σ L R l p x :=
  div_nonneg (protectedRate_nn ..) (Real.sqrt_nonneg _)

theorem protectedRate_le (cost : BandError u s T R) (lp : 0 < l) (nn : 0 ≤ P p x) :
    protectedRate R l P p x ≤ P p x :=
  max_le (sub_le_self _ (div_nonneg (cost.nn p x) lp.le)) nn

theorem protectedRate_pos (lp : 0 < l) (h : 0 < protectedRate R l P p x) :
    R p x < l * P p x :=
  (div_lt_iff₀' lp).mp (sub_pos.mp ((lt_max_iff.mp h).resolve_right (lt_irrefl _)))

theorem protectedRate_integrable (l : ℝ) (hi : IntervalIntegrable (P p) volume a t)
    (ri : IntervalIntegrable (R p) volume a t) :
    IntervalIntegrable (protectedRate R l P p) volume a t := by
  have d := hi.sub (ri.div_const l)
  have z : IntervalIntegrable (fun _ => (0:ℝ)) volume a t := intervalIntegrable_const
  exact ⟨d.1.sup z.1, d.2.sup z.2⟩

private theorem guard_integral {w : ℝ} (at' : a ≤ t) (lp : 0 < l)
    (hi : IntervalIntegrable (P p) volume a t) (ri : IntervalIntegrable (R p) volume a t)
    (bill : (∫ x in a..t, R p x) ≤ l*σ/1000*w) :
    (∫ x in a..t, P p x) - σ*w/1000 ≤ ∫ x in a..t, protectedRate R l P p x := by
  have pay := intervalIntegral.integral_mono_on at' (hi.sub (ri.div_const l))
    (protectedRate_integrable l hi ri) (fun _ _ => le_max_left ..)
  rw [intervalIntegral.integral_sub hi (ri.div_const l), intervalIntegral.integral_div] at pay
  exact (sub_le_sub_left ((div_le_iff₀ lp).mpr (bill.trans_eq (by ring))) _).trans pay

private theorem guard_rates {Q : Lattice → ℝ → ℝ} (orig : RectRates F P U a t)
    (nn : ∀ p x, 0 ≤ Q p x) (le : ∀ p x, Q p x ≤ P p x)
    (hi : ∀ p, IntervalIntegrable (Q p) volume a t) : RectRates F Q U a t := by
  have sq (p x) := pow_le_pow_left₀ (nn p x) (le p x) 2
  have qi (p) (hp : p ∈ F) : IntervalIntegrable (fun x => Q p x ^ 2) volume a t := by
    refine (orig.integrable p hp).mono_fun' ((hi p).aestronglyMeasurable_restrict_uIoc.pow 2) ?_
    exact Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (sq p x)
  exact ⟨orig.ordered,fun p _ x _ => nn p x, qi,fun p hp =>
    (intervalIntegral.integral_mono_on orig.ordered (qi p hp) (orig.integrable p hp)
      (fun x _ => sq p x)).trans (orig.bound p hp)⟩

/-- The protected rates keep the original normalizers and at least
half the margin on each of the two unweighted integrals. -/
structure ProtectedPassages (u g : ℝ → State) (r a t b σ L : ℝ) (F : Finset Lattice)
    (U : Lattice → ℝ) (R : Lattice → ℝ → ℝ) (l : ℝ) : Prop where
  early : RectRates F (protectedEarly u g r a t σ L R l) U a t
  late : RectRates F (protectedRate R l (upperStrip u g r t σ)) U t b
  early_le : ∀ p x, protectedEarly u g r a t σ L R l p x ≤ weightedStrip u g r a t σ L p x
  late_le : ∀ p y, protectedRate R l (upperStrip u g r t σ) p y ≤ upperStrip u g r t σ p y
  early_int : ∀ p, IntervalIntegrable (protectedRate R l (lowerStrip u g r t σ) p) volume a t
  late_int : ∀ p, IntervalIntegrable (protectedRate R l (upperStrip u g r t σ) p) volume t b
  factor : ∀ p ∈ F, ∀ x ∈ Icc a t, receiptWeight u a t L x * protectedEarly u g r a t σ L R l p x =
    protectedRate R l (lowerStrip u g r t σ) p x
  receipts : ∀ p ∈ F, (σ/2)*‖(u t).val p‖^2/5 ≤
      (∫ x in a..t, protectedRate R l (lowerStrip u g r t σ) p x) ∧
    (σ/2)*loss u t b p ≤ (∫ y in t..b, protectedRate R l (upperStrip u g r t σ) p y)

theorem protected_passages (run : Run u g s T) (hr : r ∈ Ico s T)
    (ra : r ≤ a) (at' : a < t) (tb : t < b) (bt : b < T)
    (pass : TwoPassages u g r a t b σ L F U) (cost : BandError u s T R) (lp : 0 < l)
    (bills : ∀ p ∈ F, (∫ x in a..t, R p x) ≤ l*σ/1000*‖(u t).val p‖^2 ∧
      (∫ y in t..b, R p y) ≤ l*σ/1000*loss u t b p) :
    ProtectedPassages u g r a t b σ L F U R l := by
  have rt := ra.trans at'.le
  have tt := tb.trans bt
  have sa := hr.1.trans ra
  have lower (p) := on_part (lowerStrip_integrable run hr t σ p) ra at'.le tt.le
  have upper (p) := on_part (upperStrip_integrable run hr t σ p) rt tb.le bt.le
  have ri (p) := cost.integrable sa at'.le tt p
  have rj (p) := cost.integrable (hr.1.trans rt) tb.le bt p
  have ei (p) := protectedRate_integrable l (lower p) (ri p)
  have li (p) := protectedRate_integrable l (upper p) (rj p)
  have pos (x) : 0 < receiptWeight u a t L x :=
    zero_lt_one.trans_le (receiptWeight_one u a t x pass.scale)
  have inv := (weight_cont run sa at'.le tt L).inv₀ (fun x _ => (pos x).ne')
  have wi (p) : IntervalIntegrable (protectedEarly u g r a t σ L R l p) volume a t := by
    unfold protectedEarly
    simpa only [div_eq_mul_inv,Pi.inv_apply] using (ei p).mul_continuousOn inv
  have early (p x) : protectedEarly u g r a t σ L R l p x ≤ weightedStrip u g r a t σ L p x :=
    div_le_div_of_nonneg_right (protectedRate_le cost lp (lowerStrip_nn ..)) (pos x).le
  have late (p y) := protectedRate_le cost lp (upperStrip_nn u g r t σ p y)
  refine ⟨guard_rates pass.early (protectedEarly_nn u g r a t σ R l) early wi,
    guard_rates pass.late (protectedRate_nn R l _) late li,early,late,ei,li,
    fun _ _ x _ => mul_div_cancel₀ _ (pos x).ne',?_⟩
  intro p hp
  obtain ⟨lost,first,last⟩ := pass.receipts p hp
  constructor
  · refine le_trans ?_ (guard_integral at'.le lp (lower p) (ri p) (bills p hp).1)
    linarith only [first,mul_nonneg pass.margin.1.le (sq_nonneg ‖(u t).val p‖)]
  · refine le_trans ?_ (guard_integral tb.le lp (upper p) (rj p) (bills p hp).2)
    linarith only [last,mul_pos pass.margin.1 lost]

end
end APulso.CutFlow
