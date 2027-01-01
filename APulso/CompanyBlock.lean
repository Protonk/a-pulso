import APulso.CompanyThreshold
import APulso.CompanyPrice
import APulso.CompanyGiving
import APulso.CompanySmall

/-! An absolute threshold on the first reading, a clock-dependent
one on the second, and a joint bound on their product. The same region
supports all three tests. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Real

/-- Both readings use the intersection at the two dates. -/
def ScaledReadings (δ L R S : ℝ) : Prop :=
  δ < R ∧ δ < √L*S ∧ δ < R^4*S

theorem ScaledReadings.mono {δ L x y X Y : ℝ} (h : ScaledReadings δ L x y)
    (dp : 0 < δ) (le : x ≤ X) (le' : y ≤ Y) : ScaledReadings δ L X Y := by
  have xp := dp.trans h.1
  have yp := pos_of_mul_pos_right (dp.trans h.2.1) (sqrt_nonneg _)
  exact ⟨h.1.trans_le le,h.2.1.trans_le (mul_le_mul_of_nonneg_left le' (sqrt_nonneg _)),
    h.2.2.trans_le (mul_le_mul (pow_le_pow_left₀ xp.le le 4) le' yp.le (by positivity))⟩

variable {u g : ℝ → State} {s r a t b T σ L C K α N Z D l : ℝ}
  {R : Lattice → ℝ → ℝ} {F : Finset Lattice} {U : Lattice → ℝ}

variable {J : Finset Lattice} {P Q : Lattice → ℝ → ℝ} {m c X Y : ℝ}
  {Ω : Set (ℝ × ℝ)}

private theorem scaled_at {d e x y δ : ℝ} (dp : 0 < d) (ep : 0 < e)
    (lp : 0 < L) (xp : 0 < X) (yp : 0 < Y)
    (rx : δ ≤ √d*X) (xy : δ ≤ (√d*X)^4*(√e*Y)) (dc : δ ≤ c)
    (low : X < x) (high : max Y (c/(√L*√e)) < y) :
    ScaledReadings δ L (√d*x) (√e*y) := by
  have left := mul_lt_mul_of_pos_left low (sqrt_pos.mpr dp)
  have right := mul_lt_mul_of_pos_left (max_lt_iff.mp high).1 (sqrt_pos.mpr ep)
  refine ⟨rx.trans_lt left,dc.trans_lt ?_,xy.trans_lt ?_⟩
  · rw [← mul_assoc]
    exact (div_lt_iff₀' (by positivity : 0 < √L*√e)).mp (max_lt_iff.mp high).2
  · exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (pow_le_pow_left₀ (by positivity) left.le 4) right (by positivity)
      (pow_pos ((by positivity : 0 < √d*X).trans left) 4)

theorem company_region (ap : 0 < α) (sp : 0 < σ) (co : 1 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u g : ℝ → State} {s r a t b T L K N Z D l : ℝ}
      {F : Finset Lattice} {R : Lattice → ℝ → ℝ} {U : Lattice → ℝ}
      {J : Finset Lattice} {P Q : Lattice → ℝ → ℝ},
      Run u g s T → r ∈ Ico s T → BandError u s T R → 0 < l →
      GuardedBand u g r a t b T σ L C K α N Z D R l F →
      CompanyRates J F (protectedEarly u g r a t σ L R l)
      (protectedRate R l (upperStrip u g r t σ)) P Q U (fun p => ‖(u t).val p‖^2)
      (loss u t b) (receiptWeight u a t L) a t b σ L C N Z D
      ((512*C/σ)*(b-t)*L^2*N^3/Z) (32*√(D*((4*C^2+4*C*K^2)*L^2*N))/Z) →
      let A := protectedEarly u g r a t σ L R l
      let G := protectedRate R l (upperStrip u g r t σ)
      ∃ Ω : Set (ℝ × ℝ), NullMeasurableSet Ω (companyMeasure a t b) ∧
        (∀ z ∈ Ω, ScaledReadings δ L (√(t-a)*companyReceipt F A G (receiptWeight u a t L) z)
          (√(b-t)*companyGiving F A G z)) ∧
        companyPrice α σ C K ≤ ∫ z, Ω.indicator (fun z =>
          (rectSum F A G U z.1 z.2)^2) z ∂companyMeasure a t b := by
  let m := max (1280/σ^2) (max (512*C/σ) 128000)
  have mp : 0 < m := lt_max_of_lt_left (by positivity)
  have cp := zero_lt_one.trans_le co
  obtain ⟨c,hc,scale⟩ := company_scale ap sp cp mp
  obtain ⟨e,he,threshold⟩ := company_threshold ap sp co mp
  refine ⟨min c e,lt_min hc he,?_⟩
  intro u g s r a t b T L K N Z D l F R U J P Q run hr cost lp h rates
  obtain ⟨X,Y,xp,yp,first,second,rx,xy⟩ := threshold h
  let A := protectedEarly u g r a t σ L R l
  let G := protectedRate R l (upperStrip u g r t σ)
  let f := companyReceipt F A G (receiptWeight u a t L)
  let g' := companyGiving F A G
  let k (z : ℝ × ℝ) := rectSum J P Q (fun p => ‖(u t).val p‖^2) z.1 z.2
  let V := c/(√L*√(b-t))
  let μ := companyMeasure a t b
  have zp := h.zp
  have le : Z/m ≤ σ^2/1280*Z := by
    rw [div_le_iff₀ mp]
    have hl := (div_le_iff₀ (by positivity : 0 < σ^2)).mp (show 1280/σ^2 ≤ m from le_max_left ..)
    linarith only [mul_le_mul_of_nonneg_left hl zp.le]
  obtain ⟨fm,gm⟩ := rates.measurable
  have left : (∫ z, {z | f z ≤ X}.indicator k z ∂μ) ≤ σ^2/1280*Z := by
    have hm := nullMeasurableSet_le fm (aemeasurable_const (b := X))
    have bill := rates.small_receipt h.early h.late sp xp.le hm (fun _ hz => hz)
    exact (le_of_sq_le_sq (bill.trans first) (by positivity)).trans le
  have right : (∫ z, {z | g' z ≤ max Y V}.indicator k z ∂μ) ≤ σ^2/1280*Z := by
    rcases le_total Y V with lo|hi
    · rw [max_eq_right lo]
      have hm := nullMeasurableSet_le gm (aemeasurable_const (b := V))
      exact (rates.small_giving_slope run hr cost lp h (le_max_right ..)
        (scale h) hm (fun _ hz => hz)).trans le
    · rw [max_eq_left hi]
      have hm := nullMeasurableSet_le gm (aemeasurable_const (b := Y))
      have bill := rates.small_giving h.early h.late sp h.dp zp co yp.le hm (fun _ hz => hz)
      exact (le_of_sq_le_sq (bill.trans second) (by positivity)).trans le
  obtain ⟨ki,full⟩ := rates.payment
  obtain ⟨ho,paid⟩ := company_keep fm gm ki rates.payment_nn left right full
  refine ⟨_,ho,?_,h.region_price ap rates ho paid⟩
  intro z hz
  exact scaled_at (sub_pos.mpr h.early) (sub_pos.mpr h.late) (zero_lt_one.trans_le h.cap.scale)
    xp yp ((min_le_right ..).trans rx) ((min_le_right ..).trans xy) (min_le_left ..) hz.1 hz.2

end
end APulso.CutFlow
