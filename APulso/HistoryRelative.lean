import APulso.HistoryOrders

/-! Restart a signed earlier receipt at any fractional level. The
stock is the recorded square plus the outstanding shortfall through
one fixed deadline. Only the latter depends on that deadline. -/
namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure TerminalRows Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {V : Lattice → ℝ} {s T x y z A l : ℝ}
  {k : ℕ} {i : Lattice}

variable {τ b₀ ε : ℝ}

namespace Receipt

/-- The part of the energy derivative still to be charged. -/
def charge (u g : ℝ → State) (V : Lattice → ℝ) (A l : ℝ) (k : ℕ) (i : Lattice) (t : ℝ) :=
  rowRate u g t i - earlierSigned u g V A l k i t

def stock (u g : ℝ → State) (V : Lattice → ℝ) (A l : ℝ) (k : ℕ) (i : Lattice) (z t : ℝ) :=
  ‖(u t).val i‖^2 + ∫ w in t..z, charge u g V A l k i w

theorem charge_nn (u g : ℝ → State) (V : Lattice → ℝ) (A l : ℝ)
    (k : ℕ) (i : Lattice) (t : ℝ) : 0 ≤ charge u g V A l k i t :=
  sub_nonneg.mpr (min_le_left ..)

/-- Logarithmic change along any positive stretch of the same row. -/
theorem leg (run : Run u g s T) (hv : Allowance V) (sx : s ≤ x)
    (xy : x ≤ y) (yz : y ≤ z) (zt : z < T) (A l : ℝ) (k : ℕ)
    (hi : ∀ t ∈ Icc x y, 0 < ‖(u t).val i‖) :
    (∫ t in x..y, earlierSigned u g V A l k i t / stock u g V A l k i z t) =
      Real.log (stock u g V A l k i z y / stock u g V A l k i z x) := by
  let Q := stock u g V A l k i z
  let c := charge u g V A l k i
  let r := earlierSigned u g V A l k i
  have xz := xy.trans yz
  have cr : ContinuousOn r (Icc x z) := earlierSigned_cont run hv sx xz zt A l k i
  have cc : ContinuousOn c (Icc x z) := (rowRate_cont run sx xz zt i).sub cr
  have cq : ContinuousOn Q (Icc x y) := by
    have ci := intervalIntegral.continuousOn_primitive_interval_left (by
      rw [uIcc_of_le xz]; exact cc.integrableOn_Icc : IntegrableOn c (uIcc x z) volume)
    rw [uIcc_of_le xz] at ci
    exact ((rowEnergy_cont run sx zt i).add ci).mono (Icc_subset_Icc_right yz)
  have pos (t) (ht : t ∈ Icc x y) : 0 < Q t :=
    add_pos_of_pos_of_nonneg (pow_pos (hi t ht) _) (intervalIntegral.integral_nonneg (ht.2.trans yz)
      (fun _ _ => charge_nn ..))
  have d (t) (ht : t ∈ Ioo x y) : HasDerivWithinAt Q (r t) (Ici t) t := by
    have tz := ht.2.trans_le yz
    have b := cc.mono (Icc_subset_Icc_left ht.1.le)
    have v := (b t ⟨le_rfl,tz.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE tz)
    have m := b.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t
    rw [nhdsWithin_Icc_eq_nhdsGE tz] at m
    have integral : HasDerivWithinAt (fun a => ∫ w in a..z, c w) (-c t) (Ici t) t :=
      intervalIntegral.integral_hasDerivWithinAt_left (b.intervalIntegrable_of_Icc tz.le)
        (m.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)) (v.mono Ioi_subset_Ici_self)
    apply ((rowRate_deriv run ⟨sx.trans ht.1.le,tz.trans zt⟩ i).fun_add integral).congr_deriv
    dsimp [c, charge, r]
    ring
  rw [Real.log_div (pos y ⟨xy,le_rfl⟩).ne' (pos x ⟨le_rfl,xy⟩).ne']
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le xy
    (cq.log (fun t ht => (pos t ht).ne'))
    (fun t ht => ((d t ht).log (pos t (Ioo_subset_Icc_self ht)).ne').Ioi_of_Ici)
    (((cr.mono (Icc_subset_Icc_right yz)).div cq (fun t ht => (pos t ht).ne')).intervalIntegrable_of_Icc xy)

theorem retained (hv : Allowance V) (ha : 1 ≤ A) (hl : 0 < l) (small : l ≤ 1)
    (hi : Above V A (u x) i) (g : ℝ → State) (S : Finset Lattice) (size : S.card ≤ k) :
    earlierSigned u g V A l k i x ≤ keptWork V A (u x) S i := by
  apply le_trans (min_le_right ..)
  have hn := inputCost_nn hv ha k (u x) i
  have paid := (le_abs_self _).trans (keptWork_le_input hv ha size hi)
  have h := paid.trans ((le_div_iff₀ hl).mpr (mul_le_of_le_one_right hn small))
  linarith only [h]

/-- Every increase by a factor of at least one forces at least the
same factor of growth in the actual square. -/
theorem growth (run : Run u g s T) (hv : Allowance V) (sx : s ≤ x)
    (xy : x ≤ y) (yz : y ≤ z) (zt : z < T) {d : ℝ} (hd : 1 ≤ d)
    (rise : d * stock u g V A l k i z x ≤ stock u g V A l k i z y) :
    d * ‖(u x).val i‖^2 ≤ ‖(u y).val i‖^2 := by
  have xz := xy.trans yz
  have ci := ((rowRate_cont run sx xz zt i).intervalIntegrable_of_Icc xz).sub
    (earlierSigned_integrable run hv sx xz zt A l k i)
  have first := intervalIntegral.integral_nonneg xz (μ := volume)
    (fun t _ => charge_nn u g V A l k i t)
  have comp := intervalIntegral.integral_mono_interval xy yz le_rfl
    (Eventually.of_forall fun t => charge_nn u g V A l k i t) ci
  have budget := comp.trans (le_mul_of_one_le_left first hd)
  unfold stock at rise
  rw [mul_add] at rise
  exact le_of_add_le_add_right (rise.trans (add_le_add le_rfl budget))

/-- A single choice of dates supports every comparison. The last
visit convention costs no monotonicity assumption on the actual row. -/
theorem cuts (run : Run u g s T) (hv : Allowance V) (st : s ≤ τ)
    (tz : τ < z) (zt : z < T) (ha : 1 ≤ A) (ep : 0 < ε)
    (above : ∀ t ∈ Ioc τ z, Above V A (u t) i)
    (paid : stock u g V A l k i z τ < ε * ‖(u z).val i‖^2) :
    ∃ f : Icc ε 1 → ℝ, StrictMono f ∧
      (∀ a, f a ∈ Ioc τ z ∧ stock u g V A l k i z (f a) = a.val * ‖(u z).val i‖^2 ∧
        ∀ t ∈ Ioc (f a) z, a.val * ‖(u z).val i‖^2 < stock u g V A l k i z t) ∧
      (∀ a b, a < b →
        b.val/a.val * ‖(u (f a)).val i‖^2 ≤ ‖(u (f b)).val i‖^2 ∧
        (∫ t in (f a)..(f b), earlierSigned u g V A l k i t / stock u g V A l k i z t) =
          Real.log (b.val/a.val)) := by
  let H := stock u g V A l k i z
  let E := ‖(u z).val i‖^2
  have pos (t) (ht : t ∈ Ioc τ z) : 0 < ‖(u t).val i‖ :=
    lt_of_le_of_lt (mul_nonneg (zero_le_one.trans ha) (hv.nn i)) (above t ht)
  have he : 0 < E := pow_pos (pos z ⟨tz,le_rfl⟩) _
  have heq : H z = E := by simp [H, stock, E]
  have hc : ContinuousOn H (Icc τ z) := by
    have ci : IntervalIntegrable (charge u g V A l k i) volume τ z :=
      ((rowRate_cont run st tz.le zt i).intervalIntegrable_of_Icc tz.le).sub
        (earlierSigned_integrable run hv st tz.le zt A l k i)
    have cp := intervalIntegral.continuousOn_primitive_interval_left (a := τ) (b := z)
      (f := charge u g V A l k i) (μ := volume) (by
        rw [uIcc_of_le tz.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le tz.le).mp ci)
    rw [uIcc_of_le tz.le] at cp
    exact (rowEnergy_cont run st zt i).add cp
  have exists_last (a : Icc ε 1) : ∃ t ∈ Ioc τ z, H t = a.val * E ∧
      ∀ q ∈ Ioc t z, a.val * E < H q := by
    rcases a.property.2.eq_or_lt with one|lt
    · exact ⟨z,⟨tz,le_rfl⟩,by rw [one,one_mul,heq],fun q h => False.elim (h.1.not_ge h.2)⟩
    have endpt : a.val * E < H z := by rw [heq]; exact mul_lt_of_lt_one_left he lt
    have start : H τ < a.val * E := paid.trans_le (mul_le_mul_of_nonneg_right a.property.1 he.le)
    obtain ⟨w,tw,wz,eq,gt⟩ := strip_last tz.le hc start.le endpt
    refine ⟨w,⟨tw.lt_of_ne (fun h => start.ne (h.symm ▸ eq)),wz.le⟩,eq,?_⟩
    intro q hq
    rcases hq.2.eq_or_lt with rfl|lt'
    · exact endpt
    exact gt _ ⟨hq.1,lt'⟩
  choose f hf eq late using exists_last
  have order : StrictMono f := by
    intro a b ab
    have rise : H (f a) < H (f b) := by
      rw [eq a,eq b]
      exact mul_lt_mul_of_pos_right ab he
    rcases (lt_trichotomy (f a) (f b)) with h|h|h
    · exact h
    · exact False.elim (rise.ne (congrArg H h))
    · exact False.elim (rise.not_ge ((eq b).trans_lt (late b _ ⟨h,(hf a).2⟩)).le)
  refine ⟨f,order,fun a => ⟨hf a,eq a,late a⟩,?_⟩
  intro a b ab
  have ap := ep.trans_le a.property.1
  have sx := st.trans (hf a).1.le
  have xy := (order ab).le
  have yz := (hf b).2
  have h : b.val/a.val * H (f a) = H (f b) := by
    rw [eq a,eq b,← mul_assoc,div_mul_cancel₀ _ ap.ne']
  refine ⟨growth run hv sx xy yz zt ((one_le_div ap).mpr ab.le) h.le,?_⟩
  rw [leg run hv sx xy yz zt A l k (fun t ht => pos t ⟨(hf a).1.trans_le ht.1,ht.2.trans yz⟩)]
  change Real.log (H (f b) / H (f a)) = _
  rw [eq a,eq b,mul_div_mul_right _ _ he.ne']

/-- Signed amounts have a common unit even at different deadlines. -/
theorem amount (run : Run u g s T) (hv : Allowance V) (sx : s ≤ x)
    (xy : x ≤ y) (yz : y ≤ z) (zt : z < T) (A l : ℝ) (k : ℕ) (i : Lattice) :
    stock u g V A l k i z y - stock u g V A l k i z x =
      ∫ t in x..y, earlierSigned u g V A l k i t := by
  have sy := sx.trans xy
  have yt := yz.trans_lt zt
  have sr := earlierSigned_integrable run hv sx xy yt A l k i
  have se := (rowRate_cont run sx xy yt i).intervalIntegrable_of_Icc xy (μ := volume)
  have pay : IntervalIntegrable (charge u g V A l k i) volume x y := se.sub sr
  have rest : IntervalIntegrable (charge u g V A l k i) volume y z :=
    ((rowRate_cont run sy yz zt i).intervalIntegrable_of_Icc yz).sub
      (earlierSigned_integrable run hv sy yz zt A l k i)
  unfold stock
  rw [← intervalIntegral.integral_add_adjacent_intervals pay rest]
  unfold charge
  rw [intervalIntegral.integral_sub se sr, rowRate_integral run sx xy yt]
  ring

/-- Same charge rule, later deadline. Every earlier stock shifts by
the same constant, so subtract in work units before combining claims. -/
theorem rebase (run : Run u g s T) (hv : Allowance V) (sx : s ≤ x)
    (xy : x ≤ y) (yz : y ≤ z) (zt : z < T) (A l : ℝ) (k : ℕ) (i : Lattice) :
    stock u g V A l k i z x = stock u g V A l k i y x +
      ∫ t in y..z, charge u g V A l k i t := by
  have sy := sx.trans xy
  have yt := yz.trans_lt zt
  have pay : IntervalIntegrable (charge u g V A l k i) volume x y :=
    ((rowRate_cont run sx xy yt i).intervalIntegrable_of_Icc xy).sub
      (earlierSigned_integrable run hv sx xy yt A l k i)
  have rest : IntervalIntegrable (charge u g V A l k i) volume y z :=
    ((rowRate_cont run sy yz zt i).intervalIntegrable_of_Icc yz).sub
      (earlierSigned_integrable run hv sy yz zt A l k i)
  unfold stock
  rw [← intervalIntegral.integral_add_adjacent_intervals pay rest, add_assoc]

/-- One interior date pays both relative rates, uniformly over the
extra erasures. The energy derivative is taken from the motion. -/
theorem peak (hv : Allowance V) (ha : 1 ≤ A) (hl : 0 < l) (small : l ≤ 1)
    (xy : x < y) (yz : y ≤ z)
    (hi : ∀ t ∈ Ioo x y, Above V A (u t) i) {L : ℝ} (lp : 0 < L)
    (legPrice : (∫ t in x..y, earlierSigned u g V A l k i t / stock u g V A l k i z t) = L) :
    ∃ t ∈ Ioo x y, 0 < ‖(u t).val i‖ ∧ 0 < earlierSigned u g V A l k i t ∧
      L / (y-x) * ‖(u t).val i‖^2 ≤ rowRate u g t i ∧
      ∀ S : Finset Lattice, S.card ≤ k →
        L / (y-x) * ‖(u t).val i‖^2 ≤ keptWork V A (u t) S i := by
  let F := fun t => earlierSigned u g V A l k i t / stock u g V A l k i z t
  have price : (∫ t in Ioo x y, F t) = L := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le xy.le]
    exact legPrice
  have fi : IntegrableOn F (Ioo x y) volume := by
    by_contra h
    exact lp.ne ((integral_undef h).symm.trans price)
  obtain ⟨t,ht,f⟩ := exists_setAverage_le
    (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr xy)).ne')
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) fi
  rw [setAverage_eq,measureReal_def,Real.volume_Ioo,ENNReal.toReal_ofReal
    (sub_nonneg.mpr xy.le),smul_eq_mul,price,← div_eq_inv_mul] at f
  have pos : 0 < ‖(u t).val i‖ :=
    lt_of_le_of_lt (mul_nonneg (zero_le_one.trans ha) (hv.nn i)) (hi t ht)
  have high : ‖(u t).val i‖^2 ≤ stock u g V A l k i z t :=
    le_add_of_nonneg_right (intervalIntegral.integral_nonneg (ht.2.le.trans yz)
      (fun _ _ => charge_nn ..))
  have good := (le_div_iff₀ ((pow_pos pos 2).trans_le high)).mp f
  have bound := (mul_le_mul_of_nonneg_left high
    (div_pos lp (sub_pos.mpr xy)).le).trans good
  exact ⟨t,ht,pos,(mul_pos (div_pos lp (sub_pos.mpr xy)) (pow_pos pos 2)).trans_le bound,
    bound.trans (min_le_left ..),fun S hS =>
    bound.trans (retained hv ha hl small (hi t ht) g S hS)⟩

end Receipt

/-- One choice of dates works for every comparison, including
overlapping comparisons. Only the signed amounts on disjoint pieces
can be added without an overlap correction. -/
def ReceiptLevels (u g : ℝ → State) (b₀ z : ℝ) (V : Lattice → ℝ)
    (A l ε : ℝ) (k : ℕ) (i : Lattice) : Prop :=
  ∃ τ ∈ Ico b₀ z, (∀ t ∈ Ioc τ z, Above V A (u t) i) ∧
    ∃ f : Icc ε 1 → ℝ, StrictMono f ∧
      (∀ a, f a ∈ Ioc τ z ∧ Receipt.stock u g V A l k i z (f a) = a.val * ‖(u z).val i‖^2 ∧
        ∀ t ∈ Ioc (f a) z, a.val * ‖(u z).val i‖^2 < Receipt.stock u g V A l k i z t) ∧
      ∀ a b, a < b →
        b.val/a.val * ‖(u (f a)).val i‖^2 ≤ ‖(u (f b)).val i‖^2 ∧
        (∫ t in (f a)..(f b), earlierSigned u g V A l k i t) =
          (b.val-a.val) * ‖(u z).val i‖^2 ∧
        (∫ t in (f a)..(f b), earlierSigned u g V A l k i t / Receipt.stock u g V A l k i z t) =
          Real.log (b.val/a.val) ∧
        ∃ t ∈ Ioo (f a) (f b), 0 < ‖(u t).val i‖ ∧ 0 < earlierSigned u g V A l k i t ∧
          Real.log (b.val/a.val) / (f b-f a) * ‖(u t).val i‖^2 ≤ rowRate u g t i ∧
          ∀ S : Finset Lattice, S.card ≤ k →
            Real.log (b.val/a.val) / (f b-f a) * ‖(u t).val i‖^2 ≤ keptWork V A (u t) S i

theorem Receipt.levels_of_opening (run : Run u g s T) (hb : b₀ ∈ Ico s T)
    (zt : z < T) (hv : Allowance V) (ha : 1 ≤ A) (hl : l ∈ Ioo (0:ℝ) 1)
    (he : 0 < ε) (hτ : τ ∈ Ico b₀ z) (above : ∀ w ∈ Ioc τ z, Above V A (u w) i)
    (low : Receipt.stock u g V A l k i z τ < ε*‖(u z).val i‖^2) :
    ReceiptLevels u g b₀ z V A l ε k i := by
  have st := hb.1.trans hτ.1
  obtain ⟨f,ord,hf,both⟩ := Receipt.cuts run hv st hτ.2 zt ha he above low
  refine ⟨τ,hτ,above,f,ord,hf,?_⟩
  intro a b ab
  obtain ⟨grow,price⟩ := both a b ab
  have xy := ord ab
  have sx := st.trans (hf a).1.1.le
  have yz := (hf b).1.2
  have pos := Real.log_pos ((one_lt_div (he.trans_le a.property.1)).mpr ab)
  refine ⟨grow,?_,price,Receipt.peak hv ha hl.1 hl.2.le xy yz (fun t ht =>
    above t ⟨(hf a).1.1.trans ht.1,ht.2.le.trans yz⟩) pos price⟩
  rw [← Receipt.amount run hv sx xy.le yz zt A l k i,(hf a).2.1,(hf b).2.1,sub_mul]

theorem EarlierOrder.opening (order : EarlierOrder u g s b₀ z V A l ε k i)
    (run : Run u g s T) (hb : b₀ ∈ Ico s T) (zt : z < T) (hv : Allowance V) :
    ∃ τ ∈ Ico b₀ z, (∀ w ∈ Ioc τ z, Above V A (u w) i) ∧
      Receipt.stock u g V A l k i z τ < ε*‖(u z).val i‖^2 := by
  obtain ⟨τ,hτ,above,paid,_⟩ := order
  have st := hb.1.trans hτ.1
  have start := Receipt.amount run hv st hτ.2.le le_rfl zt A l k i
  rw [show Receipt.stock u g V A l k i z z = ‖(u z).val i‖^2 by simp [Receipt.stock]] at start
  exact ⟨τ,hτ,above,by linarith only [paid.2,start]⟩

theorem EarlierOrder.levels (order : EarlierOrder u g s b₀ z V A l ε k i)
    (run : Run u g s T) (hb : b₀ ∈ Ico s T) (zt : z < T) (hv : Allowance V)
    (ha : 1 ≤ A) (hl : l ∈ Ioo (0:ℝ) 1) (he : 0 < ε) :
    ReceiptLevels u g b₀ z V A l ε k i := by
  obtain ⟨τ,hτ,above,low⟩ := order.opening run hb zt hv
  exact Receipt.levels_of_opening run hb zt hv ha hl he hτ above low

end
end APulso.CutFlow
