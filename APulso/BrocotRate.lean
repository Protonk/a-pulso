import Toromi.FlowEnergy
import Toromi.MildState

/-! Differentiating a Fourier quadratic form along a Toromi coast.
The multiplier may grow up to the squared frequency. A single Hilbert
pairing supplies both the derivative and continuity of the integrand. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Set
open scoped InnerProductSpace
noncomputable section

def meter (w : Lattice → ℝ) (v : State) : ℝ := ∑' k, w k * ‖v.val k‖ ^ 2

def transfer (w : Lattice → ℝ) (v : State) : ℝ :=
  ∑' k, w k * (inner ℂ (v.val k) (bilinear v.val v.val k)).re

def dissipation (w : Lattice → ℝ) (v : State) : ℝ :=
  ∑' k, w k * length k ^ 2 * ‖v.val k‖ ^ 2

variable {w : Lattice → ℝ}

private def scale {n : ℕ} (hn : 1 ≤ n) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ length k ^ 2) : Hilbert →L[ℝ] Hilbert :=
  lp.mapCLM 2 (fun k => (Real.sqrt (w k) / length k ^ n) • ContinuousLinearMap.id ℝ CVec)
    zero_le_one (fun k => by
      apply (norm_smul_le ..).trans
      apply mul_le_one₀ _ (norm_nonneg _) ContinuousLinearMap.norm_id_le
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold length; positivity)]
      by_cases h : length k = 0
      · simp [h,show n ≠ 0 by omega]
      have hk : k ≠ 0 := by
        rintro rfl
        simp [length,vector,EuclideanSpace.norm_eq,Fin.sum_univ_three] at h
      apply div_le_one_of_le₀ _ (pow_nonneg (norm_nonneg _) _)
      exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,(hw k).2⟩).trans
        (le_self_pow₀ (frequency_gap hk) (by omega)))

private theorem read_row {n : ℕ} (hn : 1 ≤ n) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ length k ^ 2)
    (X : Hilbert) (a : Coeffs) (h : ∀ k, X k = weighted n a k) (k : Lattice) :
    scale hn hw X k = Real.sqrt (w k) • a k := by
  change (Real.sqrt (w k) / length k ^ n) • X k = _
  rw [h,weighted,smul_smul]
  by_cases hz : length k = 0
  · have z := hw k
    rw [hz] at z
    simp [show w k = 0 by linarith]
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hz)]

abbrev reader (hw : ∀ k, 0 ≤ w k ∧ w k ≤ length k ^ 2) := scale (n := 3) (by decide) hw

theorem read_meter (hw : ∀ k, 0 ≤ w k ∧ w k ≤ length k ^ 2) (v : State) :
    ‖reader (w := w) hw (hilbert3 v)‖ ^ 2 = meter w v := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change (∑' k, inner ℂ (reader (w := w) hw (hilbert3 v) k) (reader (w := w) hw (hilbert3 v) k)).re = _
  rw [Complex.re_tsum (lp.summable_inner ..)]
  apply tsum_congr
  intro k
  rw [read_row (n := 3) (by decide) hw _ v.val (fun _ => rfl),
    show (inner ℂ (Real.sqrt (w k) • v.val k) (Real.sqrt (w k) • v.val k)).re =
      ‖Real.sqrt (w k) • v.val k‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) (Real.sqrt (w k) • v.val k),
    norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hw k).1]

def mild (u : State) : MildState.State :=
  ⟨hilbert3 u, MildState.even_weight (fun k => length k ^ 3)
    (fun k => by rw [MildState.length_neg]) u.property.1⟩

theorem raw_mild (u : State) : MildState.raw (mild u) = u.val := by
  funext k
  change (length k ^ 3)⁻¹ • (length k ^ 3 • u.val k) = _
  by_cases hk : k = 0
  · simp [hk,u.property.1.1]
  exact inv_smul_smul₀ (ne_of_gt (pow_pos (lt_of_lt_of_le zero_lt_one (frequency_gap hk)) _)) _

private theorem transfer_sum (hw : ∀ k, 0 ≤ w k ∧ w k ≤ length k ^ 2) (u : State) :
    HasSum (fun k => w k * (inner ℂ (u.val k) (bilinear u.val u.val k)).re)
      (inner ℂ (reader hw (hilbert3 u))
        (scale (n := 2) (by decide) hw (MildState.product (mild u) (mild u) : Hilbert))).re := by
  let X := reader hw (hilbert3 u)
  let B := scale (n := 2) (by decide) hw (MildState.product (mild u) (mild u) : Hilbert)
  refine (Complex.hasSum_re (lp.summable_inner X B).hasSum).congr_fun ?_
  intro k
  have bm : B k = Real.sqrt (w k) • bilinear u.val u.val k := by
    rw [← raw_mild u]
    exact read_row (n := 2) (by decide) hw _ _ (MildState.product_modes (mild u) (mild u)) k
  rw [show X k = _ from read_row (n := 3) (by decide) hw _ u.val (fun _ => rfl) k,bm]
  change _ = (inner ℂ ((Real.sqrt (w k) : ℂ) • u.val k)
    ((Real.sqrt (w k) : ℂ) • bilinear u.val u.val k)).re
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,← mul_assoc,← sq,Real.sq_sqrt (hw k).1]

theorem transfer_continuousOn (hw : ∀ k, 0 ≤ w k ∧ w k ≤ length k ^ 2)
    {v : ℝ → State} {I : Set ℝ} (c : ContinuousOn (fun t => hilbert3 (v t)) I) :
    ContinuousOn (fun t => transfer w (v t)) I := by
  have cm : ContinuousOn (fun t => mild (v t)) I :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr c
  have cp := MildState.bounded_product.continuous.comp_continuousOn (cm.prodMk cm)
  unfold transfer
  simp_rw [(transfer_sum hw _).tsum_eq]
  exact Complex.continuous_re.comp_continuousOn
    (((reader hw).continuous.comp_continuousOn c).inner
      ((scale (n := 2) (by decide) hw).continuous.comp_continuousOn
        (continuous_subtype_val.comp_continuousOn cp)))

private theorem dissipation_sum (hw : ∀ k, 0 ≤ w k ∧ w k ≤ length k ^ 2) (u : State) :
    HasSum (fun k => w k * length k ^ 2 * ‖u.val k‖ ^ 2)
      (inner ℂ (reader hw (hilbert3 u))
        (scale (n := 1) (by decide) hw (hilbert3 u))).re := by
  let X := reader hw (hilbert3 u)
  let L := scale (n := 1) (by decide) hw (hilbert3 u)
  refine (Complex.hasSum_re (lp.summable_inner X L).hasSum).congr_fun ?_
  intro k
  have lm : L k = Real.sqrt (w k) • (length k ^ 2 • u.val k) := by
    apply read_row (n := 1) (by decide) hw _ (fun j => length j ^ 2 • u.val j) _ k
    intro j
    change length j ^ 3 • u.val j = length j ^ 1 • (length j ^ 2 • u.val j)
    rw [smul_smul,← pow_add]
  rw [show X k = _ from read_row (n := 3) (by decide) hw _ u.val (fun _ => rfl) k,lm]
  change _ = (inner ℂ ((Real.sqrt (w k) : ℂ) • u.val k)
    ((Real.sqrt (w k) : ℂ) • (((length k ^ 2 : ℝ) : ℂ) • u.val k))).re
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,← mul_assoc,← sq,Real.sq_sqrt (hw k).1,
    inner_smul_right,Complex.re_ofReal_mul,← mul_assoc]
  exact congrArg ((w k * length k ^ 2)*·) (inner_self_eq_norm_sq (𝕜 := ℂ) (u.val k)).symm

theorem transfer_summable (hw : ∀ k, 0 ≤ w k ∧ w k ≤ length k ^ 2) (u : State) :
    Summable (fun k => w k * (inner ℂ (u.val k) (bilinear u.val u.val k)).re) :=
  (transfer_sum hw u).summable

theorem dissipation_summable (hw : ∀ k, 0 ≤ w k ∧ w k ≤ length k ^ 2) (u : State) :
    Summable (fun k => w k * length k ^ 2 * ‖u.val k‖ ^ 2) :=
  (dissipation_sum hw u).summable

private theorem rate_pair (hw : ∀ k, 0 ≤ w k ∧ w k ≤ length k ^ 2) (u : State) :
    transfer w u - dissipation w u =
      (inner ℂ (reader hw (hilbert3 u))
        (scale (n := 2) (by decide) hw (MildState.product (mild u) (mild u) : Hilbert) -
        scale (n := 1) (by decide) hw (hilbert3 u))).re := by
  rw [inner_sub_right, Complex.sub_re]
  exact congrArg₂ (· - ·) (transfer_sum hw u).tsum_eq (dissipation_sum hw u).tsum_eq

theorem meter_rate (hw : ∀ k, 0 ≤ w k ∧ w k ≤ length k ^ 2) (v : State) {t : ℝ}
    (ht : 0 ≤ t) (live : before (PeriodicIVP.flow.limit v) t) :
    HasDerivWithinAt (fun s => meter w (PeriodicIVP.flow.value v s))
      (2 * (transfer w (PeriodicIVP.flow.value v t) - dissipation w (PeriodicIVP.flow.value v t)))
      (Ici t) t := by
  let : InnerProductSpace ℝ Hilbert := InnerProductSpace.rclikeToReal ℂ Hilbert
  let d := PeriodicIVP.flow.equation v t ht live
  let u := PeriodicIVP.flow.value v t
  have dy : reader hw d.du =
      scale (n := 2) (by decide) hw (MildState.product (mild u) (mild u) : Hilbert) -
      scale (n := 1) (by decide) hw (hilbert3 u) := by
    apply lp.ext
    funext k
    have bm := read_row (n := 2) (by decide) hw _ _ (MildState.product_modes (mild u) (mild u)) k
    rw [raw_mild] at bm
    have lm : scale (n := 1) (by decide) hw (hilbert3 u) k =
        Real.sqrt (w k) • (length k ^ 2 • u.val k) := by
      apply read_row (n := 1) (by decide) hw _ (fun j => length j ^ 2 • u.val j) _ k
      intro j
      change length j ^ 3 • u.val j = length j ^ 1 • (length j ^ 2 • u.val j)
      rw [smul_smul,← pow_add]
    rw [lp.coeFn_sub, Pi.sub_apply, bm, lm, read_row (n := 3) (by decide) hw _ _ d.equation]
    simp only [u,vectorField,one_smul,PeriodicStability.laplacian,
      neg_smul,smul_add,smul_neg,sub_eq_neg_add]
  have right := ((reader hw).hasFDerivAt.comp_hasDerivWithinAt t d.right).norm_sq
  change HasDerivWithinAt (fun s => ‖reader hw (hilbert3 (PeriodicIVP.flow.value v s))‖ ^ 2)
    (2 * (inner ℂ (reader hw (hilbert3 u)) (reader hw d.du)).re) (Ici t) t at right
  simp_rw [read_meter,dy] at right
  rw [rate_pair hw]
  exact right

theorem meter_balance (hw : ∀ k, 0 ≤ w k ∧ w k ≤ length k ^ 2) (v : State) {b t : ℝ}
    (hb : 0 ≤ b) (bt : b ≤ t) (live : before (PeriodicIVP.flow.limit v) t) :
    (∫ s in b..t, 2 * (transfer w (PeriodicIVP.flow.value v s) -
      dissipation w (PeriodicIVP.flow.value v s))) =
      meter w (PeriodicIVP.flow.value v t) - meter w (PeriodicIVP.flow.value v b) := by
  have c := (PeriodicIVP.flow.continuous3 v t (hb.trans bt) live).mono
    (show Icc b t ⊆ Icc 0 t from fun _ hx => ⟨hb.trans hx.1,hx.2⟩)
  have ce := ((reader hw).continuous.comp_continuousOn c).norm.pow 2
  change ContinuousOn (fun s => ‖reader hw (hilbert3 (PeriodicIVP.flow.value v s))‖ ^ 2)
    (Icc b t) at ce
  simp_rw [read_meter] at ce
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le bt ce
    (fun s hs => (meter_rate hw v (hb.trans hs.1.le)
      (fun m hm => hs.2.trans (live m hm))).Ioi_of_Ici)
  apply ContinuousOn.intervalIntegrable_of_Icc bt
  simp_rw [rate_pair hw]
  have cm : ContinuousOn (fun s => mild (PeriodicIVP.flow.value v s)) (Icc b t) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr c
  have cp := MildState.bounded_product.continuous.comp_continuousOn (cm.prodMk cm)
  exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    (((reader hw).continuous.comp_continuousOn c).inner
      (((scale (n := 2) (by decide) hw).continuous.comp_continuousOn
        (continuous_subtype_val.comp_continuousOn cp)).sub
        ((scale (n := 1) (by decide) hw).continuous.comp_continuousOn c))))

end
end APulso.Brocot
