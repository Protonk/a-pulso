import APulso.HistoryWindowBill
import APulso.HistoryCompact

/-! Price a whole window of histories above a fixed fraction of P.
Choose the length factor H before using compactness for the old allowance.
The resulting cutoff is uniform over the new allowances and the dates. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open Brocot TerminalRows Set MeasureTheory Real Finset
noncomputable section

variable {u g : ℝ → State} {s T l A ε : ℝ} {B : Lattice → ℝ}

/-- A fixed numerator divided by the band edge can be made small
relative to V and to its square root. -/
private theorem fixed_charge {K δ P X η : ℝ} (dp : 0 < δ) (pp : 0 < P) (hp : 0 < η)
    (large : (K/(η*δ))^2 ≤ P) (scale : 1 ≤ X*√P) :
    K/(δ*P) ≤ η*X := by
  have small := (div_le_iff₀' (mul_pos hp dp)).mp
    (le_of_sq_le_sq (large.trans_eq (sq_sqrt pp.le).symm) (sqrt_nonneg _))
  have extra : √P ≤ X * P := by
    simpa only [one_mul,mul_assoc,mul_self_sqrt pp.le] using
      mul_le_mul_of_nonneg_right scale (sqrt_nonneg P)
  apply (div_le_iff₀ (mul_pos dp pp)).mpr
  exact small.trans ((mul_le_mul_of_nonneg_left extra (mul_pos hp dp).le).trans_eq (by ring))

private theorem small_allowance (run : Run u g s T) (hb : Allowance B)
    (ep : 0 < ε) (lp : 0 < l) {δ M η : ℝ} (dp : 0 < δ) (mp : 0 < M) (hp : 0 < η) :
    ∃ H R : ℝ, 1 ≤ H ∧ ∀ {P V c b : ℝ} {C : Lattice → ℝ},
      R ≤ P → 1 ≤ P → 1 ≤ V*√P → s ≤ c → c ≤ b → b < T → Allowance C →
      (∀ i, ε*C i^2 ≤ windowCost u B c b l i) → slopeSize (u c) ≤ 2*M*P*V/H →
      (∫ x in c..b, slopeSize (u x)) ≤ 3*M*H*V →
      √(weightedSlope (δ*P) C) ≤ η*√V := by
  let D := ε*η^2/3
  have dd : 0 < D := by unfold D; positivity
  let H := max 1 (6*M/(D*δ))
  have ho : 1 ≤ H := le_max_left ..
  have hpos := zero_lt_one.trans_le ho
  let ρ := D*l^2/(18*M*H)
  have rp : 0 < ρ := by unfold ρ; positivity
  obtain ⟨W,small⟩ := hb.mix_compact rp
  let K := 4 * ∑' i, (length i * B i)^2
  refine ⟨H,max (W/δ) ((K/(D*δ))^2),ho,?_⟩
  intro P V c b C large po scale sc cb bt hc bill start whole
  have pp := zero_lt_one.trans_le po
  have vp := pos_of_mul_pos_left (zero_lt_one.trans_le scale) (sqrt_nonneg _)
  have old := fixed_charge dp pp dd ((le_max_right ..).trans large) scale
  have opening : 3 * slopeSize (u c) / (δ*P) ≤ D * V := by
    have choice : 6*M ≤ D*δ*H :=
      (div_le_iff₀' (mul_pos dd dp)).mp (le_max_right ..)
    calc
      _ ≤ 3 * (2*M*P*V/H) / (δ*P) := by gcongr
      _ = (6*M) * (V/(δ*H)) := by field_simp; norm_num
      _ ≤ (D*δ*H) * (V/(δ*H)) := by gcongr
      _ = D * V := by field_simp
  have mixing : 6/l^2 * (ρ * (∫ x in c..b, slopeSize (u x))) ≤ D * V := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left whole rp.le)
      (by positivity : 0 ≤ 6/l^2)).trans_eq ?_
    unfold ρ
    field_simp
    ring
  have large' := (div_le_iff₀' dp).mp ((le_max_left ..).trans large)
  have upper := window_weightedSlope run hb hc sc cb bt (mul_pos dp pp)
    (small _ large') bill
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  apply le_of_mul_le_mul_left _ ep
  rw [add_div] at upper
  refine upper.trans ((add_le_add (add_le_add old opening) mixing).trans_eq ?_)
  rw [mul_pow,sq_sqrt vp.le]
  unfold D
  ring

private theorem integrated_history (run : Run u g s T) (ha : 1 ≤ A) (k : ℕ)
    {N M V Q a b τ : ℝ} {C : Lattice → ℝ} (np : 0 < N) (mp : 0 < M) (vp : 0 < V)
    (tp : 0 < τ) (sa : s ≤ a) (ab : a ≤ b) (bt : b < T) (hc : Allowance C)
    (weighted : 10 * √312 * A * √(weightedSlope N C) ≤ τ/(2*M)*√V)
    (list : 2 * √(k * RelayLate.reserve (u s) g s T) / N ≤ τ/(2*M)*√V)
    (tail : (∫ x in a..b, slopeSize (u x)) ≤ M*(Q/√V))
    (F : Finset Lattice) (high : ∀ i ∈ F, N ≤ length i) :
    (∑ i ∈ F, ∫ x in a..b, historyCost C A k (u x) i) ≤ τ*Q := by
  have live : b ∈ Ico s T := ⟨sa.trans ab,bt⟩
  let X (i : Lattice) (x : ℝ) := historyCost C A k (u x) i
  have each (i) (_ : i ∈ F) : IntervalIntegrable (X i) volume a b :=
    ((historyCost_cont run live hc A k i).mono (Icc_subset_Icc_left sa)).intervalIntegrable_of_Icc ab
  have all : IntervalIntegrable (fun x => ∑ i ∈ F, X i x) volume a b := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum F each
  have major := (((run.arc b live).slope_cont.mono
    (Icc_subset_Icc_left sa)).intervalIntegrable_of_Icc (μ := volume) ab).const_mul (τ/M*√V)
  have point (x) (hx : x ∈ Icc a b) :
      (∑ i ∈ F, X i x) ≤ τ/M*√V * slopeSize (u x) := by
    have cap := run.energy_le (show x ∈ Ico s T from ⟨sa.trans hx.1,hx.2.trans_lt bt⟩)
    have small : 2 * √(k * energy (u x)) / N ≤ τ/(2*M)*√V :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg k))) zero_le_two)
        np.le).trans list
    have yn : 0 ≤ slopeSize (u x) := sq_nonneg _
    refine (historyCost_weighted_le (u x) hc ha k np F high).trans ?_
    rw [← div_mul_eq_mul_div]
    refine (add_le_add (mul_le_mul_of_nonneg_right weighted yn)
      (mul_le_mul_of_nonneg_right small yn)).trans_eq ?_
    ring
  have le := intervalIntegral.integral_mono_on ab all major point
  rw [intervalIntegral.integral_finsetSum each,intervalIntegral.integral_const_mul] at le
  exact le.trans ((mul_le_mul_of_nonneg_left tail (by positivity)).trans_eq (by field_simp))

/-- First choose H to control the opening slope, then choose the lower
cutoff R. The price is uniform over all later choices of dates,
allowances and finite sets of outputs. -/
theorem history_window_price (run : Run u g s T) (hb : Allowance B) (ha : 1 ≤ A)
    (ep : 0 < ε) (lp : 0 < l) (k : ℕ) {δ M τ : ℝ} (dp : 0 < δ) (mo : 1 ≤ M)
    (tp : 0 < τ) :
    ∃ H R : ℝ, 1 ≤ H ∧ ∀ {P V Q c a b : ℝ} {C : Lattice → ℝ},
      R ≤ P → 1 ≤ P → 1 ≤ V*√P → s ≤ c → c ≤ a → a ≤ b → b < T → Allowance C →
      (∀ i, ε*C i^2 ≤ windowCost u B c b l i) →
      slopeSize (u c) ≤ 2*M*P*V/H →
      (∫ x in c..b, slopeSize (u x)) ≤ 3*M*H*V →
      (∫ x in a..b, slopeSize (u x)) ≤ M*(Q/√V) →
      ∀ F : Finset Lattice, (∀ i ∈ F, δ*P ≤ length i) →
      (∑ i ∈ F, ∫ x in a..b, historyCost C A k (u x) i) ≤ τ*Q := by
  have mp := zero_lt_one.trans_le mo
  have ap := zero_lt_one.trans_le ha
  let K := 10 * √312 * A
  have kp : 0 < K := by unfold K; positivity
  let η := τ/(2*M)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨H,R,ho,cost⟩ := small_allowance run hb ep lp dp mp (div_pos hp kp)
  let L := 2 * √(k * RelayLate.reserve (u s) g s T)
  refine ⟨H,max R ((L/(η*δ))^2),ho,?_⟩
  intro P V Q c a b C large po scale sc ca ab bt hc bill start whole tail
  have pp := zero_lt_one.trans_le po
  have vp := pos_of_mul_pos_left (zero_lt_one.trans_le scale) (sqrt_nonneg _)
  have scale' : 1 ≤ √V * √P := by
    rw [← sqrt_mul vp.le,one_le_sqrt]
    refine scale.trans (mul_le_mul_of_nonneg_left ?_ vp.le)
    exact sqrt_le_iff.mpr ⟨pp.le,le_self_pow₀ po (by decide)⟩
  have list := fixed_charge dp pp hp ((le_max_right ..).trans large) scale'
  have weight := cost ((le_max_left ..).trans large) po scale sc (ca.trans ab)
    bt hc bill start whole
  refine integrated_history run ha k (mul_pos dp pp) mp vp tp (sc.trans ca) ab bt hc
    ?_ list tail
  refine (mul_le_mul_of_nonneg_left weight kp.le).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ kp.ne']

end
end APulso.CutFlow
