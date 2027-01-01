import APulso.CompanyRegion

/-! A fixed amount of the guide's square remains on any set of
date pairs keeping half the guaranteed trimmed integral. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Real

variable {u g : ℝ → State} {s r a t b T σ L C K α N Z D l : ℝ}
  {R : Lattice → ℝ → ℝ} {F : Finset Lattice} {U : Lattice → ℝ}

variable {J : Finset Lattice} {P Q : Lattice → ℝ → ℝ} {m c X Y : ℝ}
  {Ω : Set (ℝ × ℝ)}

def companyPrice (α σ C K : ℝ) := bandPrice α σ C K / 1048576

theorem companyPrice_pos (ap : 0 < α) (sp : 0 < σ) (cp : 0 < C) (K : ℝ) :
    0 < companyPrice α σ C K :=
  div_pos (bandPrice_pos ap sp cp K) (by norm_num)

private theorem company_price (h : GuardedBand u g r a t b T σ L C K α N Z D R l F) (ap : 0 < α)
    {H : ℝ} (hn : 0 ≤ H)
    (bound : (σ^2/640*Z)^2 ≤
      H*((32*√(D*((4*C^2+4*C*K^2)*L^2*N))/Z)^2*((b-t)*((1+C)*(t-a))))) :
    companyPrice α σ C K ≤ H := by
  have zp := h.zp
  have cp := zero_lt_one.trans_le h.cap.one
  have n := zero_lt_one.trans_le h.np
  have dp := h.dp
  have lp := zero_lt_one.trans_le h.cap.scale
  unfold companyPrice
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1048576)]
  refine bandPrice_le ap h.margin cp (sub_pos.mpr h.late) lp n zp dp
    (by positivity) h.pay h.coarse h.fine h.delay ?_
  rw [div_pow,mul_pow 32,Real.sq_sqrt (by positivity)] at bound
  have le := mul_le_mul_of_nonneg_right bound (sq_nonneg Z)
  field_simp at le
  linarith only [le]

theorem GuardedBand.region_price (h : GuardedBand u g r a t b T σ L C K α N Z D R l F)
    (ap : 0 < α) (rates : CompanyRates J F (protectedEarly u g r a t σ L R l)
      (protectedRate R l (upperStrip u g r t σ)) P Q U (fun p => ‖(u t).val p‖^2)
      (loss u t b) (receiptWeight u a t L) a t b σ L C N Z D
      ((512*C/σ)*(b-t)*L^2*N^3/Z) (32*√(D*((4*C^2+4*C*K^2)*L^2*N))/Z)) (ho : NullMeasurableSet Ω (companyMeasure a t b))
    (high : σ^2/640*Z ≤ ∫ z, Ω.indicator
      (fun z => rectSum J P Q (fun i => ‖(u t).val i‖^2) z.1 z.2) z ∂companyMeasure a t b) :
    companyPrice α σ C K ≤ ∫ z, Ω.indicator (fun z =>
      (rectSum F (protectedEarly u g r a t σ L R l) (protectedRate R l (upperStrip u g r t σ))
        U z.1 z.2)^2) z ∂companyMeasure a t b := by
  have zp := h.zp
  have cp := zero_lt_one.trans_le h.cap.one
  have n := zero_lt_one.trans_le h.np
  have dp := h.dp
  have lp := zero_lt_one.trans_le h.cap.scale
  exact company_price h ap (integral_nonneg (indicator_nonneg fun _ _ => sq_nonneg _))
    ((pow_le_pow_left₀ (by positivity) high 2).trans (rates.test (by positivity) cp h.early h.late ho))

end
end APulso.CutFlow
