import APulso.CompanyRead

/-! At both dates compare the reading of the company to the whole
band. The floor on NZ controls the earlier interval. -/

namespace APulso.CutFlow
open Toromi.Sobolev Toromi.SuccessorProcedure Real Set
noncomputable section

variable {u g : ℝ → State} {r a t b T σ L C K α N Z D l P M δ : ℝ}
  {E : Lattice → ℝ} {R : Lattice → ℝ → ℝ} {F S : Finset Lattice} {z : ℝ × ℝ}

def fractionPrice (δ σ C K P : ℝ) : ℝ := δ / (2*C*(64*C/(σ*P)+K))

theorem fractionPrice_pos (dp : 0 < δ) (sp : 0 < σ) (cp : 0 < C) (kp : 0 < K)
    (hp : 0 < P) : 0 < fractionPrice δ σ C K P := by
  unfold fractionPrice
  positivity

/-- Multiply the work bound by the same scale x as the reading.
The two scales both satisfy xN ≤ BL. -/
private theorem scaled_fraction {B x W V : ℝ} (bp : 0 < B) (cp : 0 < C)
    (lp : 0 < L) (root : √L ≤ L) (dp : 0 < δ) (xp : 0 < x)
    (work : W ≤ C*L*√L*(2*N)) (size : x*N ≤ B*L) (read : δ ≤ x*V) :
    δ/(2*C*B) * W ≤ L^3 * V := by
  have upper : x*W ≤ 2*C*B * L^3 := by
    calc
      _ ≤ x*(C*L*√L*(2*N)) := mul_le_mul_of_nonneg_left work xp.le
      _ = 2*C*L*√L*(x*N) := by ring
      _ ≤ 2*C*L*√L*(B*L) := mul_le_mul_of_nonneg_left size (by positivity)
      _ ≤ 2*C*L*L*(B*L) := by gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ xp
  calc
    _ = δ/(2*C*B)*(x*W) := by ring
    _ ≤ δ/(2*C*B)*(2*C*B*L^3) := mul_le_mul_of_nonneg_left upper (by positivity)
    _ = L^3*δ := by field_simp
    _ ≤ L^3*(x*V) := mul_le_mul_of_nonneg_left read (by positivity)
    _ = _ := by ring

theorem company_fraction (h : GuardedBand u g r a t b T σ L C K α N Z D R l F)
    (hp : 0 < P) (floor : P ≤ N*Z) (kp : 0 < K)
    (read : CompanyReading u g r a t b L δ M E R l z S) (dp : 0 < δ) :
    fractionPrice δ σ C K P * (∑ i ∈ F, receiving u g r z.1 i) ≤
      L^3 * (∑ i ∈ S, receiving u g r z.1 i) ∧
    fractionPrice δ σ C K P * (∑ i ∈ F, matched u g r z.2 i) ≤
      L^3 * (∑ i ∈ S, matched u g r z.2 i) := by
  have cp := zero_lt_one.trans_le h.cap.one
  have lp := zero_lt_one.trans_le h.cap.scale
  have root : √L ≤ L := sqrt_le_iff.mpr ⟨lp.le,le_self_pow₀ h.cap.scale (by decide)⟩
  have sp := h.margin
  have np := zero_lt_one.trans_le h.np
  have zp := h.zp
  have early := sub_pos.mpr h.early
  have late := sub_pos.mpr h.late
  let B := 64*C/(σ*P)+K
  have bp : 0 < B := by unfold B; positivity
  have first : √(t-a)*N ≤ B*L := by
    have time : √(t-a)*N^2*Z^2 ≤ 32*C*L*D/σ := by
      have := h.dp
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,sq_sqrt early.le,← pow_mul,← pow_mul]
      exact h.delay
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right kp.le) lp.le)
    apply le_of_mul_le_mul_right _ (mul_pos hp zp)
    calc
      _ ≤ √(t-a)*N*(N*Z*Z) := by gcongr
      _ = √(t-a)*N^2*Z^2 := by ring
      _ ≤ 32*C*L*D/σ := time
      _ ≤ 32*C*L*(2*Z)/σ := by gcongr; exact h.coarse
      _ = _ := by field_simp; norm_num
  have second : √L*√(b-t)*N ≤ B*L := by
    have nk : √(b-t)*N ≤ K := by
      apply le_of_sq_le_sq _ kp.le
      rw [mul_pow,sq_sqrt late.le,mul_comm]
      exact h.nk
    rw [mul_assoc,mul_comm B]
    exact mul_le_mul root (nk.trans (le_add_of_nonneg_left (by positivity))) (by positivity) lp.le
  have work (y : ℝ) (hy : y ∈ Icc r b) :
      (∑ i ∈ F, ‖out (u y) {i}‖) ≤ C*L*√L*(2*N) := by
    simpa only [out,Finset.sum_singleton,norm_neg,Real.norm_eq_abs] using
      h.cap.work y hy (2*N) (by linarith only [h.np]) F (fun i hi => (h.band i hi).2)
  have hx : z.1 ∈ Icc r b := ⟨h.ra.trans read.early.1.le,(read.early.2.trans h.late).le⟩
  have hy : z.2 ∈ Icc r b := ⟨h.ra.trans (h.early.trans read.late.1).le,read.late.2.le⟩
  constructor
  · refine scaled_fraction bp cp lp root dp (sqrt_pos.mpr early) ?_ first read.scaled.1.le
    exact (Finset.sum_le_sum fun i _ => receiving_le u g r z.1 i).trans (work z.1 hx)
  · refine scaled_fraction bp cp lp root dp (by positivity) ?_ second ?_
    · exact (Finset.sum_le_sum fun i _ => matched_le u g r z.2 i).trans (work z.2 hy)
    · rw [mul_assoc]
      exact read.scaled.2.1.le

end
end APulso.CutFlow
