import APulso.TallyBand

/-! Cancel the length, ratio and frequency costs only after fixing a
single octave. The resulting number does not depend on the clock L. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

variable {α σ C K h L D N Z d M : ℝ}

/-- The two alternatives used to choose an octave. Here Q = L√h. -/
def Paying (α Q h N Z : ℝ) : Prop :=
  (α*Q)^5 < Z^5*(Q*h*N^3) ∨ (α*Q)^8*(Q*h*N^3)^2 < Z^8

def octavePrice (α σ C : ℝ) := min (α^5/8) (α^8/(4*C/σ^2)^3)

theorem octavePrice_pos (ap : 0 < α) (sp : 0 < σ) (cp : 0 < C) :
    0 < octavePrice α σ C := by unfold octavePrice; positivity

private theorem octave_lower (ap : 0 < α) (sp : 0 < σ) (cp : 0 < C)
    (hp : 0 < h) (lp : 0 < L) (np : 0 < N) (zp : 0 < Z) (dp : 0 < D)
    (pay : Paying α (L*Real.sqrt h) h N Z)
    (coarse : D ≤ 2*Z) (fine : σ^2 * D ≤ 4*C*L^2*N^3*h^2) :
    octavePrice α σ C * (h*L^4*D^3) ≤ Z^8*N^3 := by
  let Q := L * Real.sqrt h
  have qp : 0 < Q := by unfold Q; positivity
  have q4 : Q^4 = L^4*h^2 := by
    rw [show Q = L * Real.sqrt h from rfl,mul_pow,
      show (Real.sqrt h)^4 = ((Real.sqrt h)^2)^2 by ring,Real.sq_sqrt hp.le]
  rcases pay with first|second
  · change (α*Q)^5 < Z^5*(Q*h*N^3) at first
    have lower : α^5*L^4*h ≤ Z^5*N^3 := by
      apply le_of_mul_le_mul_right _ (mul_pos qp hp)
      refine le_trans ?_ (first.le.trans_eq (by ring))
      rw [mul_pow,show Q^5 = Q^4*Q by ring,q4]
      exact le_of_eq (by ring)
    refine (mul_le_mul_of_nonneg_right (min_le_left ..)
      (by positivity : 0 ≤ h*L^4*D^3)).trans ?_
    calc
      _ = α^5*L^4*h*(D^3/8) := by ring
      _ ≤ Z^5*N^3*((2*Z)^3/8) := mul_le_mul lower
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ dp.le coarse 3) (by norm_num))
        (by positivity) (by positivity)
      _ = _ := by ring
  · change (α*Q)^8*(Q*h*N^3)^2 < Z^8 at second
    have e : D ≤ (4*C/σ^2)*(L^2*N^3*h^2) := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos sp)
      exact fine.trans_eq (by field_simp)
    refine (mul_le_mul_of_nonneg_right (min_le_right ..)
      (by positivity : 0 ≤ h*L^4*D^3)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le e 3) (by positivity : 0 ≤ h*L^4))
      (by positivity : 0 ≤ α^8/(4*C/σ^2)^3)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right second.le
      (by positivity : 0 ≤ N^3))
    have q2 : Q^2 = L^2*h := by unfold Q; rw [mul_pow, Real.sq_sqrt hp.le]
    rw [mul_pow α,show Q^8 = (Q^4)^2 by ring,q4,mul_pow (Q*h),mul_pow Q,q2]
    field_simp

def bandPrice (α σ C K : ℝ) :=
  ((σ^2/5)^2 / 16 * octavePrice α σ C) /
    ((1+C)*(4*C^2 + 4*C*K^2)*(32*C/σ)^2)

theorem bandPrice_pos (ap : 0 < α) (sp : 0 < σ) (cp : 0 < C) (K : ℝ) :
    0 < bandPrice α σ C K := by
  have := octavePrice_pos ap sp cp
  unfold bandPrice
  positivity

theorem bandPrice_le (ap : 0 < α) (sp : 0 < σ) (cp : 0 < C)
    (hp : 0 < h) (lp : 0 < L) (np : 0 < N) (zp : 0 < Z) (dp : 0 < D) (mn : 0 ≤ M)
    (pay : Paying α (L*Real.sqrt h) h N Z)
    (coarse : D ≤ 2*Z) (fine : σ^2 * D ≤ 4*C*L^2*N^3*h^2)
    (delay : d*N^4*Z^4 ≤ (32*C*L*D/σ)^2)
    (moment : (σ^2/5)^2 * (Z/2)^4 ≤
      M * (h*((1+C)*d)) * (D*((4*C^2 + 4*C*K^2)*L^2*N))) :
    bandPrice α σ C K ≤ M := by
  let B := 4*C^2 + 4*C*K^2
  have bp : 0 < B := by unfold B; positivity
  have low := octave_lower ap sp cp hp lp np zp dp pay coarse fine
  unfold bandPrice
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < h*L^4*D^3)
  rw [mul_assoc ((σ^2/5)^2 / 16)]
  refine (mul_le_mul_of_nonneg_left low (by positivity)).trans ?_
  calc
    _ = (σ^2/5)^2 * (Z/2)^4 * (Z^4*N^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right moment (by positivity : 0 ≤ Z^4*N^3)
    _ = M*h*(1+C)*D*B*L^2 * (d*N^4*Z^4) := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left delay (by positivity : 0 ≤ M*h*(1+C)*D*B*L^2)
    _ = _ := by unfold B; ring

end
end APulso.CutFlow
