import APulso.TallyScale

/-! Spend the two different length bounds on omitted work. On the
earlier side the loss moment converts an energy cost to a loss cost. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

open Real

variable {α γ σ C K L h d Z D N ρ : ℝ}

/-- The price for the later side uses both frequency cutoffs. -/
def laterPrice (α γ K : ℝ) := min 1 (min (α^10/K) (α^8 * γ^5))

theorem laterPrice_pos (ap : 0 < α) (gp : 0 < γ) (kp : 0 < K) :
    0 < laterPrice α γ K := by unfold laterPrice; positivity

theorem later_price (ap : 0 < α) (gp : 0 < γ) (kp : 0 < K)
    (hp : 0 < h) (lo : 1 ≤ L) (np : 0 < N) (zp : 0 < Z)
    (high : N^2*h ≤ K^2) (low : γ ≤ L*h*N^2)
    (pay : Paying α (L*√h) h N Z) :
    laterPrice α γ K * (L*√h) ≤ N*Z^2 := by
  let P := laterPrice α γ K
  let Q := L*√h
  have lp := zero_lt_one.trans_le lo
  have pp : 0 < P := laterPrice_pos ap gp kp
  have qp : 0 < Q := by unfold Q; positivity
  have po : P ≤ 1 := min_le_left ..
  have q2 : Q^2 = L^2*h := by unfold Q; rw [mul_pow,sq_sqrt hp.le]
  change P*Q ≤ _
  rcases pay with one|two
  · change (α*Q)^5 < Z^5*(Q*h*N^3) at one
    have bill : P^5*K ≤ α^10 := by
      have small : P ≤ α^10/K := (min_le_right ..).trans (min_le_left ..)
      exact (le_div_iff₀ kp).mp ((pow_le_of_le_one pp.le po (by decide : 5 ≠ 0)).trans small)
    have cut : N * √h ≤ K := by
      apply le_of_sq_le_sq _ kp.le
      rwa [mul_pow,sq_sqrt hp.le]
    have room : N*h^2 ≤ K*Q^3 := by
      have r := mul_le_mul_of_nonneg_right cut (by positivity : 0 ≤ (√h)^3)
      rw [mul_assoc N,← pow_succ',show (√h)^4 = ((√h)^2)^2 by ring,sq_sqrt hp.le] at r
      exact r.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sqrt_nonneg _) (le_mul_of_one_le_left (sqrt_nonneg _) lo) 3) kp.le)
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < K*Q^5 by positivity)
    calc
      _ = P^5*K*Q^10 := by ring
      _ ≤ α^10*Q^10 := by gcongr
      _ = ((α*Q)^5)^2 := by ring
      _ ≤ (Z^5*(Q*h*N^3))^2 := by gcongr
      _ = (N*h^2)*(Z^10*N^5*Q^2) := by ring
      _ ≤ K*Q^3*(Z^10*N^5*Q^2) := by gcongr
      _ = _ := by ring
  · change (α*Q)^8*(Q*h*N^3)^2 < Z^8 at two
    have bill : P^4 ≤ α^8 * γ^5 :=
      (pow_le_of_le_one pp.le po (by decide : 4 ≠ 0)).trans
        ((min_le_right ..).trans (min_le_right ..))
    have room : γ^5 ≤ Q^6*h^2*N^10 := by
      calc
        _ ≤ (L*h*N^2)^5 := by gcongr
        _ ≤ (L*h*N^2)^5 * L := le_mul_of_one_le_right (by positivity) lo
        _ = _ := by rw [show Q^6 = (Q^2)^3 by ring,q2]; ring
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    calc
      _ = P^4*Q^4 := by ring
      _ ≤ α^8*γ^5*Q^4 := by gcongr
      _ ≤ α^8*(Q^6*h^2*N^10)*Q^4 := by gcongr
      _ = N^4*((α*Q)^8*(Q*h*N^3)^2) := by ring
      _ ≤ N^4*Z^8 := by gcongr
      _ = _ := by ring

theorem earlier_price (sp : 0 < σ) (cp : 0 < C) (hp : 0 < h) (lp : 0 < L)
    (np : 0 < N) (zp : 0 < Z) (dp : 0 < D) (dn : 0 ≤ d)
    (small : Z ≤ L*√h)
    (price : ρ * (h*L^4*D^3) ≤ Z^8*N^3)
    (delay : d*N^4*Z^4 ≤ (32*C*L*D/σ)^2) (rp : 0 < ρ) :
    ρ*σ/(32*C)*(D^2*L*√d) ≤ N*Z^4 := by
  have time : √d*N^2*Z^2 ≤ 32*C*L*D/σ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt dn,← pow_mul,← pow_mul]
    exact delay
  have z2 := pow_le_pow_left₀ zp.le small 2
  rw [mul_pow,sq_sqrt hp.le] at z2
  apply le_of_mul_le_mul_right _ (show 0 < N^2*Z^4 by positivity)
  calc
    _ = (ρ*L/(32*C)*D^2*σ)*(√d*N^2*Z^2)*Z^2 := by ring
    _ ≤ (ρ*L/(32*C)*D^2*σ)*(32*C*L*D/σ)*(L^2*h) := by gcongr
    _ = ρ*(h*L^4*D^3) := by field_simp
    _ ≤ Z^8*N^3 := price
    _ = _ := by ring

end
end APulso.CutFlow
