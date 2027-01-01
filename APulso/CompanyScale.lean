import APulso.HistorySelect

/-! A giving threshold uniform in the clock, chosen before the band
and interval lengths. Cube the weighted output estimate so the charge
for a short interval uses only integer powers of its duration. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Real
noncomputable section

variable {α σ C M L h d Z D N ρ c : ℝ}

/-- The large-scale case uses the fifteenth power from the strengthened
band choice. At smaller scales cube the original eighth-power bound
and use Z ≤ Q for the two surplus powers. -/
private theorem output_price (ap : 0 < α) (sp : 0 < σ) (cp : 0 < C)
    (hp : 0 < h) (lp : 0 < L) (np : 0 < N) (zp : 0 < Z) (dp : 0 < D)
    (pay : Paying α (L*√h) h N Z)
    (wide : 1 ≤ L*√h*h*N^3 → α^15 ≤ (Z/(L*√h))^15*(L*√h*h*N^3))
    (zq : Z ≤ L*√h) (coarse : D ≤ 2*Z) (fine : σ^2*D ≤ 4*C*L^2*N^3*h^2) :
    min (α^15/128) (α^24/(4*C/σ^2)^7) * (L^14*h^6*D^7) ≤ Z^22*N^3 := by
  let Q := L*√h
  let Λ := Q*h*N^3
  have qp : 0 < Q := by unfold Q; positivity
  have np' : 0 < Λ := by unfold Λ; positivity
  have q2 : Q^2 = L^2*h := by unfold Q; rw [mul_pow,sq_sqrt hp.le]
  rcases le_total 1 Λ with big|small
  · have high : α^15 * (L^14*h^6) ≤ Z^15*N^3 := by
      have cap : α^15 ≤ (Z/Q)^15*(Q*h*N^3) := wide big
      apply le_of_mul_le_mul_right _ hp
      calc
        _ = α^15 * Q^14 := by rw [show Q^14 = (Q^2)^7 by ring,q2]; ring
        _ ≤ (Z/Q)^15*(Q*h*N^3)*Q^14 := by gcongr
        _ = _ := by field_simp
    refine (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity : 0 ≤ L^14*h^6*D^7)).trans ?_
    calc
      _ = α^15 * (L^14*h^6) * (D^7/128) := by ring
      _ ≤ Z^15*N^3 * ((2*Z)^7/128) := by gcongr
      _ = _ := by ring
  have low : (α*Q)^8*Λ^2 ≤ Z^8 := by
    rcases pay with high|low
    · have le : α*Q ≤ Z :=
        le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) zp.le (high.le.trans
          (mul_le_of_le_one_right (by positivity) small))
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ np'.le small)).trans
        (pow_le_pow_left₀ (by positivity) le 8)
    exact low.le
  have cap : D ≤ (4*C/σ^2)*(L^2*N^3*h^2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos sp)
    exact fine.trans_eq (by field_simp)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity : 0 ≤ L^14*h^6*D^7)).trans ?_
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos qp)
  calc
    _ ≤ α^24/(4*C/σ^2)^7 * (L^14*h^6*((4*C/σ^2)*(L^2*N^3*h^2))^7) * Q^2 := by gcongr
    _ = ((α*Q)^8*Λ^2)^3 * N^3 := by
      unfold Λ
      rw [show ((α*Q)^8*(Q*h*N^3)^2)^3 = α^24*Q^30*h^6*N^18 by ring,
        show Q^30 = (Q^2)^15 by ring,q2]
      field_simp
    _ ≤ (Z^8)^3 * N^3 := by gcongr
    _ = Z^22*N^3 * Z^2 := by ring
    _ ≤ _ := by gcongr

/-- The three copies of the delay estimate absorb the six factors
of √d. All dependence on the band is then covered by output_price. -/
private theorem output_delay (mp : 0 < M) (cp : 0 < C)
    (hp : 0 < h) (dp : 0 < d) (lp : 0 < L) (np : 0 < N) (zp : 0 < Z) (pos : 0 < D)
    (price : ρ * (L^14*h^6*D^7) ≤ Z^22*N^3)
    (delay : d*N^4*Z^4 ≤ (32*C*L*D/σ)^2)
    (budget : c^4*(216^3*M^9*C^6*(32*C/σ)^6) ≤ ρ) :
    216^3 * (M*h*L^2*N^3/Z)^2 * (M*(D/Z)*N^3) * (c/(√L*√h))^4 *
      (h*C*L*√d)^6 ≤ Z*(Z/M)^6 := by
  have speed : (c/(√L*√h))^4 = c^4/(L^2*h^2) := by
    rw [div_pow,mul_pow,show (√L)^4 = ((√L)^2)^2 by ring,
      show (√h)^4 = ((√h)^2)^2 by ring,sq_sqrt lp.le,sq_sqrt hp.le]
  have span : (h*C*L*√d)^6 = (h*C*L)^6*d^3 := by
    rw [mul_pow,show (√d)^6 = ((√d)^2)^3 by ring,sq_sqrt dp.le]
  let A := 216^3*M^9*c^4*C^6*L^8*h^6*D
  have an : 0 ≤ A := by unfold A; positivity
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Z^15*N^3*M^6)
  calc
    _ = A*(d*N^4*Z^4)^3 := by
      rw [speed,span]
      unfold A
      field_simp
    _ ≤ A*((32*C*L*D/σ)^2)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) delay 3) an
    _ = c^4*(216^3*M^9*C^6*(32*C/σ)^6) * (L^14*h^6*D^7) := by unfold A; ring
    _ ≤ ρ * (L^14*h^6*D^7) := mul_le_mul_of_nonneg_right budget (by positivity)
    _ ≤ Z^22*N^3 := price
    _ = _ := by field_simp

/-- Choose the small giving threshold c before all dates, the clock
and the octave. The same M can bound the two row constants and set the
desired price Z/M for the integral on discarded date pairs. -/
theorem company_scale (ap : 0 < α) (sp : 0 < σ) (cp : 0 < C) (mp : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ {u g : ℝ → State} {r a t b T L K N Z D : ℝ}
      {R : Lattice → ℝ → ℝ} {l : ℝ} {F : Finset Lattice},
      GuardedBand u g r a t b T σ L C K α N Z D R l F →
      216^3 * (M*(b-t)*L^2*N^3/Z)^2 * (M*(D/Z)*N^3) * (c/(√L*√(b-t)))^4 *
        ((b-t)*C*L*√(t-a))^6 ≤ Z*(Z/M)^6 := by
  let ρ := min (α^15/128) (α^24/(4*C/σ^2)^7)
  let A := 216^3*M^9*C^6*(32*C/σ)^6
  have rp : 0 < ρ := by unfold ρ; positivity
  have pos : 0 < A := by unfold A; positivity
  let c := min 1 (ρ/A)
  have good : 0 < c := lt_min zero_lt_one (div_pos rp pos)
  have budget : c^4*A ≤ ρ := (le_div_iff₀ pos).mp
    ((pow_le_of_le_one good.le (min_le_left ..) (by decide : 4 ≠ 0)).trans (min_le_right ..))
  refine ⟨c,good,?_⟩
  intro u g r a t b T L K N Z D R l F h
  have hp := sub_pos.mpr h.late
  have lp := zero_lt_one.trans_le h.cap.scale
  have np := zero_lt_one.trans_le h.np
  have price := output_price ap sp cp hp lp np h.zp h.dp h.pay h.wide h.zq h.coarse h.fine
  exact output_delay mp cp hp (sub_pos.mpr h.early) lp np h.zp h.dp price h.delay budget

end
end APulso.CutFlow
