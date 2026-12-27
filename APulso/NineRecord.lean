import APulso.Balanced

/-! An exact retrospective question that the original record cannot answer.
The kick and both times are fixed before the reader is chosen. -/

namespace APulso.Nine
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure Toromi.PeriodicStability Set
noncomputable section

/-- Give the reader the actual velocity and force through the edit and
again at the horizon, the remaining vector impulse, and three full profiles. -/
structure Record where
  prefixData : Icc (0:ℝ) (1/2) → State × State
  terminal : State × State
  impulse : Coeffs
  price : Icc (0:ℝ) 1 → ℝ
  action : Icc (0:ℝ) 1 → ℝ
  reading : Icc (0:ℝ) 1 → ℝ

def record (u g : ℝ → State) : Record where
  prefixData t := (u t, g t)
  terminal := (u 1, g 1)
  impulse k := ∫ t in (1/2:ℝ)..1, (g t).val k
  price t := minusOne (g t).val
  action t := arcAction u t
  reading t := observable (u t)

private theorem equal_rest {a : ℝ → ℝ} {t : ℝ} (h : a t = 0) : ux a t = uy a t :=
  Subtype.ext ((rest h).1.trans (rest h).2.symm)

/-- A common profile with a quiet prefix, a quiet terminal pair and zero
signed impulse gives the same original record in the two orientations. -/
theorem record_of_return {a g : ℝ → ℝ}
    (off : ∀ t ≤ 1/2, a t = 0 ∧ g t = 0)
    (finish : a 1 = 0 ∧ g 1 = 0) (impulse : (∫ t in (1/2:ℝ)..1, g t) = 0) :
    record (ux a) (ux g) = record (uy a) (uy g) := by
  have rows (m : Wave.Mode) (k : Lattice) :
      (∫ t in (1/2:ℝ)..1, (Wave.cosine m (g t)).val k) = 0 := by
    simp only [Wave.cosine_scaled m (g _), Pi.smul_apply]
    rw [intervalIntegral.integral_smul_const, impulse, zero_smul]
  unfold record
  congr 1
  · funext t
    have h := off _ t.property.2
    exact Prod.ext (equal_rest h.1) (equal_rest h.2)
  · exact Prod.ext (equal_rest finish.1) (equal_rest finish.2)
  · funext k
    exact (rows xMode k).trans (rows yMode k).symm
  · funext t
    simp only [ux, uy, Wave.cosine_size, xLength, yLength, xNorm, yNorm]
  · funext t
    exact same_action a 0 t
  · funext t
    exact same_G _ _

theorem same_record (b : ℝ) :
    record (ux (balanced b)) (ux (balanced' b + balanced b)) =
      record (uy (balanced b)) (uy (balanced' b + balanced b)) :=
  record_of_return (fun _ => balanced_prefix b) (balanced_end b) (balanced_impulse b)

/-- Even an arbitrary reader, specialized to this very kick, fails on
regular runs from rest under the strict budget. Both replies are positive. -/
theorem no_reader {ε : ℝ} (ne : ε ≠ 0) (he : |ε| ≤ 1/128) :
    ¬ ∃ read : Record → ℝ, ∀ u g v : ℝ → State,
      Continuous (fun t => hilbert5 (g t)) → (u 0).val = 0 →
      3 * ((∫ t in (0:ℝ)..1, minusOne (g t).val) + |ε|) < 1 →
      Arc u (fun t => (g t).val) 0 1 →
      v (1/2) = addKick (u (1/2)) (kick ε) → Arc v (fun t => (g t).val) (1/2) 1 →
      0 < observable (v 1) → read (record u g) = observable (v 1) := by
  rintro ⟨read,correct⟩
  have hb : (0:ℝ) < 1/32 := by norm_num
  have pair := balanced_separation hb le_rfl ne he
  obtain ⟨v,w,jx,hx,jy,hy,_,_,_,_,_,pos,lt,_⟩ := pair.replay
  have budget := balanced_budget hb le_rfl he
  have rx := correct _ _ v pair.continuous_x pair.start.1 (by
    simpa only [ux,Wave.cosine_size,xLength,xNorm,inv_one,one_mul,mul_one] using budget)
    pair.original_x jx hx pos
  have ry := correct _ _ w pair.continuous_y pair.start.2 (by
    simpa only [uy,Wave.cosine_size,yLength,yNorm,inv_one,one_mul,mul_one] using budget)
    pair.original_y jy hy (pos.trans lt)
  rw [same_record,ry] at rx
  exact lt.ne rx.symm

end
end APulso.Nine
