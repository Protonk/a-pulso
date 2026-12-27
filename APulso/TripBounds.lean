import APulso.TripError
import APulso.TripComparison
import APulso.TripGain

/-! The same estimates work for either direction of the initial kick.
Orient both readings by its sign before using the scalar comparison. -/

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set Filter Real
open scoped Topology
noncomputable section

variable {ε σ t : ℝ}

theorem oriented (A : ℝ) (hs : |σ| = 1) (he : 0 < σ * ε) (ht : 0 ≤ t) :
    (σ * ε) * exp (-t) ≤ σ * a (live A ε t).val ∧
    σ * c (live A ε t).val ≤ 11/10 * (σ * a (live A ε t).val) := by
  have sqs : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  have ne := right_ne_zero_of_mul he.ne'
  have pos : 0 < σ * a (live A ε t).val := by
    apply pos_of_mul_pos_right _ he.le
    rw [mul_mul_mul_comm,← sq,sqs,one_mul]
    exact signed A ne ht
  obtain ⟨lo,hi⟩ := envelope A ε ht
  constructor
  · apply le_of_sq_le_sq _ pos.le
    simp only [mul_pow,sqs,one_mul]
    linarith only [lo,hi,sq_nonneg (c (live A ε t).val)]
  · apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow,sqs,one_mul]
    linarith only [lo,hi,sq_nonneg (a (live A ε t).val),sq_nonneg (ε * exp (-t))]

theorem gain_rates (hs : |σ| = 1) (he : 0 < σ * ε) (small : σ * ε ≤ 1/1000)
    (ht : 0 ≤ t) (hT : t ≤ 1/8) :
    let u := fun s => (live 20 ε s).val
    ∃ x y, HasDerivWithinAt (fun s => σ * a (u s)) x (Ici t) t ∧
      HasDerivWithinAt (fun s => σ * b (u s)) y (Ici t) t ∧
      4 * exp (-4*t) * (σ * b (u t)) - (σ * ε)/10 ≤ x + σ * a (u t) ∧
      17*(σ * ε)*exp (-5*t) ≤ y + 5*(σ * b (u t)) := by
  intro u
  have d := attained (initial_planar 20 ε) ht
  obtain ⟨da,db⟩ := rates 20 ε ht d.2
  obtain ⟨ea,eb⟩ := errors ht hT d.2
  have e (r : ℝ) : |σ*r| = |r| := by rw [abs_mul,hs,one_mul]
  rw [← e] at ea eb
  have budget : ε^2 ≤ (σ * ε) / 1000 := by
    have t := mul_le_mul_of_nonneg_left small he.le
    rw [← sq,mul_pow,← sq_abs σ,hs] at t
    linarith
  refine ⟨_,_,da.const_mul σ,db.const_mul σ,?_,?_⟩
  · unfold u live
    linarith only [(abs_le.mp ea).1,budget,he]
  · have mixed : 19 * (σ * ε) * exp (-5*t) ≤
        σ * (20 * exp (-4*t) / 2 * (3*a (u t)-c (u t))) := by
      rw [show -5*t = -4*t + -t by ring,exp_add]
      obtain ⟨lo,hi⟩ := oriented 20 hs he ht
      have p : 19 * (σ * ε * exp (-t)) ≤ 10 * σ * (3*a (u t)-c (u t)) := by
        unfold u
        linarith only [lo,hi]
      linarith only [mul_le_mul_of_nonneg_left p (exp_pos (-4*t)).le]
    have damp : 3/8 ≤ exp (-5*t) := by linarith [add_one_le_exp (-5*t)]
    unfold u live at mixed ⊢
    linarith only [(abs_le.mp eb).1,budget,he,mul_le_mul_of_nonneg_left damp he.le,mixed]

/-- The live coast exceeds the opening amplitude by more than ten
percent while the recorded experiment loses amplitude. -/
theorem amplification (he : ε ≠ 0) (small : |ε| ≤ 1/1000) :
    1/8 ∈ (flowPrefix (initial 20 ε)).attained ∧
    |a (PeriodicIVP.flow.value (Wave.cosine kick ε) (1/8)).val| < |ε| ∧
    11/10 * |ε| < |a (live 20 ε (1/8)).val| := by
  have ht : (0 : ℝ) < 1/8 := by norm_num
  have d := attained (initial_planar 20 ε) ht.le
  refine ⟨d,?_,?_⟩
  · rw [(playback 20 ε ht.le).2.2,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_lt_of_lt_one_right (abs_pos.mpr he) (exp_lt_one_iff.mpr (by linarith))
  let σ : ℝ := if 0 < ε then 1 else -1
  have hs : |σ| = 1 := by unfold σ; split <;> norm_num
  have eq : σ * ε = |ε| := by
    unfold σ
    split
    · next h => rw [abs_of_pos h, one_mul]
    · next h => rw [abs_of_nonpos (not_lt.mp h), neg_one_mul]
  have ne : 0 < σ * ε := eq.symm ▸ abs_pos.mpr he
  have cont := read_cont _ ht.le d.2
  have g := gain ne (fun r => σ * a (live 20 ε r).val) (fun r => σ * b (live 20 ε r).val)
    (by rw [live,PeriodicIVP.flow.initial,a_initial])
    (by rw [live,PeriodicIVP.flow.initial,b_initial,mul_zero])
    (cont.1.const_mul σ) (cont.2.const_mul σ)
    (fun r hr => gain_rates hs ne (eq.trans_le small) hr.1 hr.2.le)
  rw [eq] at g
  exact g.trans_le ((le_abs_self _).trans_eq (by rw [abs_mul,hs,one_mul]))

end
end APulso.Trip
