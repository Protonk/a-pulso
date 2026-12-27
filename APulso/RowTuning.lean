import APulso.SignalReturn

/-! The cross product of two readings cancels both. The third reading
of this combination is a determinant. -/

namespace APulso.Nine
open Toromi Toromi.SuccessorProcedure Filter
open scoped Topology
noncomputable section

def scaledF (ε : ℝ) (u : State) := -test u / ε^3
def scaledK (ε : ℝ) (u : State) := -(row u 0).re / ε^2
def scaledJ (ε : ℝ) (u : State) := -(row u 2).re / ε^2

private theorem combine_readings {ε P Q R : ℝ} {x y z w : State}
    (hw : ∀ i, row w i = (P • row x i + Q • row y i) + R • row z i) :
    scaledF ε w = P * scaledF ε x + Q * scaledF ε y + R * scaledF ε z ∧
    scaledK ε w = P * scaledK ε x + Q * scaledK ε y + R * scaledK ε z ∧
    scaledJ ε w = P * scaledJ ε x + Q * scaledJ ε y + R * scaledJ ε z := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [scaledF, scaledK, scaledJ, test, hw, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

private theorem shrink {a b c δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ |t*a| < δ ∧ |t*b| < δ ∧ |t*c| < δ := by
  let D := 1 + |a| + |b| + |c|
  have pos : 0 < D := by unfold D; positivity
  refine ⟨δ/D, by positivity, ?_, ?_, ?_⟩ <;>
    rw [abs_mul, abs_of_pos (div_pos hd pos), div_mul_eq_mul_div, div_lt_iff₀ pos] <;>
    apply mul_lt_mul_of_pos_left _ hd <;> unfold D <;>
    linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]

/-- Normalize the cofactors by the actual determinant to prescribe the surviving
row exactly. A further scale ρ is free after the kick and the two cancellations. -/
theorem tune_rows {x y z : ℝ → State} {f p k j δ : ℝ}
    (hp : 0 < p) (hk : 0 < k) (hj : j ≠ 0) (hd : 0 < δ)
    (hx : Tendsto (fun ε => (scaledF ε (x ε), scaledK ε (x ε), scaledJ ε (x ε)))
      (𝓝[≠] 0) (𝓝 (f,k,j)))
    (hy : Tendsto (fun ε => (scaledF ε (y ε), scaledK ε (y ε), scaledJ ε (y ε)))
      (𝓝[≠] 0) (𝓝 (f + p*(k+j)/2,k,-3*j)))
    (hz : Tendsto (fun ε => (scaledF ε (z ε), scaledK ε (z ε), scaledJ ε (z ε)))
      (𝓝[≠] 0) (𝓝 (f + p*(k+j)/2 + p*(k-3*j)/2,k,9*j))) :
    ∃ (P Q R : ℝ → ℝ) (c : ℝ), 0 < c ∧ ∀ᶠ ε in 𝓝[≠] 0,
      |P ε| ≤ δ ∧ |Q ε| ≤ δ ∧ |R ε| ≤ δ ∧ ∀ ρ : ℝ, 0 < ρ → ∀ w : State,
      (∀ i, row w i = ((ρ*P ε) • row (x ε) i + (ρ*Q ε) • row (y ε) i) +
        (ρ*R ε) • row (z ε) i) →
      test w = 0 ∧ (row w 0).re = 0 ∧ (row w 2).re = ρ * c * ε^2 := by
  simp only [nhds_prod_eq] at hx hy hz
  have A := (hy.fst.mul hz.snd.fst).sub (hz.fst.mul hy.snd.fst)
  have B := (hz.fst.mul hx.snd.fst).sub (hx.fst.mul hz.snd.fst)
  have C := (hx.fst.mul hy.snd.fst).sub (hy.fst.mul hx.snd.fst)
  obtain ⟨t,ht,ha,hb,hc⟩ := shrink
    (a := (f + p*(k+j)/2)*k - (f + p*(k+j)/2 + p*(k-3*j)/2)*k)
    (b := (f + p*(k+j)/2 + p*(k-3*j)/2)*k - f*k)
    (c := f*k - (f + p*(k+j)/2)*k) hd
  have P := A.const_mul t
  have Q := B.const_mul t
  have R := C.const_mul t
  have D := (((P.mul hx.snd.snd).add (Q.mul hy.snd.snd)).add (R.mul hz.snd.snd)).abs
  let c := 4*t*p*k^2*|j|
  have pos : 0 < c := by unfold c; positivity
  have low : c < |t*((f + p*(k+j)/2)*k - (f + p*(k+j)/2 + p*(k-3*j)/2)*k)*j +
      t*((f + p*(k+j)/2 + p*(k-3*j)/2)*k - f*k)*(-3*j) +
      t*(f*k - (f + p*(k+j)/2)*k)*(9*j)| := by
    convert (show c < |-(2 * (4*t*p*k^2) * j)| by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * (4*t*p*k^2))]
      unfold c at pos ⊢
      linarith) using 2
    ring
  let cross (ε : ℝ) (u v : State) := t * (scaledF ε u * scaledK ε v -
    scaledF ε v * scaledK ε u)
  let det (ε : ℝ) := cross ε (y ε) (z ε) * scaledJ ε (x ε) +
    cross ε (z ε) (x ε) * scaledJ ε (y ε) + cross ε (x ε) (y ε) * scaledJ ε (z ε)
  let weight (ε : ℝ) := -c / det ε
  refine ⟨fun ε => weight ε * cross ε (y ε) (z ε), fun ε => weight ε * cross ε (z ε) (x ε),
    fun ε => weight ε * cross ε (x ε) (y ε), c, pos, ?_⟩
  filter_upwards [P.abs.eventually (gt_mem_nhds ha), Q.abs.eventually (gt_mem_nhds hb),
    R.abs.eventually (gt_mem_nhds hc), D.eventually (lt_mem_nhds low),
    self_mem_nhdsWithin] with ε hP hQ hR hD ne
  have high : c < |det ε| := hD
  have nd := (abs_pos.mp (pos.trans high))
  have cap (v : ℝ) (hv : |v| < δ) : |weight ε * v| ≤ δ := by
    have hw : |weight ε| ≤ 1 := by
      unfold weight
      rw [abs_div,abs_neg,abs_of_pos pos]
      exact (div_le_one (abs_pos.mpr nd)).mpr high.le
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans hv.le
  refine ⟨cap _ hP, cap _ hQ, cap _ hR, fun ρ _ w hw => ?_⟩
  obtain ⟨F,K,J⟩ := combine_readings (ε := ε) hw
  have nz : ε ≠ 0 := ne
  have zeroF : scaledF ε w = 0 := by rw [F]; unfold cross; ring
  have zeroK : scaledK ε w = 0 := by rw [K]; unfold cross; ring
  refine ⟨neg_eq_zero.mp ((div_eq_zero_iff.mp zeroF).resolve_right (pow_ne_zero 3 nz)),
    neg_eq_zero.mp ((div_eq_zero_iff.mp zeroK).resolve_right (pow_ne_zero 2 nz)), ?_⟩
  have value : scaledJ ε w = ρ * (weight ε * det ε) := by
    rw [J]
    unfold det
    ring
  unfold weight at value
  rw [div_mul_cancel₀ _ nd,scaledJ,div_eq_iff (pow_ne_zero 2 nz)] at value
  linarith only [value]

end
end APulso.Nine
