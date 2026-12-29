import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A rate chosen at an output determines a circle on each horizontal
slice. Count repetitions of the same circle before adding the products
of the remaining norms. -/

namespace APulso.CircleWeights
open Finset Real
noncomputable section

/-- At a fixed horizontal output, two different output heights can
give the same circle at at most one height of the first input. -/
theorem shared_height {m n r s i j : ℝ} (hne : m ≠ n)
    (hi : r - (m-i)^2 = s - (n-i)^2) (hj : r - (m-j)^2 = s - (n-j)^2) : i = j := by
  have eq : (m-n) * (i-j) = 0 := by linear_combination (hi - hj) / 2
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hne))

variable {ι : Type*}

private theorem roots (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, √(f i * g i))^2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, g i := by
  have eq : (∑ i ∈ s, √(f i * g i)) = ∑ i ∈ s, √(f i) * √(g i) :=
    sum_congr rfl fun i hi => sqrt_mul (hf i hi) _
  rw [eq]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq
  exact congrArg₂ (· * ·) (sum_congr rfl fun i hi => sq_sqrt (hf i hi))
    (sum_congr rfl fun i hi => sq_sqrt (hg i hi))

/-- Six factors with the last two equal. Append two copies of z and
use Cauchy three times down the levels of the resulting eight factors. -/
theorem six_factors (s : Finset ι) {z a b d e w : ι → ℝ}
    (hz : ∀ i ∈ s, 0 ≤ z i) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hd : ∀ i ∈ s, 0 ≤ d i) (he : ∀ i ∈ s, 0 ≤ e i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (eq : ∀ i ∈ s, z i ^ 6 = a i * b i * (d i * e i) * w i ^ 2) :
    (∑ i ∈ s, z i)^6 ≤
      (∑ i ∈ s, a i) * (∑ i ∈ s, b i) * ((∑ i ∈ s, d i) * (∑ i ∈ s, e i)) *
        (∑ i ∈ s, w i)^2 := by
  let x i := √(a i * b i)
  let y i := √(d i * e i)
  let u i := √(x i * y i)
  let v i := √(w i * z i)
  have hx : ∀ i ∈ s, 0 ≤ x i := fun _ _ => sqrt_nonneg _
  have hy : ∀ i ∈ s, 0 ≤ y i := fun _ _ => sqrt_nonneg _
  have hu : ∀ i ∈ s, 0 ≤ u i := fun _ _ => sqrt_nonneg _
  have hv : ∀ i ∈ s, 0 ≤ v i := fun _ _ => sqrt_nonneg _
  have row (i) (hi : i ∈ s) : √(u i * v i) = z i := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (hz i hi)).mp
    rw [sq_sqrt (mul_nonneg (hu i hi) (hv i hi))]
    apply (sq_eq_sq₀ (mul_nonneg (hu i hi) (hv i hi)) (sq_nonneg _)).mp
    apply (sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _)).mp
    unfold u v x y
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (mul_nonneg (hw i hi) (hz i hi)),
      mul_pow, mul_pow, sq_sqrt (mul_nonneg (ha i hi) (hb i hi)),
      sq_sqrt (mul_nonneg (hd i hi) (he i hi)), mul_pow, ← mul_assoc, ← eq i hi]
    ring
  have top := roots s hu hv
  rw [sum_congr rfl row] at top
  rcases (sum_nonneg hz).eq_or_lt with h | h
  · rw [← h]
    exact (by simpa using mul_nonneg (mul_nonneg (mul_nonneg (sum_nonneg ha) (sum_nonneg hb))
      (mul_nonneg (sum_nonneg hd) (sum_nonneg he))) (sq_nonneg (∑ i ∈ s, w i)))
  apply le_of_mul_le_mul_right _ (pow_pos h 2)
  have mid : ((∑ i ∈ s, z i)^2)^2 ≤
      ((∑ i ∈ s, x i) * (∑ i ∈ s, y i)) * ((∑ i ∈ s, w i) * ∑ i ∈ s, z i) := by
    refine (pow_le_pow_left₀ (sq_nonneg _) top 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul (roots s hx hy) (roots s hw hz) (sq_nonneg _)
      (mul_nonneg (sum_nonneg hx) (sum_nonneg hy))
  have last := pow_le_pow_left₀ (sq_nonneg _) mid 2
  rw [mul_pow, mul_pow, mul_pow] at last
  rw [show (∑ i ∈ s, z i)^6 * (∑ i ∈ s, z i)^2 =
    (((∑ i ∈ s, z i)^2)^2)^2 by ring, mul_assoc _ ((∑ i ∈ s, w i)^2)]
  refine last.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact mul_le_mul (roots s ha hb) (roots s hd he) (sq_nonneg _)
    (mul_nonneg (sum_nonneg ha) (sum_nonneg hb))

variable {I J C : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq C]

/-- Number of triples with a given label. -/
def multiplicity (s : Finset ι) (p : ι → I) (i : I) : ℝ := (s.filter (fun t => p t = i)).card

private theorem used (s : Finset ι) (p : ι → I) {t : ι} (ht : t ∈ s) :
    0 < multiplicity s p (p t) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨t, mem_filter.mpr ⟨ht,rfl⟩⟩)

variable [Fintype I] [Fintype J] [Fintype C]

private theorem grouped (s : Finset ι) (p : ι → I) (f : I → ℝ) :
    (∑ t ∈ s, f (p t)) = ∑ i, multiplicity s p i * f i := by
  simpa only [sum_const, nsmul_eq_mul, multiplicity] using
    (sum_fiberwise_of_maps_to' (s := s) (g := p) (fun _ _ => mem_univ _) f).symm

private theorem share (s : Finset ι) (p : ι → I × C) (X : I × C → ℝ) (A : I → ℝ)
    (hx : ∀ i, ∑ c, X (i,c)^6 ≤ (A i)^6) :
    (∑ t ∈ s, X (p t)^6 / ((A (p t).1)^4 * multiplicity s p (p t))) ≤ ∑ i, (A i)^2 := by
  rw [grouped s p (fun z => X z^6 / ((A z.1)^4 * multiplicity s p z))]
  refine le_trans (b := ∑ z, X z^6 / (A z.1)^4) (sum_le_sum fun z _ => ?_) ?_
  · by_cases h : multiplicity s p z = 0
    · rw [h, zero_mul]
      positivity
    rw [← div_div, mul_div_cancel₀ _ h]
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  simp only [div_eq_mul_inv, ← sum_mul]
  by_cases h : A i = 0
  · simp [h]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact (hx i).trans_eq (by ring)

/-- Each t indexes a triple of two heights and a circle. Its labels
p t and q t pair each height with that circle. D and E bound the sums
of squared multiplicities. M bounds the number of circles at a pair of
heights. With D,E of order N⁴ and M of order N² this gives order N²
after taking the sixth root. Omit slices of zero norm. -/
theorem circle_bound (s : Finset ι) (p : ι → I × C) (q : ι → J × C)
    (X : I × C → ℝ) (Y : J × C → ℝ) (A : I → ℝ) (B : J → ℝ)
    (nonneg : ∀ t ∈ s, 0 ≤ X (p t) * Y (q t))
    (pos : ∀ t ∈ s, 0 < A (p t).1 ∧ 0 < B (q t).1)
    (hx : ∀ i, ∑ c, X (i,c)^6 ≤ (A i)^6) (hy : ∀ j, ∑ c, Y (j,c)^6 ≤ (B j)^6)
    {D E M : ℝ} (hd : (∑ z, multiplicity s p z ^ 2) ≤ D)
    (he : (∑ z, multiplicity s q z ^ 2) ≤ E)
    (hm : ∀ z, multiplicity s (fun t => ((p t).1, (q t).1)) z ≤ M) :
    (∑ t ∈ s, X (p t) * Y (q t))^6 ≤
      D * E * M^2 * ((∑ i, (A i)^2) * (∑ j, (B j)^2))^3 := by
  let d t := multiplicity s p (p t)
  let e t := multiplicity s q (q t)
  let a t := X (p t)^6 / ((A (p t).1)^4 * d t)
  let b t := Y (q t)^6 / ((B (q t).1)^4 * e t)
  let w t := (A (p t).1)^2 * (B (q t).1)^2
  have dp (t) (ht : t ∈ s) : 0 < d t := used s p ht
  have ep (t) (ht : t ∈ s) : 0 < e t := used s q ht
  have an (t) (ht : t ∈ s) : 0 ≤ a t := div_nonneg (by positivity) (mul_nonneg
    (by positivity) (dp t ht).le)
  have bn (t) (ht : t ∈ s) : 0 ≤ b t := div_nonneg (by positivity) (mul_nonneg
    (by positivity) (ep t ht).le)
  have wn (t) (_ : t ∈ s) : 0 ≤ w t := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have eq (t) (ht : t ∈ s) :
      (X (p t) * Y (q t))^6 = a t * b t * (d t * e t) * w t^2 := by
    obtain ⟨hA,hB⟩ := pos t ht
    have hd' := dp t ht
    have he' := ep t ht
    unfold a b w
    field_simp
  have dw : ∑ t ∈ s, d t ≤ D := by
    simpa only [d, grouped s p (multiplicity s p), ← sq] using hd
  have ew : ∑ t ∈ s, e t ≤ E := by
    simpa only [e, grouped s q (multiplicity s q), ← sq] using he
  have ww : (∑ t ∈ s, w t) ≤ M * ((∑ i, (A i)^2) * (∑ j, (B j)^2)) := by
    unfold w
    rw [grouped s (fun t => ((p t).1, (q t).1)) (fun z => (A z.1)^2 * (B z.2)^2),
      Fintype.sum_prod_type, sum_mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hm (i,j)) (by positivity)
  refine (six_factors s nonneg an bn (fun t ht => (dp t ht).le) (fun t ht => (ep t ht).le)
    wn eq).trans ?_
  have dn := sum_nonneg (s := s) (f := d) fun t ht => (dp t ht).le
  have en := sum_nonneg (s := s) (f := e) fun t ht => (ep t ht).le
  have xy := mul_le_mul (share s p X A hx) (share s q Y B hy) (sum_nonneg bn)
    (sum_nonneg fun _ _ => sq_nonneg _)
  have de := mul_le_mul dw ew en (dn.trans dw)
  have ab := mul_nonneg (sum_nonneg an) (sum_nonneg bn)
  have pair := mul_le_mul xy de (mul_nonneg dn en) (ab.trans xy)
  have nn := mul_nonneg ab (mul_nonneg dn en)
  exact (mul_le_mul pair (pow_le_pow_left₀ (sum_nonneg wn) ww 2) (sq_nonneg _)
    (nn.trans pair)).trans_eq (by ring)

end
end APulso.CircleWeights
