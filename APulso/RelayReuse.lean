import APulso.RelayRoots

/-! How much can one place in a current split carry?
All sums here are finite. In an ordered split k = p + q the two keys
other than the one being charged determine the entire order. -/

namespace APulso.RelayReuse
open Finset
open scoped Classical
noncomputable section

variable {Edge Key : Type*} {E X Y Z U D : ℝ}

/-- Incompressibility bounds one order by the smaller length.
This lets the output weight in (60) vary independently. -/
theorem smaller {l K Q : ℝ} (hk : 0 ≤ K) (hq : 0 ≤ Q)
    (triangle : l ≤ K + Q) : l * (min K Q)^2 ≤ 2 * K * Q^2 := by
  rcases le_total K Q with h | h
  · rw [min_eq_left h]
    calc
      _ ≤ 2 * Q * (K * Q) := mul_le_mul (by linarith)
        (by rw [sq]; exact mul_le_mul_of_nonneg_left h hk) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [min_eq_right h]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Extend to all pairs of the two varying keys. -/
theorem projection (S : Finset Edge) (P Q : Finset Key)
    (p q : Edge → Key) (x y : Key → ℝ)
    (maps : ∀ e ∈ S, p e ∈ P ∧ q e ∈ Q)
    (inj : Set.InjOn (fun e => (p e, q e)) ↑S)
    (xn : ∀ i, 0 ≤ x i) (yn : ∀ i, 0 ≤ y i) :
    (∑ e ∈ S, x (p e) * y (q e)) ≤ (∑ i ∈ P, x i) * (∑ j ∈ Q, y j) := by
  let f (r : Key × Key) := x r.1 * y r.2
  have sub : S.image (fun e => (p e, q e)) ⊆ P ×ˢ Q := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    exact mem_product.mpr (maps e he)
  calc
    _ = ∑ r ∈ S.image (fun e => (p e, q e)), f r := (sum_image inj).symm
    _ ≤ ∑ r ∈ P ×ˢ Q, f r := sum_le_sum_of_subset_of_nonneg sub
      (fun r _ _ => mul_nonneg (xn _) (yn _))
    _ = _ := by
      rw [sum_product, sum_mul]
      exact sum_congr rfl fun i _ => (mul_sum Q y (x i)).symm

/-- One Cauchy bound for the output or either ordered input. -/
theorem place (V : Finset Key) (f g : Key → ℝ) (fn : ∀ i, 0 ≤ f i) (gn : ∀ i, 0 ≤ g i)
    (cost : (∑ i ∈ V, f i) * (∑ i ∈ V, g i) ≤ Z*E*Y) :
    (∑ i ∈ V, 2 * Real.sqrt (f i * g i)) ≤ 2 * Real.sqrt (Z*E*Y) := by
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine le_trans ?_ (Real.sqrt_le_sqrt cost)
  rw [Real.sqrt_mul (sum_nonneg fun i _ => fn i)]
  exact (sum_congr rfl (fun i _ => Real.sqrt_mul (fn i) (g i))).le.trans
    (Real.sum_sqrt_mul_sqrt_le V fn gn)

/-- Three places for the same ordered products. Here z is the weighted
square at the output, a and b are the two squared input arrays.
The hypotheses out and inp group both orders of each split. -/
theorem bound (V : Finset Key) (outJ inJ z a b A B C : Key → ℝ)
    (zn : ∀ i, 0 ≤ z i) (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i)
    (na : ∀ i, 0 ≤ A i) (nb : ∀ i, 0 ≤ B i) (nc : ∀ i, 0 ≤ C i)
    (out : ∀ i ∈ V, outJ i ≤ 2 * Real.sqrt (z i * A i))
    (inp : ∀ i ∈ V, inJ i ≤ 2 * Real.sqrt (a i * B i) + 2 * Real.sqrt (b i * C i))
    (sz : (∑ i ∈ V, z i) ≤ Z) (sa : (∑ i ∈ V, a i) ≤ E) (sb : (∑ i ∈ V, b i) ≤ Y)
    (u : (∑ i ∈ V, A i) ≤ E * Y) (v : (∑ i ∈ V, B i) ≤ Z * Y)
    (w : (∑ i ∈ V, C i) ≤ Z * E) :
    (∑ i ∈ V, outJ i) + (∑ i ∈ V, inJ i) ≤ 6 * Real.sqrt (Z*E*Y) := by
  have hz := (sum_nonneg (s := V) fun i _ => zn i).trans sz
  have he := (sum_nonneg (s := V) fun i _ => an i).trans sa
  have hy := (sum_nonneg (s := V) fun i _ => bn i).trans sb
  have ha := place (Z := Z) (E := E) (Y := Y) V z A zn na
    ((mul_le_mul sz u (sum_nonneg fun i _ => na i) hz).trans_eq (by ring))
  have hb := place (Z := Z) (E := E) (Y := Y) V a B an nb
    ((mul_le_mul sa v (sum_nonneg fun i _ => nb i) he).trans_eq (by ring))
  have hc := place (Z := Z) (E := E) (Y := Y) V b C bn nc
    ((mul_le_mul sb w (sum_nonneg fun i _ => nc i) hy).trans_eq (by ring))
  have hi := sum_le_sum inp
  rw [sum_add_distrib] at hi
  linarith only [sum_le_sum out, hi, ha,hb,hc]

/-- At one place, including equality in the reciprocal allowance. -/
theorem one (S : Finset Edge) (H c : Edge → ℝ)
    (pos : ∀ e ∈ S, 0 < H e) (hu : 0 ≤ U) (cap : (∑ e ∈ S, (H e)⁻¹) ≤ U) :
    (∑ e ∈ S, c e) ≤ Real.sqrt U * Real.sqrt (∑ e ∈ S, H e * c e ^ 2) := by
  have hp : 0 ≤ ∑ e ∈ S, H e * c e ^ 2 :=
    sum_nonneg fun e he => mul_nonneg (pos e he).le (sq_nonneg _)
  rw [← Real.sqrt_mul hu]
  apply Real.le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq S (fun e => (Real.sqrt (H e))⁻¹)
    (fun e => Real.sqrt (H e) * c e)
  have h1 : (∑ e ∈ S, (Real.sqrt (H e))⁻¹ * (Real.sqrt (H e) * c e)) = ∑ e ∈ S, c e :=
    sum_congr rfl fun e he => inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (pos e he)).ne' _
  have h2 : (∑ e ∈ S, ((Real.sqrt (H e))⁻¹)^2) = ∑ e ∈ S, (H e)⁻¹ :=
    sum_congr rfl fun e he => by rw [inv_pow, Real.sq_sqrt (pos e he).le]
  have h3 : (∑ e ∈ S, (Real.sqrt (H e) * c e)^2) = ∑ e ∈ S, H e * c e ^ 2 :=
    sum_congr rfl fun e he => by rw [mul_pow, Real.sq_sqrt (pos e he).le]
  rw [h1, h2, h3] at h
  exact h.trans (mul_le_mul_of_nonneg_right cap hp)

/-- Each split can choose a different place to pay. The common bound
on the sum of the square roots may include unassigned edges too. -/
theorem assigned (S : Finset Edge) (V : Finset Key) (a : Edge → Key)
    (H c : Edge → ℝ) (J : Key → ℝ) (hu : 0 ≤ U)
    (pos : ∀ e ∈ S, 0 < H e) (maps : ∀ e ∈ S, a e ∈ V)
    (cap : ∀ v ∈ V, (∑ e ∈ S with a e = v, (H e)⁻¹) ≤ U)
    (cost : ∀ v ∈ V, Real.sqrt (∑ e ∈ S with a e = v, H e * c e ^ 2) ≤ J v)
    (budget : (∑ v ∈ V, J v) ≤ 6 * Real.sqrt (Z*E*Y)) :
    (∑ e ∈ S, c e) ≤ 6 * Real.sqrt (U * (Z*E*Y)) := by
  rw [← sum_fiberwise_of_maps_to maps, Real.sqrt_mul hu, mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left budget (Real.sqrt_nonneg U))
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  exact (one _ H c (fun e he => pos e (mem_filter.mp he).1) hu (cap v hv)).trans
    (mul_le_mul_of_nonneg_left (cost v hv) (Real.sqrt_nonneg _))

/-- Compare (57) with the squared product bound from (47). -/
theorem ratio (he : 0 < E) (hy : 0 < Y) (hz : 0 < Z)
    (hd : 0 < D) (interp : Y^2 ≤ X*Z)
    (gap : 4 * (Z * E * Y * D * (1+X)) < 312 * Z * Y^2) :
    E*Y / Z < 78 / D := by
  have small : E*D*(1+X) < 78*Y := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*Z*Y by positivity)
    linarith only [gap]
  have tight : E*D*X < 78*Y := by linarith only [small, mul_pos he hd]
  rw [div_lt_div_iff₀ hz hd]
  apply lt_of_mul_lt_mul_left _ hy.le
  linarith only [mul_le_mul_of_nonneg_left interp (mul_pos he hd).le,
    mul_lt_mul_of_pos_right tight hz]

/-- At one place in (59), sum the shares of all edges hit by
forbidden keys at the other places. -/
theorem lost_share (S : Finset Edge) (H c : Edge → ℝ) {T P W : ℝ}
    (hp : 0 ≤ P) (pos : ∀ e ∈ S, 0 < H e)
    (small : ∀ e ∈ S, T * H e * c e ≤ P)
    (cap : (∑ e ∈ S, (H e)⁻¹) ≤ W) :
    T * (∑ e ∈ S, c e) ≤ W * P := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cap hp)
  rw [sum_mul, mul_sum]
  apply sum_le_sum
  intro e he
  rw [← div_eq_inv_mul, le_div_iff₀ (pos e he)]
  exact (mul_right_comm T (c e) (H e)).le.trans (small e he)

/-- After deletions the same strict comparison remains, at the
reduced threshold. -/
theorem survives {P M W T b : ℝ} (hs : T * b < P)
    (ht : 0 < T) (hw : W < T) (cost : T * M ≤ W * P) :
    (T-W) * b < P - M := by
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [cost, mul_lt_mul_of_pos_left hs (sub_pos.mpr hw)]

/-- The output test y_k = d_k / |k|² makes the tested sum and Z(y)
equal. Zero is allowed when cancelling the square root. -/
theorem dual {R : ℝ} (hu : 0 ≤ U) (he : 0 ≤ E) (hy : 0 ≤ Y)
    (test : R ≤ 6 * Real.sqrt (U * (R*E*Y))) : R ≤ 36 * U * E * Y := by
  rcases le_or_gt R 0 with h | h
  · exact h.trans (by positivity)
  have squared := pow_le_pow_left₀ h.le test 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at squared
  apply le_of_mul_le_mul_left _ h
  linarith only [squared]

/-- Squared version of the lower bound on the current input mass.
The upper comparison is (47) followed by interpolation. -/
theorem input_mass {F α : ℝ} (hz : 0 < Z) (ha : 0 ≤ α)
    (big : α * Z < F) (product : F^2 ≤ 312 * X * Z^2) :
    α^2 < 312 * X := by
  have h := pow_lt_pow_left₀ big (mul_nonneg ha hz.le) (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow] at h
  exact lt_of_mul_lt_mul_right (h.trans_le product) (by positivity)

/-- The estimated lengths are allowed at all dates, while the
denominator counts only passing dates. W bounds the integral of U E Y. -/
theorem receipts {N R α θ W : ℝ} (ha : 0 < α) (ht : 0 < θ)
    (hx : α^2 < 312 * X) (hw : 0 ≤ W) (passed : θ * X ≤ R)
    (cost : N^2 ≤ X * (36 * W)) :
    N / R ≤ 6 * Real.sqrt 312 / (θ * α) * Real.sqrt W := by
  have pos : 0 < X := by nlinarith only [hx, sq_nonneg α]
  have hr := (mul_pos ht pos).trans_le passed
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hr (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 312),
    Real.sq_sqrt hw]
  have r := pow_le_pow_left₀ (mul_pos ht pos).le passed 2
  have a := mul_le_mul_of_nonneg_right cost (sq_nonneg (θ * α))
  have b := mul_le_mul_of_nonneg_left hx.le (show 0 ≤ X * (36 * W) * θ^2 by positivity)
  have c := mul_le_mul_of_nonneg_left r (show 0 ≤ 36 * 312 * W by positivity)
  linarith only [a,b,c]

end
end APulso.RelayReuse
