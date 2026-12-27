import APulso.Incoming

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Finset Toromi.TorusSeries
noncomputable section

private theorem shifted_cost (k p : Lattice) :
    length k ^ 2 ≤ 2 * (length p ^ 2 + length (k-p) ^ 2) := by
  have h : vector k = vector p + vector (k-p) := by
    ext i
    fin_cases i <;> simp [vector]
  have ht : length k ≤ length p + length (k-p) := by
    unfold length
    rw [h]
    exact norm_add_le ..
  nlinarith [pow_le_pow_left₀ (show 0 ≤ length k from norm_nonneg _) ht 2, sq_nonneg (length p - length (k-p))]

theorem nonlinear_slope (u : State) :
    (∑' k, profile 1 (bilinear u.val u.val) k ^ 2) ≤ 16 * loss u * wiener u.val ^ 2 := by
  let x := fun k => ‖u.val k‖
  let y := profile 2 u.val
  let M := fun k p => (y p)^2 * x (k-p)
  have sx : Summable x := by
    have eq : profile 0 u.val = x := by funext k; simp [profile,x]
    rw [← eq]
    exact (OpeningWeight.sobolev_fourier 0 u.val u.property.1.1
      (lower_order u.property.1.1 (by decide) u.property.2)).1
  have sy : Summable (fun k => y k ^ 2) :=
    lower_order u.property.1.1 (by decide : 2 ≤ 5) u.property.2
  have ax : Summable (fun k => ‖x k‖) := sx.norm
  have ay : Summable (fun k => ‖y k ^ 2‖) := sy.norm
  let F := fun z : Lattice × Lattice => y z.1 ^ 2 * x z.2
  have sf : Summable F := summable_mul_of_summable_norm
    (f := fun k => y k ^ 2) (g := x) ay ax
  have sm := routes.summable_iff.mpr sf
  change Summable (fun z : Lattice × Lattice => M z.1 z.2) at sm
  have xn (p) : 0 ≤ x p := norm_nonneg _
  have yn (p) : 0 ≤ y p := mul_nonneg (sq_nonneg _) (xn _)
  have mn (k p) : 0 ≤ M k p := mul_nonneg (sq_nonneg _) (xn _)
  have wn : 0 ≤ wiener u.val := tsum_nonneg xn
  have row (k : Lattice) : profile 1 (bilinear u.val u.val) k ^ 2 ≤
      16 * wiener u.val * (∑' p, M k p) := by
    let Z := wiener u.val * (∑' p, M k p)
    have zn : 0 ≤ Z := mul_nonneg wn (tsum_nonneg (mn k))
    have one (S : Finset Lattice) : (∑ p ∈ S, y p * x (k-p)) ≤ Real.sqrt Z := by
      have h := sum_sq_le_sum_mul_sum_of_sq_le_mul S
        (fun p _ => xn (k-p)) (fun p _ => mn k p) (r := fun p => y p*x (k-p))
        (fun p _ => by unfold M; exact le_of_eq (by ring))
      have l := (sx.comp_injective (Equiv.subLeft k).injective).sum_le_tsum S (fun _ _ => xn _)
      change (∑ p ∈ S, x (k-p)) ≤ ∑' p, x (k-p) at l
      rw [show (∑' p, x (k-p)) = wiener u.val from (Equiv.subLeft k).tsum_eq x] at l
      exact (Real.le_sqrt (sum_nonneg (fun p _ => mul_nonneg (yn p) (xn _))) zn).mpr
        (h.trans (mul_le_mul l ((sm.prod_factor k).sum_le_tsum S (fun p _ => mn k p))
          (sum_nonneg (fun p _ => mn k p)) wn))
    have patch (S : Finset Lattice) :
        (∑ p ∈ S, length k ^ 2 * (x p * x (k-p))) ≤ 4 * Real.sqrt Z := by
      have other := one (S.image (Equiv.subLeft k))
      rw [sum_image (Equiv.subLeft k).injective.injOn] at other
      simp only [Equiv.subLeft_apply, sub_sub_cancel] at other
      calc
        _ ≤ ∑ p ∈ S, 2 * (y p * x (k-p) + y (k-p) * x p) := by
          apply sum_le_sum
          intro p _
          apply (mul_le_mul_of_nonneg_right (shifted_cost k p) (mul_nonneg (xn _) (xn _))).trans
          unfold y profile x
          exact le_of_eq (by ring)
        _ ≤ _ := by rw [← mul_sum,sum_add_distrib]; linarith [one S]
    have upper := Real.tsum_le_of_sum_le
      (fun p => mul_nonneg (sq_nonneg (length k)) (mul_nonneg (xn p) (xn (k-p)))) patch
    rw [tsum_mul_left] at upper
    have reg := lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2
    have v := mul_le_mul_of_nonneg_left (LocalH3.pointwise reg reg u.property.1.2.2 k)
      (show 0 ≤ length k by exact norm_nonneg _)
    rw [← mul_assoc, ← sq] at v
    have h := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ length k from norm_nonneg _) (norm_nonneg _))
      (v.trans upper) 2
    rw [mul_pow,mul_pow, Real.sq_sqrt zn] at h
    simp only [profile,pow_one]
    unfold Z at h
    linarith
  have ss := sm.prod.mul_left (16 * wiener u.val)
  have sb := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) row ss
  apply (sb.tsum_le_tsum row ss).trans_eq
  rw [tsum_mul_left, ← sm.tsum_prod, show (∑' p : Lattice × Lattice, M p.1 p.2) = ∑' p, F p from routes.tsum_eq F,
    ← tsum_mul_tsum_of_summable_norm (f := fun k => y k ^ 2) (g := x) ay ax, loss_eq]
  unfold sizeAt totalSize wiener
  rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  unfold x y
  ring

end
end APulso.Brocot
