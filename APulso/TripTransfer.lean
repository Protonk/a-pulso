import APulso.TripRead

namespace APulso.Trip
open Toromi.Lifetime Toromi.GlobalControl Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Complex
open scoped InnerProductSpace
noncomputable section

private def K (m : ℤ) : Lattice := (1,m,0)

private theorem trans (w : State) (m : ℤ) :
    w.val (K m) 0 = -(m:ℂ) * w.val (K m) 1 := by
  have h := w.property.1.2.2 (K m)
  simp [K, freq, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply] at h
  unfold K
  rw [eq_neg_of_add_eq_zero_left h, neg_mul, mul_comm]

private theorem pair (H : ℝ) (w : State) (m : ℤ) :
    let u := (Wave.cosine shear H).val
    let f := fun p => advectTerm u w.val (K m) p + advectTerm w.val u (K m) (K m - p)
    Mixed.cross (Wave.cosine shear H) w (K m) =
      projection (K m) (f shear.k + f (-shear.k)) := by
  intro u f
  have two (g : Lattice → CVec) (hg : ∀ p, u p = 0 → g p = 0) :
      ∑' p, g p = g shear.k + g (-shear.k) := by
    have off (p : Lattice) (hp : p ∉ ({shear.k,-shear.k} : Finset Lattice)) : g p = 0 :=
      hg p (Wave.rows_off _ _ hp)
    rw [tsum_eq_sum off, Finset.sum_pair shear.ne_neg]
  unfold Mixed.cross
  rw [Pi.add_apply, bilinear, bilinear, ← (Equiv.subLeft (K m)).tsum_eq (advectTerm w.val u (K m))]
  have x := two (advectTerm u w.val (K m)) (by intro p hp; simp [advectTerm,hp])
  have y := two (fun p => advectTerm w.val u (K m) (K m-p)) (by intro p hp; simp [advectTerm,hp])
  change projection _ (∑' p, advectTerm u w.val (K m) p) +
    projection _ (∑' p, advectTerm w.val u (K m) (K m-p)) = _
  rw [x,y]
  simp only [f,projection,inner_add_right,add_div,add_smul]
  abel

private theorem production (H : ℝ) (w : State) (m : ℤ) :
    Mixed.cross (Wave.cosine shear H) w (K m) 1 =
      (-I * H / 2) * (((1 + 2*(m:ℂ)*(m-2) - (m:ℂ)^2) * w.val (K (m-2)) 1 +
        (1 + 2*(m:ℂ)*(m+2) - (m:ℂ)^2) * w.val (K (m+2)) 1) / (1+(m:ℂ)^2)) := by
  have hm : K m - shear.k = K (m-2) := by simp [K,shear]
  have hp : K m - -shear.k = K (m+2) := by simp [K,shear]
  have sq : (length (K m) : ℂ)^2 = 1 + (m:ℂ)^2 := by
    rw [← Complex.ofReal_pow]
    norm_num [K,length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three,
      Matrix.cons_val_two]
  rw [pair]
  simp only [advectTerm, sub_sub_cancel]
  simp only [hm, hp, Wave.cosine, Wave.harmonic, Wave.rows_pos,
    Wave.rows_neg, projection, sq]
  simp [freq, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, shear, Matrix.cons_val_two,
    show ∀ n, (K n).1 = 1 from fun _ => rfl, show ∀ n, (K n).2.1 = n from fun _ => rfl,
    show ∀ n, (K n).2.2 = 0 from fun _ => rfl, trans]
  have hn : 1 + (m:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ) + (m:ℝ)^2 ≠ 0)
  norm_num [map_ofNat]
  field_simp
  ring

private theorem rate (v : State) (H : ℝ) (m : ℤ) :
    let w := stateDifference v (Wave.cosine shear H)
    vectorField 1 v.val (K m) 1 =
      -(1 + (m:ℂ)^2) * v.val (K m) 1 + bilinear w.val w.val (K m) 1 +
      (-I * H / 2) * (((1 + 2*(m:ℂ)*(m-2) - (m:ℂ)^2) * v.val (K (m-2)) 1 +
        (1 + 2*(m:ℂ)*(m+2) - (m:ℂ)^2) * v.val (K (m+2)) 1) / (1+(m:ℂ)^2)) := by
  intro w
  have e := congrFun (Mixed.field_sum (Wave.cosine shear H) w) (K m)
  rw [show addKick (Wave.cosine shear H) w = v from Subtype.ext (add_sub_cancel _ _),
    Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, sub_eq_iff_eq_add] at e
  have off (n : ℤ) : (Wave.cosine shear H).val (K n) = 0 := by
    exact Wave.rows_off shear ((H:ℂ)/2) (k := K n) (by simp [K,shear])
  have same (n : ℤ) : w.val (K n) = v.val (K n) := by
    change v.val (K n) - (Wave.cosine shear H).val (K n) = _
    rw [off,sub_zero]
  rw [e, Pi.add_apply, vectorField, vectorField, one_smul, one_smul, Wave.cosine_bilinear,
    PeriodicStability.laplacian, PeriodicStability.laplacian, off, same, smul_zero,
    Pi.zero_apply, zero_add, zero_add, PiLp.add_apply, production, same, same]
  simp [length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three, Matrix.cons_val_two,
    K, Complex.real_smul]

theorem a_transfer (v : State) (H : ℝ) :
    let w := stateDifference v (Wave.cosine shear H)
    a (vectorField 1 v.val) = -a v.val + H/5 * b v.val + a (bilinear w.val w.val) := by
  intro w
  unfold a b
  change 2 * (vectorField 1 v.val (K 0) 1).re = _
  rw [rate v H 0]
  norm_num [K,kick]
  ring

theorem b_transfer (v : State) (H : ℝ) :
    let w := stateDifference v (Wave.cosine shear H)
    b (vectorField 1 v.val) = -5 * b v.val + H/2 * (3 * a v.val - c v.val) +
      b (bilinear w.val w.val) := by
  intro w
  unfold a b c
  change 5 * ((vectorField 1 v.val (K 2) 1).im + (vectorField 1 v.val (K (-2)) 1).im) = _
  rw [rate v H 2, rate v H (-2)]
  norm_num [K,kick]
  ring

end
end APulso.Trip
