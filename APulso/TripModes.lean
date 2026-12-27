import APulso.Interaction
import APulso.TripData

namespace APulso.Trip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Complex
open scoped InnerProductSpace
noncomputable section

private theorem combined (a b : State)
    (ha : bilinear a.val a.val = 0) (hb : bilinear b.val b.val = 0) :
    bilinear (addKick a b).val (addKick a b).val =
      bilinear a.val b.val + bilinear b.val a.val := by
  have conv (a b : State) : converges a.val b.val :=
    convolution_converges
      (lower_order a.property.1.1 (by decide : 0 ≤ 5) a.property.2)
      (lower_order b.property.1.1 (by decide : 1 ≤ 5) b.property.2)
  funext k
  have h := subtract_vector_fields a.val b.val (conv a a) (conv a b) (conv b a) (conv b b) k
  rw [ha, hb, Pi.zero_apply, sub_zero, add_zero] at h
  exact h

def upper := Wave.high shear kick (by decide)
def lower := Wave.low shear kick (by decide)

theorem generated (A ε : ℝ) :
    let u := (initial A ε).val
    bilinear u u = (Wave.sine upper (A*ε/2)).val + (Wave.sine lower (A*ε/2)).val := by
  intro u
  unfold u initial
  rw [combined _ _ (Wave.cosine_bilinear _ _) (Wave.cosine_bilinear _ _),
    Wave.interaction _ _ (by decide) (by decide)]
  rfl

theorem initial_nonlinear (A ε : ℝ) :
    bilinear (initial A ε).val (initial A ε).val kick.k = 0 := by
  rw [generated, Pi.add_apply]
  exact (congrArg₂ (· + ·) (Wave.rows_off upper _ (by decide))
    (Wave.rows_off lower _ (by decide))).trans (add_zero _)

private theorem collapse (A ε : ℝ) (f : Lattice → CVec)
    (hf : ∀ p, (initial A ε).val p = 0 → f p = 0) :
    ∑' p, f p = f shear.k + f (-shear.k) + f kick.k + f (-kick.k) := by
  have off (p : Lattice) (hp : p ∉ ({shear.k,-shear.k,kick.k,-kick.k} : Finset Lattice)) :
      f p = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    apply hf
    change Wave.rows shear _ p + Wave.rows kick _ p = 0
    rw [Wave.rows_off _ _ (by simp [hp.1,hp.2.1]),
      Wave.rows_off _ _ (by simp [hp.2.2.1,hp.2.2.2]), add_zero]
  rw [tsum_eq_sum off, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair kick.ne_neg]
  abel

private theorem right (A ε : ℝ) (v : Coeffs) (k : Lattice) :
    let u := (initial A ε).val
    let f := advectTerm u v k
    bilinear u v k = projection k (f shear.k + f (-shear.k) + f kick.k + f (-kick.k)) := by
  intro u f
  rw [bilinear, collapse A ε f (by intro p hp; simp [f, advectTerm, u, hp])]

private theorem left (A ε : ℝ) (v : Coeffs) (k : Lattice) :
    let u := (initial A ε).val
    let f := fun p => advectTerm v u k (k-p)
    bilinear v u k = projection k (f shear.k + f (-shear.k) + f kick.k + f (-kick.k)) := by
  intro u f
  rw [bilinear, ← (Equiv.subLeft k).tsum_eq]
  exact congrArg (projection k) (collapse A ε f
    (by intro p hp; simp [f, advectTerm, u, hp]))

set_option maxHeartbeats 1200000 in
theorem return_re (A ε : ℝ) :
    let u := (initial A ε).val
    let v := vectorField 1 u
    ((bilinear v u kick.k + bilinear u v kick.k) 1).re = 3/20*A^2*ε := by
  intro u v
  have unit : ‖(!₂[1, 0, 0] : CVec)‖ ^ 2 = 1 := by
    norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_two]
  rw [left A ε v, right A ε v]
  unfold v u
  simp only [advectTerm, vectorField, generated, PeriodicStability.laplacian, one_smul]
  norm_num [Prod.ext_iff, Prod.mk.injEq, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val, Matrix.cons_val_two, Prod.fst_zero, Prod.snd_zero, initial, addKick, Wave.cosine, Wave.sine, Wave.harmonic, Wave.rows,
    upper, lower, Wave.high, Wave.low, Wave.dot, shear, kick, projection, ← Complex.ofReal_pow,
    advectTerm, freq, length, EuclideanSpace.real_norm_sq_eq, vector,
    PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, Complex.real_smul]
  ring_nf
  rw [unit]
  ring

/-- The two mixed rows agree in the y coordinate after projection. -/
theorem outgoing (A ε : ℝ) {k : Lattice} (hk : k ∈ ({upper.k,lower.k} : Finset Lattice)) :
    vectorField 1 (initial A ε).val k 1 = 3 * I * A * ε / 20 := by
  have unit : ‖(!₂[1, 0, 0] : CVec)‖ ^ 2 = 1 := by
    norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_two]
  rw [vectorField, generated, PeriodicStability.laplacian, one_smul, Pi.add_apply]
  simp only [initial, addKick, Wave.cosine, Wave.sine, Wave.harmonic, Pi.add_apply]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · rw [Wave.rows_off shear _ (by decide), Wave.rows_off kick _ (by decide),
      Wave.rows_off lower _ (by decide), Wave.rows_pos]
    norm_num [upper, Wave.high, Wave.dot, shear, kick, projection, ← Complex.ofReal_pow,
      freq, length, EuclideanSpace.real_norm_sq_eq, vector, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, Complex.real_smul, Matrix.cons_val_two]
    ring_nf
    rw [unit,map_ofNat]
    norm_num
    ring
  · rw [Wave.rows_off shear _ (by decide), Wave.rows_off kick _ (by decide),
      Wave.rows_off upper _ (by decide), Wave.rows_pos]
    norm_num [lower, Wave.low, Wave.dot, shear, kick, projection, ← Complex.ofReal_pow,
      freq, length, EuclideanSpace.real_norm_sq_eq, vector, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, Complex.real_smul, Matrix.cons_val_two]
    ring_nf
    rw [unit,map_ofNat]
    norm_num
    ring

theorem upper_im (A ε : ℝ) :
    (vectorField 1 (initial A ε).val upper.k 1).im = 3/20*A*ε := by
  rw [outgoing A ε (by decide)]
  norm_num [Complex.div_ofNat_im]
  ring

theorem upper_ne {A ε : ℝ} (ha : A ≠ 0) (he : ε ≠ 0) :
    vectorField 1 (initial A ε).val upper.k ≠ 0 := by
  intro h
  have e := upper_im A ε
  simp [h, ha, he] at e

end
end APulso.Trip
