import APulso.TripRead

namespace APulso.Trip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure Complex
open scoped InnerProductSpace
noncomputable section

/-- The shear reads only the horizontal component. Incompressibility changes
the transported frequency to the output frequency in the scalar factor. -/
private theorem term (w : State) (p : Lattice) :
    ‖advectTerm w.val w.val shear.k p 0‖ ≤
      ‖w.val p 1‖^2 + ‖w.val (shear.k-p) 0‖^2 := by
  have sub : freq (shear.k-p) = freq shear.k - freq p := by
    ext i
    fin_cases i <;> simp [freq]
  have row : inner ℂ (freq shear.k) (w.val p) = 2 * w.val p 1 := by
    norm_num [shear, freq, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      Matrix.cons_val_two,map_ofNat]
    ring
  rw [advectTerm,sub,inner_sub_left,w.property.1.2.2,sub_zero,row,PiLp.smul_apply,
    norm_smul,norm_mul,norm_neg,norm_I,one_mul,norm_mul]
  norm_num
  nlinarith [sq_nonneg (‖w.val p 1‖ - ‖w.val (shear.k-p) 0‖)]

theorem shear_load (w : State) :
    |(bilinear w.val w.val shear.k 0).re| ≤ energy w := by
  have h := lower_order w.property.1.1 (by decide : 0 ≤ 5) w.property.2
  have sum : Summable (fun p => ‖w.val p‖^2) := by simpa [regular,profile] using h
  have component (i : Fin 3) : Summable (fun p => ‖w.val p i‖^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p =>
      pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (w.val p) i) _) sum
  have moved : Summable (fun p => ‖w.val (shear.k-p) 0‖^2) :=
    (Equiv.subLeft shear.k).summable_iff.mpr (component 0)
  have conv := convolution_converges h
    (lower_order w.property.1.1 (by decide : 1 ≤ 5) w.property.2) shear.k
  let read := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) 0
  have proj (z : CVec) : projection shear.k z 0 = read z := by
    simp [projection,shear,freq,read]
  apply (Complex.abs_re_le_norm _).trans
  rw [bilinear,proj,read.map_tsum conv]
  have sm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term w) ((component 1).add moved)
  apply (norm_tsum_le_tsum_norm sm).trans
  apply (sm.tsum_le_tsum (term w) ((component 1).add moved)).trans
  rw [(component 1).tsum_add moved,show (∑' p, ‖w.val (shear.k-p) 0‖^2) = ∑' p, ‖w.val p 0‖^2 from
    (Equiv.subLeft shear.k).tsum_eq (fun p => ‖w.val p 0‖^2),
    ← (component 1).tsum_add (component 0),SlowMode.l2]
  apply ((component 1).add (component 0)).tsum_le_tsum _ sum
  intro p
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  linarith [sq_nonneg ‖w.val p 2‖]

end
end APulso.Trip
