import APulso.ShearPrescriptionSquare
import APulso.ShearInput
import APulso.SquareRate

/-! Identify both orders of a split on the actual coast, at every
attained date. Only the shear transports. -/

namespace APulso.ShearBand
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime APulso.Slice Interference
open FourierProducts RelayPositive SupplyBound Set
open scoped InnerProductSpace
noncomputable section

def output (K : ℕ) (j : ℤ) : Lattice := (K,j,0)

theorem mark (K : ℕ) (g : ℤ) :
    SquareRate.mark (H 1) (H 2) (output K 0) (output K g) = -2*g := by
  simp [SquareRate.mark,CyclicSheets.dot,H,output]

variable {A : ℤ → ℝ} {K : ℕ} {t : ℝ}

theorem off_line (hf : Band (phase A)) (hk : 0 < K) (J : ℕ) (f : ℤ → ℝ)
    {L : ℕ} (other : L ≠ K) (j : ℤ) (ht : 0 ≤ t) :
    line L (start hf hk J f) j t = 0 := by
  have hz := Band.current_of_vertical hf (start_global hf hk J f)
    (by rw [hf.drift_zero]; exact start_vertical hf hk J f) L
  apply hz.silent (sq_nonneg _) _ j ht
  intro i
  simp only [rows,PeriodicIVP.flow.initial,start,addKick,Pi.add_apply,PiLp.add_apply,
    Band.flat,zero_add,sumState_apply,oblique_other hk 1 _ _ L other,Finset.sum_const_zero]

theorem vertical_difference (hf : Band (phase A)) (hk : 0 < K) (J : ℕ) (f : ℤ → ℝ)
    (ht : 0 ≤ t) :
    Vertical ((PeriodicIVP.flow.value (start hf hk J f) t).val - (hf.drift t).val) := by
  have live := (exactWeight _).global_of_pos (start_global hf hk J f) t ht
  apply (Arc.of_coast live).vertical_difference (hf.coast t) (fun _ _ => hf.drift_plane _)
    (fun _ _ => Vertical.zero.sub Vertical.zero) _ t (right_mem_Icc.mpr ht)
  rw [PeriodicIVP.flow.initial,hf.drift_zero]
  exact start_vertical hf hk J f

theorem shear_row (hf : Band (phase A)) (hk : 0 < K) (J : ℕ) (f : ℤ → ℝ)
    (m : ℤ) (ht : 0 ≤ t) :
    (PeriodicIVP.flow.value (start hf hk J f) t).val (H m) =
      X (Complex.I * heat A m t) := by
  have d := vertical_difference hf hk J f ht
  have z : (PeriodicIVP.flow.value (start hf hk J f) t).val (H m) 2 = 0 := by
    simpa [line,rows,key,H] using off_line hf hk J f hk.ne m ht
  have eq : (PeriodicIVP.flow.value (start hf hk J f) t).val (H m) = (hf.drift t).val (H m) := by
    ext i
    fin_cases i
    · exact sub_eq_zero.mp (d.first (H m))
    · exact sub_eq_zero.mp (d.second (H m))
    · exact z.trans (hf.drift_flat _ _).symm
  rw [eq,Band.drift_val,H,Band.shear_row]
  ext i
  fin_cases i <;>
    simp [X,LocalH3.heatFactor,max_eq_left ht,Band.line_sq,phase,heat,Complex.real_smul,
      Matrix.cons_val_two]
  ring_nf

theorem vertical_row (hf : Band (phase A)) (hk : 0 < K) (J : ℕ) (f : ℤ → ℝ)
    (j : ℤ) (ht : 0 ≤ t) :
    (PeriodicIVP.flow.value (start hf hk J f) t).val (output K j) =
      Z (profile K (start hf hk J f) j t) := by
  have d := vertical_difference hf hk J f ht
  have zero : (hf.drift t).val (output K j) = 0 := by
    simp [output,Band.drift_val,Band.shear,Band.line,hk.ne']
  ext i
  fin_cases i
  · simpa [zero,Z] using d.first (output K j)
  · simpa [zero,Z] using d.second (output K j)
  · simpa [line,rows,key,output,Z,Matrix.cons_val_two] using start_real hf hk J f j ht

private theorem transport (K : ℕ) (n j : ℤ) (a b : ℝ) :
    interaction (output K n) (output K j) (X (Complex.I * a)) (Z b) = Z (K*a*b : ℝ) := by
  change (-Complex.I * inner ℂ (freq (output K j)) (X (Complex.I * a))) •
    projection (output K n) (Z b) = _
  ext i
  fin_cases i <;> simp [projection,output,X,Z,freq,PiLp.inner_apply,Fin.sum_univ_three,
    Matrix.cons_val_two,smul_eq_mul]
  linear_combination -(K:ℂ) * a * b * Complex.I_sq

private theorem reverse (K : ℕ) (n m : ℤ) (a b : ℝ) :
    interaction (output K n) (H m) (Z b) (X (Complex.I * a)) = 0 := by
  change (-Complex.I * inner ℂ (freq (H m)) (Z b)) • projection (output K n) _ = _
  simp [H,Z,freq,PiLp.inner_apply,Fin.sum_univ_three,Matrix.cons_val_two]

/-- Each signed contribution uses the current velocity on all three rows. -/
theorem contribution (hf : Band (phase A)) (hk : 0 < K) (J : ℕ) (f : ℤ → ℝ)
    (m j : ℤ) (ht : 0 ≤ t) :
    let x := start hf hk J f
    c (PeriodicIVP.flow.value x t) (output K j,H m) =
      length (output K j) * (K * heat A m t * profile K x j t * profile K x (j-m) t) := by
  intro x
  have partner : output K j - H m = output K (j-m) := by simp [output,H]
  have back : output K j - output K (j-m) = H m := by rw [← partner,sub_sub_cancel]
  unfold x
  simp only [c,incoming_eq,back,partner,shear_row hf hk J f _ ht,
    vertical_row hf hk J f _ ht,transport,reverse,along,inner_zero_right,Z_inner]
  apply congrArg (length (output K j) * ·)
  simp
  ring

end
end APulso.ShearBand
