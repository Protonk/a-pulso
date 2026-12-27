import APulso.VerticalScale
import Toromi.GlobalControlStretch
import Toromi.StrainGeometry
import Toromi.GlobalControlFlow

namespace APulso.Planar
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.Lifetime Toromi.StrainField Set
noncomputable section

variable {v : State} {t : ℝ}

private theorem cubic_zero (hp : Planar v.val) (x : TorusSeries.Point) :
    cubicGradient (gradient v.val x) = 0 := by
  have flat (j) : gradient v.val x 2 j = 0 := by
    simp [gradient,grad,hp.flat,TorusSeries.series]
  have plane (i) : gradient v.val x i 2 = 0 := by
    unfold gradient TorusSeries.series
    refine Eq.trans ?_ (show (∑' _ : Lattice, (0 : ℂ)) = 0 by simp)
    apply tsum_congr
    intro k
    by_cases h : k.2.2 = 0
    · simp [grad,TorusSeries.symbol,vector,h]
    · simp [grad,hp.plane _ h]
  have tr := trace_zero v x
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three,flat,add_zero] at tr
  have diag : gradient v.val x 1 1 = -gradient v.val x 0 0 := by linear_combination tr
  simp only [cubicGradient,Fin.sum_univ_three,flat,plane,diag]
  ring

private theorem coast_rate (hp : Planar v.val) (ht : 0 ≤ t)
    (live : before (PeriodicIVP.flow.limit v) t) :
    HasDerivWithinAt (fun r => sizeAt 1 (PeriodicIVP.flow.value v r).val ^ 2)
      (-2 * sizeAt 2 (PeriodicIVP.flow.value v t).val ^ 2) (Ici t) t := by
  have p := hp.coast ⟨ht,live⟩ t ⟨ht,le_rfl⟩
  obtain ⟨d,der,eq⟩ := enstrophy_stretch v ht live
  simp only [cubic_zero p] at eq
  have m : ObservablePairing.mean (fun _ => 0) = 0 := by
    simp [ObservablePairing.mean, Interpretation.fourierCoeff,Interpretation.mean1]
  rw [m] at eq
  convert der using 1
  linarith

theorem global (hp : Planar v.val) : PeriodicIVP.flow.limit v = none := by
  apply global_of_wiener v (B := 32 * sizeAt 1 v.val ^ 2)
  intro t ht live
  let E (s : ℝ) := sizeAt 1 (PeriodicIVP.flow.value v s).val ^ 2
  let R (s : ℝ) := sizeAt 2 (PeriodicIVP.flow.value v s).val ^ 2
  let W (s : ℝ) := wiener (PeriodicIVP.flow.value v s).val ^ 2
  have ce : ContinuousOn E (Icc 0 t) := (sobolev_path _ v (by decide : 1 ≤ 3) ht live).pow 2
  have cr : ContinuousOn R (Icc 0 t) := (sobolev_path _ v (by decide : 2 ≤ 3) ht live).pow 2
  have cw : ContinuousOn W (Icc 0 t) := by
    apply ((OpeningWeight.capped_path PeriodicIVP.flow v 0 ht live).pow 2).congr
    intro r _
    simp only [OpeningWeight.amount,OpeningWeight.weightedRow,OpeningWeight.cap,Nat.min_zero,
      pow_zero,one_mul,Pi.pow_apply,W,wiener]
  have pay := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht ce
    (fun s hs => (hp.coast_rate hs.1.le (fun m hm => hs.2.trans (live m hm))).mono Ioi_subset_Ici_self)
    ((cr.const_mul (-2)).intervalIntegrable_of_Icc ht)
  have cost (s : ℝ) (_ : s ∈ Icc 0 t) : W s ≤ 64 * R s := by
    let a := PeriodicIVP.flow.value v s
    have b := (OpeningWeight.sobolev_fourier 0 a.val a.property.1.1
      (lower_order a.property.1.1 (by decide) a.property.2)).2
    simp only [profile,pow_zero,one_mul] at b
    have h : 0 ≤ wiener a.val := tsum_nonneg (fun _ => norm_nonneg _)
    change wiener a.val ^ 2 ≤ 64 * sizeAt 2 a.val ^ 2
    apply (pow_le_pow_left₀ h b 2).trans
    exact le_of_eq (by ring)
  have upper := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
    (cw.intervalIntegrable_of_Icc ht) ((cr.const_mul 64).intervalIntegrable_of_Icc ht) cost
  rw [intervalIntegral.integral_const_mul] at upper pay
  have e0 : E 0 = sizeAt 1 v.val ^ 2 := by simp [E,PeriodicIVP.flow.initial]
  change (∫ s in 0..t, W s) ≤ _
  linarith only [upper,pay,e0,show 0 ≤ E t from sq_nonneg _]

theorem enstrophy_rate (hp : Planar v.val) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => sizeAt 1 (PeriodicIVP.flow.value v r).val ^ 2)
      (-2 * sizeAt 2 (PeriodicIVP.flow.value v t).val ^ 2) (Ici t) t :=
  hp.coast_rate ht (by simp [before,hp.global])

theorem enstrophy_cont (hp : Planar v.val) (ht : 0 ≤ t) :
    ContinuousOn (fun r => sizeAt 1 (PeriodicIVP.flow.value v r).val ^ 2) (Icc 0 t) :=
  (sobolev_path PeriodicIVP.flow v (by decide : 1 ≤ 3) ht (by simp [before,hp.global])).pow 2

end
end APulso.Planar
