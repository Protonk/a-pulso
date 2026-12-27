import APulso.PhaseDelay
import APulso.RowGain
import Toromi.LifetimeComparisonProjection

/-! Opposite motion of the very first Brocot refinement, starting
from equality at every depth. The two fields are global. -/

namespace APulso.Phase
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Slice APulso.Brocot Set
open scoped InnerProductSpace
noncomputable section

def triad (s : ℝ) := rescale (datum 1 s) 16

private theorem vertical (s : ℝ) :
    Vertical ((triad s).val - (wind one_pos 32).val) := by
  have eq : (wind one_pos 32).val = (16:ℝ) • (wind one_pos 2).val := by
    rw [wind,wind,Wave.cosine_scaled _ 32, Wave.cosine_scaled _ 2,smul_smul]
    norm_num
  rw [eq]
  have h := (gap 1 s).smul 16
  rw [smul_sub] at h
  exact h

theorem triad_global (s : ℝ) : 0 < observable (triad s) := by
  have p : Planar (wind one_pos 32).val := ⟨wind_plane _ _,wind_flat _ _⟩
  exact observable_pos_of_planar p ((observable_pos_iff_global _).mpr p.global) (vertical s)

theorem one_record (n : ℕ) : Q n (triad 1) = Q n (triad (-1)) := by
  simp only [Q,meter,triad,rescale,Pi.smul_apply,norm_smul,Complex.ofReal_neg,
    Complex.ofReal_one,row_norm one_pos]

private def H : Lattice := (0,1,0)
private def V : Lattice := (1,0,0)
private def W : Lattice := (1,1,0)
private def keys : Finset Lattice := {H,-H,V,-V,W,-W}

private theorem support (s : ℝ) (k : Lattice) (out : k ∉ keys) :
    (triad s).val k = 0 := by
  simp only [keys,Finset.mem_insert,Finset.mem_singleton,not_or] at out
  obtain ⟨a,b,c,d,e,f⟩ := out
  have h : (wind one_pos 2).val k = 0 :=
    Wave.rows_off _ _ (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨a,b⟩)
  have v (x) : (Wave.harmonic (oblique one_pos 1 0) x).val k = 0 :=
    Wave.rows_off _ _ (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨c,d⟩)
  have w (x) : (Wave.harmonic (oblique one_pos 1 (↑(1:ℕ))) x).val k = 0 :=
    Wave.rows_off _ _ (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨e,f⟩)
  simp only [triad,rescale,datum,addKick,Pi.smul_apply,Pi.add_apply,h,v,w,add_zero,smul_zero]

private def drift (v : State) (k : Lattice) :=
  (inner ℂ (v.val k) (vectorField 1 v.val k)).re

private theorem mirror (v : State) (k : Lattice) : drift v (-k) = drift v k := by
  rw [drift,drift, v.property.1.2.1,(field_legal v).2.1]
  simp [conjVec,PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply]

private theorem drift_H (s : ℝ) : drift (triad s) H = -256 := by
  have b := (vertical s).nonlinear (wind_plane one_pos 32)
  have f := b.first H
  rw [wind,Wave.cosine_bilinear,sub_zero] at f
  rw [drift,vectorField,one_smul,inner_add_right,Complex.add_re]
  have h : (triad s).val H = WithLp.toLp 2 ![(16:ℂ),0,0] := by
    ext i
    fin_cases i <;> norm_num [H,triad,rescale,datum,wind,addKick,Wave.cosine,Wave.harmonic,
      Wave.rows,oblique,horizontal,key,Prod.ext_iff,Complex.real_smul,Matrix.cons_val_two]
  rw [PeriodicStability.laplacian,h]
  have l : length H ^ 2 = 1 := by
    norm_num [H,length,vector,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Matrix.cons_val_two]
  norm_num [l,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three,Complex.real_smul,
    Matrix.cons_val_two,f,EuclideanSpace.norm_eq]

private theorem transport_law (s : ℝ) (j : ℤ) :
    bilinear (triad s).val (triad s).val (key 1 1 j) 2 =
      -Complex.I * ((1:ℕ) * (32:ℂ)) / 2 *
        ((triad s).val (key 1 1 (j-1)) 2 + (triad s).val (key 1 1 (j+1)) 2) := by
  have b := (vertical s).nonlinear_eq (wind_plane one_pos 32)
  rw [show bilinear (wind one_pos 32).val (wind one_pos 32).val = 0 from
    Wave.cosine_bilinear _ _,sub_zero] at b
  rw [b,wind_transport]
  simp [wind_flat]

private theorem triad_W (s : ℝ) : (triad s).val W = WithLp.toLp 2 ![(0:ℂ),0,8*s*Complex.I] := by
  ext i
  fin_cases i <;> norm_num [W,triad,rescale,datum,wind,addKick,Wave.cosine,Wave.harmonic,
    Wave.rows,oblique,horizontal,key,Prod.ext_iff,Complex.real_smul,Matrix.cons_val_two]
  ring

private theorem drift_VW (s : ℝ) :
    drift (triad s) V = -64 + 1024*s ∧
    drift (triad s) W = -128*s^2 - 1024*s := by
  have v : (triad s).val V = WithLp.toLp 2 ![(0:ℂ),0,8] := by
    ext i
    fin_cases i <;> norm_num [V,triad,rescale,datum,wind,addKick,Wave.cosine,Wave.harmonic,
      Wave.rows,oblique,horizontal,key,Prod.ext_iff,Complex.real_smul,Matrix.cons_val_two]
  have w := triad_W s
  have p := transport_law s 0
  have q := transport_law s 1
  change bilinear _ _ V 2 = _ * ((triad s).val (key 1 1 (-1)) 2 + (triad s).val W 2) at p
  change bilinear _ _ W 2 = _ * ((triad s).val V 2 + (triad s).val (key 1 1 2) 2) at q
  rw [w,support s _ (by decide)] at p
  rw [v,support s _ (by decide)] at q
  have lv : length V ^ 2 = 1 := by norm_num [V,length,vector,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Matrix.cons_val_two]
  have lw : length W ^ 2 = 2 := by norm_num [W,length,vector,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Matrix.cons_val_two]
  norm_num [drift,vectorField,PeriodicStability.laplacian,v,w,lv,lw,
    PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_three,Complex.real_smul,
    Matrix.cons_val_two,p,q]
  constructor <;> ring

private theorem drift_gain (u : State) (k : Lattice) : drift u k = gain u k := by
  rw [drift,vectorField,one_smul,inner_add_right,Complex.add_re,PeriodicStability.laplacian]
  change (inner ℂ (u.val k) (((-(length k)^2 : ℝ) : ℂ) • u.val k)).re + _ = _
  rw [inner_smul_right,Complex.re_ofReal_mul,
    show (inner ℂ (u.val k) (u.val k)).re = ‖u.val k‖ ^ 2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) (u.val k)]
  unfold gain rowWork
  ring

theorem triad_gains (s : ℝ) (k : Lattice) :
    gain (triad s) k =
      if k ∈ ({(0,1,0),-(0,1,0)} : Finset Lattice) then -256
      else if k ∈ ({(1,0,0),-(1,0,0)} : Finset Lattice) then -64 + 1024*s
      else if k ∈ ({(1,1,0),-(1,1,0)} : Finset Lattice) then -128*s^2 - 1024*s
      else 0 := by
  rw [← drift_gain]
  obtain ⟨v,w⟩ := drift_VW s
  by_cases h : k ∈ keys
  · simp only [keys,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [mirror,drift_H,v,w] <;> norm_num [H,V,W,Prod.ext_iff]
  · rw [drift,support s k h,inner_zero_left,Complex.zero_re]
    simp only [keys,H,V,W,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    simp at h
    simp [h]

theorem fresh_row (s : ℝ) :
    (triad s).val (1,2,0) = 0 ∧
    vectorField 1 (triad s).val (1,2,0) 2 = 128 * (s:ℂ) := by
  have h := support s (1,2,0) (by decide)
  refine ⟨h,?_⟩
  have t := transport_law s 2
  change bilinear _ _ (1,2,0) 2 = _ * ((triad s).val W 2 + (triad s).val (1,3,0) 2) at t
  rw [triad_W, support s (1,3,0) (by decide)] at t
  norm_num [vectorField,PeriodicStability.laplacian,h,t,Matrix.cons_val_two]
  ring_nf
  simp [Complex.I_sq]

private theorem half_turn (z : ℝ) (h : Real.cos (z/2) = -1) (u : Real.sin (z/2) = 0) :
    cost 1 z = 16 := by
  have c := chord_eq z 0 (1/2) (by norm_num)
  norm_num [show z * (1/2) = z/2 by ring,h,u] at c
  norm_num [cost,tree,width,← div_eq_mul_inv,c]

private theorem weights :
    let w := Brocot.weight 1
    let a := 16 / (2 * Real.pi)^2
    w H = a ∧ w (-H) = a ∧ w V = a ∧ w (-V) = a ∧ w W = 2*a ∧ w (-W) = 2*a := by
  have p : cost 1 (2*Real.pi) = 16 := half_turn _ (by simp) (by simp)
  have n : cost 1 (-(2*Real.pi)) = 16 := half_turn _ (by simp [neg_div]) (by simp [neg_div])
  have z : cost 1 0 = 0 := by simp [cost,tree,chord]
  norm_num [Brocot.weight,H,V,W,vector,Fin.sum_univ_three,Matrix.cons_val_two,p,n,z]
  ring

private theorem opening_sum (s : ℝ) (w : Lattice → ℝ) (r : ℝ)
    (hw : w H = r ∧ w (-H) = r ∧ w V = r ∧ w (-V) = r ∧ w W = 2*r ∧ w (-W) = 2*r) :
    Brocot.transfer w (triad s) - Brocot.dissipation w (triad s) =
      r * 2 * (-320 - 256*s^2 - 1024*s) := by
  let u := triad s
  unfold Brocot.transfer Brocot.dissipation
  rw [tsum_eq_sum (s := keys) (fun k h => by simp [support s k h]),
    tsum_eq_sum (s := keys) (fun k h => by simp [support s k h]),← Finset.sum_sub_distrib]
  have row (k : Lattice) : w k * (inner ℂ (u.val k) (bilinear u.val u.val k)).re -
      w k * length k ^ 2 * ‖u.val k‖ ^ 2 = w k * drift u k := by
    rw [drift_gain,gain,rowWork]
    ring
  apply Eq.trans (Finset.sum_congr rfl fun k _ => row k)
  obtain ⟨a,b,c,d,e,f⟩ := hw
  obtain ⟨v,t⟩ := drift_VW s
  rw [keys,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_pair (by decide)]
  simp only [u,mirror,a,b,c,d,e,f,drift_H,v,t]
  ring

theorem oblique_work : rowWork (triad (-1)) (1,1,0) = 1024 := by
  have g := (drift_VW (-1)).2
  have l : length W ^ 2 = 2 := by
    norm_num [W,length,vector,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Matrix.cons_val_two]
  rw [drift_gain,gain,l,triad_W] at g
  norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_two] at g
  change rowWork (triad (-1)) W = 1024
  linarith

/-- Even the full squared slope is rising at the launch used in the
single-pair experiment. -/
theorem launch_rise :
    HasDerivWithinAt (fun t => slopeSize (PeriodicIVP.flow.value (triad (-1)) t))
      1792 (Ici 0) 0 := by
  apply (slope_rate (triad (-1)) ⟨le_rfl,PeriodicIVP.flow.positive _⟩).congr_deriv
  have eq := opening_sum (-1) (fun k => length k ^ 2) 1 (by
    norm_num [MildState.length_neg,H,V,W,length,vector,EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three,Matrix.cons_val_two])
  rw [PeriodicIVP.flow.initial,production,loss,eq]
  norm_num

/-- The velocities differ only by a sign on a conjugate pair. The first
refinement starts by growing for s = −1 and shrinking for s = 1. -/
theorem root_rate (s : ℝ) :
    HasDerivWithinAt (fun t => Q 1 (PeriodicIVP.flow.value (triad s) t))
      (4 * (16 / (2 * Real.pi)^2) * (-320 - 256*s^2 - 1024*s)) (Ici 0) 0 := by
  apply (meter_rate (weight_bounds 1) (triad s) le_rfl
    (PeriodicIVP.flow.positive _)).congr_deriv
  rw [PeriodicIVP.flow.initial,opening_sum _ _ _ weights]
  ring

open Filter Topology in
theorem opposite :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      Q 1 (PeriodicIVP.flow.value (triad 1) t) < Q 1 (triad 1) ∧
      Q 1 (triad 1) < Q 1 (PeriodicIVP.flow.value (triad (-1)) t) := by
  have up := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    ((root_rate (-1)).mono Ioi_subset_Ici_self)
  have down := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    ((root_rate 1).mono Ioi_subset_Ici_self)
  have pos : 0 < 16 / (2 * Real.pi)^2 := by positivity
  filter_upwards [self_mem_nhdsWithin,
    up.eventually (lt_mem_nhds (a := 0) (by linarith only [pos])),
    down.eventually (gt_mem_nhds (a := 0) (by linarith only [pos]))]
    with t (ht : 0 < t) u d
  rw [slope_def_field,sub_zero,lt_div_iff₀ ht,zero_mul,sub_pos,PeriodicIVP.flow.initial] at u
  rw [slope_def_field,sub_zero,div_lt_iff₀ ht,zero_mul,sub_neg,PeriodicIVP.flow.initial] at d
  exact ⟨d,(one_record 1).trans_lt u⟩

end
end APulso.Phase
