import APulso.SliceCoast
import APulso.ThreadLabels

/-! What an odd rate determines for two actual arcs under one prescription.
Here the vertical profiles can be complex on the whole signed transverse
line. No reflection or phase restriction is imposed. -/

namespace APulso.Agreement
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability Toromi.GlobalControl
open Slice Set Filter
open scoped Topology
noncomputable section

variable {s t H d : ℝ} {K : ℕ} {u v : ℝ → State} {f : ℝ → Coeffs}

/-- At this point the horizontal part of the velocity is 2d cos y. -/
def overShear (a : State) (d : ℝ) :=
  Vertical (a.val - (wind (N := 1) one_pos (2*d)).val)

def rowRate (K : ℕ) (u : ℝ → State) (t : ℝ) (j : ℤ) :=
  derivWithin (rows K 1 u j) (Ici t) t

/-- Moving the origin multiplies the shear coefficient by ω. If the
middle phase is z, the two adjacent phases are z times the conjugate
of ω and z times ω. Both products take the middle phase. -/
theorem translate_products (D l r z ω : ℂ) (unit : ‖ω‖ = 1) :
    (ω * D) * (z * star ω * l) = z * (D * l) ∧
      star (ω * D) * (z * ω * r) = z * (star D * r) := by
  have one : ω * star ω = 1 := by
    simpa [unit] using Complex.mul_conj' ω
  rw [star_mul]
  constructor
  · linear_combination (D*z*l) * one
  · linear_combination (star D*z*r) * one

theorem row_continuous (hu : Arc u f 0 H) (K : ℕ) (j : ℤ) :
    ContinuousOn (rows K 1 u j) (Icc 0 H) := Slice.row_cont K 1 hu j

theorem row_bound (hu : Arc u f s H) (K : ℕ) :
    ∃ M : ℝ, ∀ j, ∀ t ∈ Icc s H, ‖rows K 1 u j t‖ ≤ M := by
  obtain ⟨M,_,cap⟩ := hu.mass_bound
  refine ⟨M,fun j t ht => ?_⟩
  have sm := (summable_masses (u t).property.1.1
    (lower_order (u t).property.1.1 (by decide : 3 ≤ 5) (u t).property.2)).2.1
  exact (PiLp.norm_apply_le ((u t).val (key K 1 j)) 2).trans
    ((sm.le_tsum _ (fun _ _ => norm_nonneg _)).trans (cap t ht))

theorem row_law (hu : Arc u f s H) (ht : t ∈ Ico s H)
    (vu : overShear (u t) d) (K : ℕ) (j : ℤ) :
    HasDerivWithinAt (rows K 1 u j)
      ((-(length (key K 1 j))^2) • rows K 1 u j t +
      (-Complex.I * (K:ℂ) * (d:ℂ)) * (rows K 1 u (j-1) t + rows K 1 u (j+1) t) +
      f t (key K 1 j) 2) (Ici t) t := by
  have adv := Vertical.nonlinear_eq vu (wind_plane one_pos _)
  rw [wind, Wave.cosine_bilinear, sub_zero] at adv
  let read := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2
  have law := read.hasFDerivAt.comp_hasDerivWithinAt t (hu.equation t ht (key K 1 j))
  apply law.congr_deriv
  change (vectorField 1 (u t).val (key K 1 j) + f t (key K 1 j)) 2 = _
  have tr := wind_transport K (N := 1) one_pos (2*d)
    ((u t).val - (wind one_pos (2*d)).val) j
  simp only [Pi.sub_apply, PiLp.sub_apply, wind_flat, sub_zero, Nat.cast_one] at tr
  unfold wind at tr
  simp only [vectorField, adv, PeriodicStability.laplacian, one_smul,
    PiLp.add_apply, PiLp.smul_apply, rows, tr]
  push_cast
  ring

private theorem decay_even (K : ℕ) (u : ℝ → State) (j : ℤ) (t : ℝ) :
    Tendsto (fun n : ℕ => rows K 1 u (2*(j+n)) t) atTop (𝓝 0) := by
  have inj : Function.Injective (fun n : ℕ => key K 1 (2*(j+n))) := by
    intro a b h
    simp [key] at h
    omega
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (((Thread.sum_component (u t) 2).comp_injective inj).tendsto_atTop_zero)

/-- With the odd values fixed, matching their right derivatives fixes
all the even values at this longitudinal frequency. Exactly two factors
can disable the comparison. -/
theorem odd_rates_iff (hu : Arc u f s H) (hv : Arc v f s H) (ht : t ∈ Ico s H)
    (vu : overShear (u t) d) (vv : overShear (v t) d)
    (odd : ∀ j : ℤ, rows K 1 u (2*j+1) t = rows K 1 v (2*j+1) t) :
    (∀ j : ℤ, rowRate K u t (2*j+1) = rowRate K v t (2*j+1)) ↔
      d = 0 ∨ K = 0 ∨ ∀ j : ℤ, rows K 1 u (2*j) t = rows K 1 v (2*j) t := by
  have atRow (j : ℤ) :
      rowRate K u t (2*j+1) = rowRate K v t (2*j+1) ↔
      -Complex.I * (K:ℂ) * (d:ℂ) * (rows K 1 u (2*j) t + rows K 1 u (2*(j+1)) t) =
      -Complex.I * (K:ℂ) * (d:ℂ) * (rows K 1 v (2*j) t + rows K 1 v (2*(j+1)) t) := by
    unfold rowRate
    rw [(row_law hu ht vu _ _).derivWithin (uniqueDiffWithinAt_Ici t),
      (row_law hv ht vv _ _).derivWithin (uniqueDiffWithinAt_Ici t), odd, add_sub_cancel_right,
      show 2*j+1+1 = 2*(j+1) by ring, add_left_inj, add_right_inj]
  simp only [atRow]
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hd => or_iff_not_imp_left.mpr fun hk => ?_
    have ne : -Complex.I * (K:ℂ) * (d:ℂ) ≠ 0 := by simp [hd,hk]
    let w (j : ℤ) := rows K 1 u (2*j) t - rows K 1 v (2*j) t
    have flip (j : ℤ) : w (j+1) = -w j := by
      have e := mul_left_cancel₀ ne (h j)
      unfold w
      linear_combination e
    intro j
    have same (n : ℕ) : ‖w (j+n)‖ = ‖w j‖ := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, ← add_assoc, flip, norm_neg, ih]
    have limit := ((decay_even K u j t).sub (decay_even K v j t)).norm
    have z : Tendsto (fun _ : ℕ => ‖w j‖) atTop (𝓝 0) := by
      simp only [sub_zero, norm_zero] at limit
      exact limit.congr same
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds z))
  · rintro (rfl | rfl | h) <;> intro j
    · simp
    · simp
    · rw [h, h]

end
end APulso.Agreement
