import APulso.SignalReturn
import APulso.VerticalReading

/-! At release the second row drives the signed first-row reading
of the fresh unforced flow. -/

namespace APulso.Nine
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set Filter
open scoped Topology
noncomputable section

variable {a g : ℝ → ℝ} {s H ε : ℝ} {v : ℝ → State}

private theorem release_rate (hv : Transverse a g s H ε v) (st : s ≤ H)
    (m : ℤ) (zero : row (v H) m = 0) (pos : 0 < observable (v H)) :
    HasDerivWithinAt (fun t => (row (PeriodicIVP.flow.value (v H) t) m).im)
      (-(speed ε s H / 2) * ((row (v H) (m-1)).re + (row (v H) (m+1)).re)) (Ici 0) 0 := by
  have vert := vertical_replay hv.path hv.jump H ⟨st, le_rfl⟩
  have adv := vert.nonlinear_eq (kick_plane (speed ε s H))
  rw [carrier, kick, Wave.cosine_bilinear, sub_zero] at adv
  have tr := transport (speed ε s H) ((v H).val - (carrier ε s H).val) m
  simp only [Pi.sub_apply, PiLp.sub_apply, carrier, kick_flat, sub_zero] at tr
  unfold kick at tr
  have live : (1:ℝ) ∈ (flowPrefix (v H)).attained :=
    (exactWeight _).global_of_pos pos 1 zero_le_one
  have eq := (Arc.of_coast live).equation 0 ⟨le_rfl,zero_lt_one⟩ (key m)
  rw [PeriodicIVP.flow.initial, Pi.zero_apply, add_zero] at eq
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt 0
    (proj.hasFDerivAt.comp_hasDerivWithinAt 0 eq)).congr_deriv
  change (vectorField 1 (v H).val (key m) 2).im = _
  unfold row at *
  rw [vectorField, adv]
  simp [one_smul, PeriodicStability.laplacian, zero, tr]

/-- With both lower rows closed, row two alone fixes the signed slope. -/
theorem row_rate (hv : Transverse a g s H ε v)
    (base : Arc (ux a) (fun t => (ux g t).val) s H)
    (st : s < H) (ne : ε ≠ 0) (small : |ε| * (H-s) < 1)
    (center : row (v H) 0 = 0) (quiet : test (v H) = 0)
    (pos : 0 < observable (v H)) :
    HasDerivWithinAt (fun t => test (PeriodicIVP.flow.value (v H) t))
      (ε * Real.exp (-(H-s)) / 2 * (row (v H) 2).re) (Ici 0) 0 := by
  have sys := change_system base hv.path hv.jump ne
  obtain ⟨p,n⟩ := driven_rows sys ne st.le small
  rw [quiet, Complex.ofReal_zero,mul_zero] at p n
  have sym := sys.reflect st.le small 2
  have nz : (ε : ℂ) ≠ 0 := by exact_mod_cast ne
  simp [change,x_row,div_left_inj' nz] at sym
  have d := (((release_rate hv st.le 1 p pos).add
    (release_rate hv st.le (-1) n pos)).neg.div_const 2)
  apply d.congr_deriv
  norm_num [speed, center, ← sym]

theorem row_revival (hv : Transverse a g s H ε v)
    (base : Arc (ux a) (fun t => (ux g t).val) s H)
    (st : s < H) (ne : ε ≠ 0) (small : |ε| * (H-s) < 1)
    (center : row (v H) 0 = 0) (quiet : test (v H) = 0)
    (live : (row (v H) 2).re ≠ 0) (pos : 0 < observable (v H)) :
    HasDerivWithinAt (fun t => test (PeriodicIVP.flow.value (v H) t))
      (ε * Real.exp (-(H-s)) / 2 * (row (v H) 2).re) (Ici 0) 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), test (PeriodicIVP.flow.value (v H) t) ≠ 0 := by
  have rate := row_rate hv base st ne small center quiet pos
  refine ⟨rate,?_⟩
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    (rate.mono Ioi_subset_Ici_self)
  have nzrate : ε * Real.exp (-(H-s)) / 2 * (row (v H) 2).re ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero ne (Real.exp_pos _).ne') (by norm_num)) live
  filter_upwards [lim.eventually (isOpen_ne.mem_nhds nzrate)] with t ht
  intro h
  simp [slope_def_field,PeriodicIVP.flow.initial,quiet,h] at ht

end
end APulso.Nine
