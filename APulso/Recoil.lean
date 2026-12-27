import APulso.PhaseRoot
import APulso.ReceiptCoast

/-! At one launch all changes to the surviving half-power rates
are on the donor pair. A third row already changes velocity. -/

namespace APulso.Phase
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime APulso.Slice APulso.Brocot Set Filter Topology
noncomputable section

theorem erase_oblique (s : ℝ) :
    omitRows (Rows.pair (1,1,0)) (triad s) = triad 0 := by
  apply Subtype.ext
  funext k
  rw [omitRows_apply]
  split
  · next hk =>
    simp only [Rows.pair,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;>
      norm_num [triad,rescale,datum,wind,addKick,Wave.cosine,Wave.harmonic,
        Wave.rows,oblique,horizontal,key,Prod.ext_iff]
  · next hk =>
    have off (z : ℂ) : (Wave.harmonic (oblique one_pos 1 (↑(1:ℕ))) z).val k = 0 :=
      Wave.rows_off _ _ hk
    simp only [triad,rescale,datum,addKick,Pi.smul_apply,Pi.add_apply,off]

theorem recoil :
    gain (triad (-1)) (1,1,0) = 896 ∧
    ∀ q : Lattice, outsideReceipt (Rows.pair (1,1,0)) (triad (-1)) q =
      if q ∈ (Rows.pair (1,0,0)).keys then 1024 else 0 := by
  constructor
  · norm_num [triad_gains,Prod.ext_iff]
  intro q
  have h : Disjoint (Rows.pair (1,0,0)).keys (Rows.pair (1,1,0)).keys := by decide
  by_cases hit : q ∈ (Rows.pair (1,1,0)).keys
  · have off : q ∉ (Rows.pair (1,0,0)).keys := fun hq => Finset.disjoint_left.mp h hq hit
    simp [outsideReceipt,hit,off]
  rw [← rate_change _ _ hit, erase_oblique,triad_gains,triad_gains]
  by_cases hv : q ∈ (Rows.pair (1,0,0)).keys
  · have other : Disjoint (Rows.pair (1,0,0)).keys (Rows.pair (0,1,0)).keys := by decide
    have off : q ∉ (Rows.pair (0,1,0)).keys := fun hq => Finset.disjoint_left.mp other hv hq
    rw [if_pos hv]
    simp only [Rows.pair] at off hv
    rw [if_neg off,if_neg off,if_pos hv,if_pos hv]
    norm_num
  · rw [if_neg hv]
    simp only [Rows.pair] at hv hit
    simp only [if_neg hv,if_neg hit]
    split <;> norm_num

def nextVelocity (s t : ℝ) := (PeriodicIVP.flow.value (triad s) t).val (1,2,0) 2

theorem next_speed (s : ℝ) :
    nextVelocity s 0 = 0 ∧
    HasDerivWithinAt (nextVelocity s) (128 * (s:ℂ)) (Ici 0) 0 := by
  constructor
  · simp [nextVelocity,PeriodicIVP.flow.initial,(fresh_row s).1]
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2
  have d := OpeningWeight.coefficient_right PeriodicIVP.flow (triad s) (1,2,0) le_rfl
    (PeriodicIVP.flow.positive _)
  rw [PeriodicIVP.flow.initial] at d
  rw [← (fresh_row s).2]
  exact proj.hasFDerivAt.comp_hasDerivWithinAt 0 d

/-- There is no change of the opening power rate in the empty row.
The difference of squared amplitudes appears at second order. -/
theorem next_power :
    Tendsto (fun t : ℝ => (‖nextVelocity (-1) t‖^2 - ‖nextVelocity 0 t‖^2) / t^2)
      (𝓝[>] 0) (𝓝 16384) := by
  have read (s : ℝ) : Tendsto (fun t : ℝ => ‖nextVelocity s t‖^2 / t^2)
      (𝓝[>] 0) (𝓝 (‖128 * (s:ℂ)‖^2)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
      ((next_speed s).2.mono Ioi_subset_Ici_self)
    apply (h.norm.pow 2).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have p : 0 < t := ht
    rw [slope_def_module,(next_speed s).1,sub_zero,sub_zero,norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr p.le),mul_pow,inv_pow,div_eq_inv_mul]
  simpa only [sub_div] using (show Tendsto (fun t : ℝ =>
    ‖nextVelocity (-1) t‖^2 / t^2 - ‖nextVelocity 0 t‖^2 / t^2)
      (𝓝[>] 0) (𝓝 16384) by
    convert (read (-1)).sub (read 0) using 2
    norm_num)

end
end APulso.Phase
