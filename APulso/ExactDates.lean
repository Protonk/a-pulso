import APulso.ExactTable

/-! Fix the wind first and prescribe every date exactly. Only the
initial vertical coefficients vary with the target. A single response
scale works for the entire target cube on this schedule. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl
open Filter Real Matrix
open scoped Topology
noncomputable section

variable {r a B : ℝ} {m n : ℕ} {d : Fin m → ℝ}

def release (r : ℝ) (x : Fin n → ℝ) :=
  under r (Band.combine (row_band 1) x)

theorem release_smul (r a : ℝ) (x : Fin n → ℝ) :
    release r (a • x) = under r (Band.combine (row_band a) x) := by
  have eq : (fun j => ∑ i, ((a • x) i : ℂ) * row 1 i j) =
      fun j => ∑ i, (x i:ℂ) * row a i j := by
    funext j
    exact Finset.sum_congr rfl fun i _ => by simp [row]; ring
  apply Subtype.ext
  simp only [release,under,Band.pair,addKick,Band.cargo,eq]

/-- Identification also holds for large vertical inputs whenever
their coasts are global. -/
theorem identify_exact (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < allowance B)
    (ord : StrictMono d) (pos : ∀ i, 0 < d i) {x y : Fin (m+1) → ℝ}
    (liveX : 0 < observable (release r x)) (liveY : 0 < observable (release r y))
    (lim : sineMode.amplitude (release r x) = sineMode.amplitude (release r y))
    (same : ∀ i, sineMode.center (release r x) (d i) =
      sineMode.center (release r y) (d i)) : x = y := by
  obtain ⟨a,ha,live⟩ := live_inputs m cheap
  have price := cheap.trans_le ((min_le_right _ _).trans (sub_le_self _ (exp_pos _).le))
  have det := table_det hr small price ha.ne' live ord pos
  have eq (v : Fin (m+1) → ℝ) : release r v =
      (wind r).pair (Band.combine (row_band a) (a⁻¹ • v)) := by
    simpa only [smul_inv_smul₀ ha.ne'] using! release_smul r a (a⁻¹ • v)
  rw [eq x] at liveX
  rw [eq y] at liveY
  suffices a⁻¹ • x = a⁻¹ • y by
    simpa only [smul_inv_smul₀ ha.ne'] using congrArg (a • ·) this
  apply Matrix.mulVec_injective_of_det_ne_zero det
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [table_zero,table_zero]
    rw [eq x,eq y,Band.amplitude_combine _ _ _ live liveX,
      Band.amplitude_combine _ _ _ live liveY] at lim
    exact lim
  | succ j =>
    rw [table_date,table_date]
    specialize same j
    rw [eq x,eq y,Band.center_combine _ _ _ live liveX (pos j).le,
      Band.center_combine _ _ _ live liveY (pos j).le] at same
    exact same

/-- With a specified wind there is one common scale for *all* bounded
targets at the exact dates. The resulting odd sine profile is unique. -/
theorem at_dates (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < allowance B)
    (ord : StrictMono d) (pos : ∀ i, 0 < d i) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ 1) →
      ∃! b : Fin (m+1) → ℝ, FixedRecord B c d y (release r b) := by
  obtain ⟨a,ha,live⟩ := live_inputs m cheap
  have price := cheap.trans_le ((min_le_right _ _).trans (sub_le_self _ (exp_pos _).le))
  have det := table_det hr small price ha.ne' live ord pos
  obtain ⟨c,hc,fit⟩ := uniform_scale (wind r) (row_band a) cheap live
    (fun i => (pos i).le) (table_solve det)
  refine ⟨c,hc,fun y hy => ?_⟩
  obtain ⟨x,hx⟩ := fit y hy
  have chosen : FixedRecord B c d y (release r (a • x)) := by
    rw [release_smul]
    exact hx
  refine ⟨a • x,chosen,fun z hz => ?_⟩
  exact identify_exact hr small cheap ord pos ((exp_pos _).trans hz.floor)
    ((exp_pos _).trans chosen.floor) (hz.zero.trans chosen.zero.symm)
    (fun i => (hz.values i).trans (chosen.values i).symm)

/-- Choose the wind before even the number of readings. The scale can
be chosen after the dates but before the desired observations. -/
theorem exact_dates (budget : 0 < B) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (m : ℕ) (d : Fin m → ℝ),
      StrictMono d → (∀ i, 0 < d i) →
      ∃ c : ℝ, 0 < c ∧ ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ 1) →
        ∃! b : Fin (m+1) → ℝ, FixedRecord B c d y (release r b) := by
  have low : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1/4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  filter_upwards [wind_small (band 1 1) budget,low,self_mem_nhdsWithin]
    with r cheap sm rp m d ord pos
  have hr : 0 < r := rp
  exact at_dates hr.ne' (by rwa [abs_of_pos hr]) cheap ord pos

end
end APulso.Slice.Late
