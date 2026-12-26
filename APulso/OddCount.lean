import APulso.ExactDates

/-! Sharpness within the initial segments of the odd sine family.
Alternating signs alone require the extra mode when the limiting
amplitude is zero. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl
open Matrix Set Real
noncomputable section

variable {r B : ℝ} {m : ℕ} {b : Fin (m+1) → ℝ}

/-- A zero amplitude and m positive zeros exhaust the first m+1
odd modes. The meter is then silent on the entire coast. -/
theorem release_zero {d : Fin m → ℝ} (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < allowance B)
    (ord : StrictMono d) (pos : ∀ i, 0 < d i)
    (live : 0 < observable (release r b)) (zero : sineMode.amplitude (release r b) = 0)
    (roots : ∀ i, sineMode.signal (release r b) (d i) = 0) :
    b = 0 ∧ ∀ t, 0 ≤ t → sineMode.signal (release r b) t = 0 := by
  obtain ⟨a,ha,basis⟩ := live_inputs m cheap
  have price := cheap.trans_le ((min_le_right _ _).trans (sub_le_self _ (exp_pos _).le))
  have det := table_det hr small price ha.ne' basis ord pos
  let x := a⁻¹ • b
  have eq : release r b = (wind r).pair (Band.combine (row_band a) x) := by
    simpa only [smul_inv_smul₀ ha.ne'] using! release_smul r a (a⁻¹ • b)
  rw [eq] at live zero roots ⊢
  have clear : x = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero det
    rw [mulVec_zero]
    funext i
    cases i using Fin.cases with
    | zero =>
      rw [table_zero]
      rwa [Band.amplitude_combine _ _ _ basis live] at zero
    | succ i =>
      have h : sineMode.center ((wind r).pair (Band.combine (row_band a) x)) (d i) = 0 := by
        rw [SlowMode.center,roots,mul_zero]
      rw [table_date]
      rwa [Band.center_combine _ _ _ basis live (pos i).le] at h
  refine ⟨?_,fun t ht => ?_⟩
  · simpa only [x,smul_inv_smul₀ ha.ne',smul_zero] using congrArg (a • ·) clear
  rw [Band.signal_combine _ _ _ basis live ht]
  simp [clear]

/-- With only the first n odd modes, a zero limiting amplitude rules
out n nonzero readings with alternating signs, at any positive dates. -/
theorem too_few {d : Fin (m+1) → ℝ} (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < allowance B)
    (ord : StrictMono d) (pos : ∀ i, 0 < d i)
    (live : 0 < observable (release r b)) (zero : sineMode.amplitude (release r b) = 0)
    (first : sineMode.signal (release r b) (d 0) ≠ 0)
    (turn : ∀ i : Fin m, sineMode.signal (release r b) (d i.castSucc) *
      sineMode.signal (release r b) (d i.succ) < 0) : False := by
  have gap (i : Fin m) : ∃ s ∈ Ioo (d i.castSucc) (d i.succ),
      sineMode.signal (release r b) s = 0 := by
    have st := (ord (Fin.castSucc_lt_succ (i := i))).le
    have cont := (sineMode.signal_cont
      ((exactWeight _).global_of_pos live (d i.succ) (pos _).le)).mono
        (Icc_subset_Icc (pos i.castSucc).le le_rfl)
    rcases mul_neg_iff.mp (turn i) with ⟨up,down⟩ | ⟨down,up⟩
    · exact intermediate_value_Ioo' st cont ⟨down,up⟩
    exact intermediate_value_Ioo st cont ⟨down,up⟩
  choose s mid hit using gap
  have strict : StrictMono s := by
    intro i k ik
    exact (mid i).2.trans_le ((ord.monotone (Fin.succ_le_castSucc_iff.mpr ik)).trans (mid k).1.le)
  have clear := release_zero hr small cheap strict (fun i => (pos _).trans (mid i).1) live zero hit
  exact first (clear.2 _ (pos 0).le)

end
end APulso.Slice.Late
