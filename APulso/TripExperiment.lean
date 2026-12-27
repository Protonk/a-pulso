import APulso.TripReturn
import APulso.TripBounds

/-! The return from the odd rows already acts in the direction of
the kick while the original wave is still below its initial size. -/

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set Filter Real
open scoped Topology
noncomputable section

theorem reached (A ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ (flowPrefix (initial A ε)).attained ∧ 0 < observable (live A ε t) := by
  have hp := initial_planar A ε
  have d := attained hp ht
  exact ⟨d,(observable_pos_iff_global _).mpr (hp.coast d t ⟨ht,le_rfl⟩).global⟩

theorem opening (A ε : ℝ) :
    HasDerivWithinAt (fun t => a (live A ε t).val) (-ε) (Ici 0) 0 ∧
    HasDerivWithinAt (fun t => b (live A ε t).val) (3/2*A*ε) (Ici 0) 0 := by
  obtain ⟨da, db⟩ := rates A ε (t := 0) le_rfl (PeriodicIVP.flow.positive _)
  have init : stateDifference (initial A ε) (Wave.cosine shear A) = Wave.cosine kick ε :=
    Subtype.ext (add_sub_cancel_left _ _)
  have zero : c (initial A ε).val = 0 := by
    norm_num [c, initial, addKick, Wave.cosine, Wave.harmonic, Wave.rows,
      shear,kick,Prod.ext_iff]
  simp only [PeriodicIVP.flow.initial,a_initial,b_initial,mul_zero,exp_zero,mul_one,
    init,Wave.cosine_bilinear,zero] at da db
  constructor
  · apply da.congr_deriv
    simp [a]
  · apply db.congr_deriv
    simp [b]
    ring

theorem recorded_rates (ε t : ℝ) :
    HasDerivAt (fun s => ε * exp (-s)) (-ε * exp (-t)) t ∧
    HasDerivAt (fun s => -ε * exp (-s)) (ε * exp (-t)) t := by
  constructor
  · apply ((hasDerivAt_id' t).neg.exp.const_mul ε).congr_deriv
    simp only [Pi.neg_apply]
    ring
  · apply ((hasDerivAt_id' t).neg.exp.const_mul (-ε)).congr_deriv
    simp only [Pi.neg_apply]
    ring

private theorem above {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivWithinAt f d (Ici 0) 0)
    (hd : 0 < d) : ∀ᶠ t in 𝓝[>] (0:ℝ), f 0 < f t := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    (hf.mono Ioi_subset_Ici_self)
  filter_upwards [self_mem_nhdsWithin,h.eventually (lt_mem_nhds hd)] with t
    (ht : 0 < t) (e : 0 < slope f 0 t)
  rw [slope_def_field,sub_zero] at e
  rw [lt_div_iff₀ ht,zero_mul] at e
  exact sub_pos.mp e

theorem early_return {A ε : ℝ} (hA : A ≠ 0) (he : ε ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < ε * returning A ε t ∧ |a (live A ε t).val| < |ε| := by
  have r := above ((returning_rate A ε).const_mul ε)
    (by rw [← mul_assoc, mul_comm ε, mul_assoc, ← sq]; positivity)
  have q := above ((opening A ε).1.const_mul (-ε)) (by rw [neg_mul_neg,← sq]; exact sq_pos_of_ne_zero he)
  filter_upwards [r,q,self_mem_nhdsWithin] with t hr hq (ht : 0 < t)
  rw [returning_zero,mul_zero] at hr
  refine ⟨hr,?_⟩
  have ini : a (live A ε 0).val = ε := by rw [live,PeriodicIVP.flow.initial,a_initial]
  rw [ini] at hq
  apply lt_of_mul_lt_mul_left _ (abs_nonneg ε)
  rw [← abs_mul,abs_of_pos (signed A he ht.le),← abs_mul,abs_of_pos (by nlinarith [sq_pos_of_ne_zero he])]
  linarith

/-- The whole playback field. Its even part solves the receiving
equation with the odd part prescribed from the unedited coast. -/
def recorded (A ε t : ℝ) : State :=
  addKick (PeriodicIVP.flow.value (Wave.cosine shear A) t)
    (PeriodicIVP.flow.value (Wave.cosine kick ε) t)

theorem recorded_parts (A ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    E (recorded A ε t).val = (PeriodicIVP.flow.value (Wave.cosine kick ε) t).val ∧
    O (recorded A ε t).val = (PeriodicIVP.flow.value (Wave.cosine shear A) t).val := by
  rw [recorded,(shear_coast A ht).2,((kick_heat ε).coast ht).2.1]
  exact ⟨E_initial _ _,O_initial _ _⟩

theorem receiving_equation (A ε : ℝ) {t : ℝ} (ht : 0 ≤ t) (k : Lattice) :
    let e := E (recorded A ε t).val
    let o := O (recorded A ε t).val
    HasDerivWithinAt (fun s => E (recorded A ε s).val k)
      (PeriodicStability.laplacian e k + bilinear e e k + bilinear o o k) (Ici t) t := by
  dsimp only
  rw [(recorded_parts A ε ht).1,(recorded_parts A ε ht).2,
    (playback A ε ht).1,Pi.zero_apply,add_zero]
  have d := OpeningWeight.coefficient_right PeriodicIVP.flow (Wave.cosine kick ε) k
    ht (playback A ε ht).2.1.2
  rw [vectorField,one_smul] at d
  apply d.congr_of_eventuallyEq _ (congrFun (recorded_parts A ε ht).1 k)
  filter_upwards [self_mem_nhdsWithin] with r (hr : t ≤ r)
  exact congrFun (recorded_parts A ε (ht.trans hr)).1 k

theorem live_vs_recorded {A ε t : ℝ} (hA : A ≠ 0) (he : ε ≠ 0) (ht : 0 < t) :
    let e := E (live A ε t).val
    0 < ε * a e ∧ |a (E (recorded A ε t).val)| < |a e| := by
  rw [(recorded_parts A ε ht.le).1]
  exact outlasts hA he ht

/-- Pressure projection gives the same signed y component to both
of the new rows. -/
theorem outgoing_rate (A ε : ℝ) :
    ∀ k ∈ ({upper.k,lower.k} : Finset Lattice),
      HasDerivWithinAt (fun t => O (live A ε t).val k 1)
        (3 * Complex.I * A * ε / 20) (Ici 0) 0 := by
  intro k hk
  have d := OpeningWeight.coefficient_right PeriodicIVP.flow (initial A ε) k le_rfl
    (PeriodicIVP.flow.positive _)
  rw [PeriodicIVP.flow.initial] at d
  have isOdd : k.2.1 % 4 = 2 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> decide
  simp only [O, isOdd, if_true, live]
  let read := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 1
  apply (read.hasFDerivAt.comp_hasDerivWithinAt 0 d).congr_deriv
  exact outgoing A ε hk

end
end APulso.Trip
