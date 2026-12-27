import APulso.TripRead
import APulso.Heat

/-! Play back the entire shear. Its self-interaction vanishes, so
the receiving wave then coasts by itself. -/

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set Filter Real
open scoped Topology
noncomputable section

theorem shear_heat (A : ℝ) :
    HeatLine 2 (Wave.cosine shear A) (fun x => Wave.cosine shear (x*A)) (|A|/2) := by
  refine ⟨by norm_num, fun x => ?_, fun x => ?_, ?_⟩
  · rw [Wave.cosine_scaled shear (x*A), Wave.cosine_scaled shear A, mul_smul]
  · rw [Wave.cosine_eigen, shear_length]
  · rw [Wave.cosine_wiener, shear_norm]
    ring

theorem shear_coast (A : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ (flowPrefix (Wave.cosine shear A)).attained ∧
    PeriodicIVP.flow.value (Wave.cosine shear A) t = Wave.cosine shear (A * exp (-4*t)) := by
  obtain ⟨live,e,_⟩ := (shear_heat A).coast ht
  refine ⟨live,e.trans ?_⟩
  rw [HeatLine.decay, mul_comm _ A]
  norm_num

theorem kick_heat (ε : ℝ) :
    HeatLine 1 (Wave.cosine kick ε) (fun x => Wave.cosine kick (x*ε)) |ε| := by
  refine ⟨zero_lt_one, fun x => ?_, fun x => ?_, ?_⟩
  · rw [Wave.cosine_scaled kick (x*ε), Wave.cosine_scaled kick ε, mul_smul]
  · rw [Wave.cosine_eigen, kick_length]
  · rw [Wave.cosine_wiener, kick_norm, mul_one, one_mul]

theorem playback (A ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let U := PeriodicIVP.flow.value (Wave.cosine shear A) t
    let Y := PeriodicIVP.flow.value (Wave.cosine kick ε) t
    bilinear U.val U.val = 0 ∧
      t ∈ (flowPrefix (Wave.cosine kick ε)).attained ∧ a Y.val = ε * exp (-t) := by
  obtain ⟨live,eq,_⟩ := (kick_heat ε).coast ht
  dsimp only
  rw [(shear_coast A ht).2,Wave.cosine_bilinear,eq]
  refine ⟨rfl,live,?_⟩
  have read (r : ℝ) : a (Wave.cosine kick r).val = r := by
    simp only [a, Wave.cosine, Wave.harmonic, Wave.rows_pos]
    simp [kick]
    ring
  rw [read, HeatLine.decay]
  simp [mul_comm]

end
end APulso.Trip
