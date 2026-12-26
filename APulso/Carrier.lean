import APulso.Geometry
import APulso.Heat
import APulso.Arc

/-! The freely decaying horizontal part shared by the two replays. -/

namespace APulso.Nine
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Real
noncomputable section

theorem kick_size (b : ℝ) : minusOne (kick b).val = |b| := by
  rw [kick, Wave.cosine_size, hNorm, hLength, inv_one, one_mul, mul_one]

theorem kick_plane (b : ℝ) (k : Lattice) (hk : k.2.2 ≠ 0) : (kick b).val k = 0 := by
  apply Wave.rows_off
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor <;> intro h <;> subst k <;> exact hk rfl

theorem kick_flat (b : ℝ) (k : Lattice) : (kick b).val k 2 = 0 := by
  simp only [kick, Wave.cosine, Wave.harmonic, Wave.rows]
  split_ifs <;> simp [hMode]

theorem kick_heat (b : ℝ) : HeatLine 1 (kick b) (fun x => kick (x*b)) |b| := by
  refine ⟨zero_lt_one, fun c => ?_, fun c => ?_, ?_⟩
  · rw [kick, kick, Wave.cosine_scaled hMode (c*b), Wave.cosine_scaled hMode b, mul_smul]
  · rw [kick, Wave.cosine_eigen, hLength]
  · rw [kick, Wave.cosine_wiener, hNorm, mul_one, one_mul]

theorem kick_coast (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    PeriodicIVP.flow.value (kick b) t = kick (HeatLine.decay 1 t * b) :=
  ((kick_heat b).coast ht).2.1

theorem kick_G (b : ℝ) : observable (kick b) = exp (-b^2/2) := by
  simpa only [sq_abs] using (kick_heat b).reading

theorem carrier_start (ε s : ℝ) : carrier ε s s = kick ε := by simp [carrier,speed]

theorem carrier_arc (ε s H : ℝ) : Arc (carrier ε s) (fun _ => 0) s H := by
  have eq (t : ℝ) : (carrier ε s t).val = speed ε s t • (kick 1).val :=
    Wave.cosine_scaled _ _
  constructor
  · have h (t : ℝ) : hilbert3 (carrier ε s t) = speed ε s t • hilbert3 (kick 1) := by
      apply lp.ext
      funext k
      change length k ^ 3 • (carrier ε s t).val k =
        speed ε s t • length k ^ 3 • (kick 1).val k
      rw [eq, Pi.smul_apply, smul_comm]
    simp only [h, speed]
    fun_prop
  · intro t _ k
    have d : HasDerivAt (speed ε s) (-speed ε s t) t := by
      unfold speed
      simpa using (((hasDerivAt_id' t).sub_const s).neg.exp.const_mul ε)
    have field : vectorField 1 (carrier ε s t).val = -(carrier ε s t).val := by
      rw [carrier, kick, Wave.cosine_eigen, hLength, one_pow, neg_smul, one_smul]
    rw [field]
    simp only [Pi.zero_apply, add_zero, eq, Pi.smul_apply, Pi.neg_apply]
    simpa only [neg_smul] using (d.smul_const ((kick 1).val k)).hasDerivWithinAt (s := Ici t)

end
end APulso.Nine
