import APulso.CellTrack
import APulso.Mesh

/-! Error through the whole schedule. When a cell straddles a
prescribed jump we keep the same left endpoint for both pieces. -/

namespace APulso.Mesh
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set
noncomputable section

variable {v u P : ℝ → State} {f : ℝ → Coeffs} {h t U H F M τ : ℝ}

theorem track_to (p : Mesh h t) (hv : Arc v f 0 U) (data : Input f P H F)
    (mass : ∀ x ∈ Icc 0 U, wiener (v x).val ≤ M) (hi : t ≤ U) (ht : t ≤ H) :
    Tracks (p.events P) (v 0) (v t) (arcWeight v 0 t) (meshError H F M h t) := by
  induction p with
  | start => simpa only [events,arcWeight_self,meshError,mul_zero] using Tracks.nil (v 0)
  | @step s t p le width ih =>
    have first := ih (le.trans hi) (le.trans ht)
    have last := hv.track_cell data mass p.nonneg p.nonneg le hi ht width
    rw [events, ← hv.weight_mul le_rfl p.nonneg le hi, ← meshError_join H F M h s t]
    exact first.append last

theorem track (p : Mesh h t) (hv : Arc v f 0 H) (data : Input f P H F)
    (mass : ∀ x ∈ Icc 0 H, wiener (v x).val ≤ M) (hi : t ≤ H) :
    Tracks (p.events P) (v 0) (v t) (arcWeight v 0 t) (meshError H F M h t) :=
  p.track_to hv data mass hi hi

end
end APulso.Mesh
