import APulso.VerticalScale
import APulso.BandCoast

/-! An unforced shear coasts by heat. Every vertical addition above
that shear is global, independently of its amplitude. -/

namespace APulso.Slice.Band
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure
noncomputable section

variable {f g : ℤ → ℂ}

theorem shear_global (hf : Band f) : 0 < observable (shear hf) :=
  observable_pos_of_arcs _ (fun H _ => ⟨drift hf,hf.drift_zero,hf.coast H⟩)

theorem pair_global (hf : Band f) (hg : Band g) : 0 < observable (pair hf hg) := by
  have plane : Planar (shear hf).val := by
    rw [← hf.drift_zero]
    exact ⟨drift_plane hf 0,drift_flat hf 0⟩
  apply observable_pos_of_planar plane hf.shear_global
  simpa only [drift_zero] using gap hf hg

end
end APulso.Slice.Band
