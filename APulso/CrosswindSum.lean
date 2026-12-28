import APulso.CrosswindGlobal

/-! Two reflections about the same midpoint turn vertical linearity
over a moving planar velocity into an identity of whole coasts. -/

namespace APulso.Crosswind
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.Lifetime Toromi.SuccessorProcedure
open APulso.Interference APulso.Interference.Cosine
noncomputable section

theorem coast_add (α β a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (PeriodicIVP.flow.value (state (α+β) a) t).val =
    (PeriodicIVP.flow.value (state α a) t).val + (PeriodicIVP.flow.value (state β a) t).val -
    (PeriodicIVP.flow.value (state 0 a) t).val :=
  (family a).coast_add α β ht

end
end APulso.Crosswind
