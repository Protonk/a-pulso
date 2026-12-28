import APulso.CrosswindComparison

/-! The change in our measured comparison is exactly the change
in an ordered term of the Navier–Stokes work balance. -/

namespace APulso.Crosswind
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open APulso.Interference APulso.Brocot
open scoped InnerProductSpace
noncomputable section

def incomingWork (α a : ℂ) (t : ℝ) :=
  orderedWork (PeriodicIVP.flow.value (state α a) t) (V 0) target

theorem part (α a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    incomingWork α a t = incomingWork 0 a t + effect α a t :=
  (family a).part α ht

theorem comparison (a : ℂ) (r s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    disclosure a r s t =
      (incomingWork (1+r*Complex.I) a t - incomingWork (1+s*Complex.I) a t) -
      (incomingWork (r*Complex.I) a t - incomingWork (s*Complex.I) a t) := by
  rw [part _ _ ht,part (1+s*Complex.I) _ ht,part (r*Complex.I) _ ht,part (s*Complex.I) _ ht,
    add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  rfl

end
end APulso.Crosswind
