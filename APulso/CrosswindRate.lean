import APulso.CrosswindGlobal

/-! Read the same ordered contribution in four unforced solutions,
using the transporting coefficient of each live solution. -/

namespace APulso.Crosswind
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open Toromi.Lifetime APulso.Interference APulso.Interference.Cosine Filter Set
open Complex (I)
open scoped Topology
noncomputable section

abbrev run (α a : ℂ) (t : ℝ) := (PeriodicIVP.flow.value (state α a) t).val

def effect (α a : ℂ) (t : ℝ) :=
  (star (run α a t (V 0) 2) * (-I * run α a t (H 1) 0 * run α a t target 2)).re

theorem single_wind (α : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    effect α 0 t = contact ((profile α).coast t) t (-1) := by
  have h := ((profile α).wind ht).components (H 1)
  rw [if_pos (Or.inl rfl)] at h
  have g : Slice.factor 1 1 2 t = -I * (Real.exp (-t) : ℂ) := by
    norm_num [Slice.factor]
    ring
  unfold effect run
  rw [state_zero,contact,g,← h.1]
  rfl

private theorem coord (α a : ℂ) (k : Lattice) (j : Fin 3) :
    HasDerivWithinAt (fun t => run α a t k j) (vectorField 1 (state α a).val k j)
      (Ici 0) 0 := by
  have d := OpeningWeight.coefficient_right PeriodicIVP.flow (state α a) k le_rfl
    (PeriodicIVP.flow.positive _)
  rw [PeriodicIVP.flow.initial] at d
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) j).hasFDerivAt.comp_hasDerivWithinAt 0 d

theorem first_rate (α a : ℂ) :
    HasDerivWithinAt (effect α a)
      (star α * (-I * (-I*α + a*star α))).re (Ici 0) 0 := by
  have d := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt 0 (coord α a (V 0) 2)
  have e := ((coord α a (H 1) 0).const_mul (-I)).mul (coord α a target 2)
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 (d.mul e)).congr_deriv
  simp [run,PeriodicIVP.flow.initial,empty,centre,wind,field]

theorem generated (α a : ℂ) :
    run α a 0 nextRow = 0 ∧
    HasDerivWithinAt (fun t => run α a t nextRow 1) (-6*I*a/5) (Ici 0) 0 := by
  constructor
  · rw [run,PeriodicIVP.flow.initial]
    exact off _ _ _ (by decide)
  · rw [← generated_field α a]
    exact coord α a _ _

/-- With the sine shear, every absolute reading begins to change
under the kick, at the very same rate. -/
theorem sine_change (r : ℝ) :
    HasDerivWithinAt (fun t => effect (1+r*I) (-I) t - effect (r*I) (-I) t)
      (-2) (Ici 0) 0 := by
  apply ((first_rate _ _).sub (first_rate _ _)).congr_deriv
  simp [Complex.mul_re,Complex.mul_im]
  ring

/-- The change in the comparison of labels r and s under the unit kick. -/
def disclosure (a : ℂ) (r s t : ℝ) :=
  (effect (1+r*I) a t - effect (1+s*I) a t) -
    (effect (r*I) a t - effect (s*I) a t)

theorem start (a : ℂ) (r s : ℝ) : disclosure a r s 0 = 0 := by
  simp [disclosure,effect,run,PeriodicIVP.flow.initial,empty]

theorem opening (a : ℂ) (r s : ℝ) :
    HasDerivWithinAt (disclosure a r s) (-2*a.re*(r-s)) (Ici 0) 0 := by
  apply (((first_rate (1+r*I) a).sub (first_rate (1+s*I) a)).sub
    ((first_rate (r*I) a).sub (first_rate (s*I) a))).congr_deriv
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem separates {a : ℂ} (ha : a.re ≠ 0) {r s : ℝ} (hrs : r ≠ s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), disclosure a r s t ≠ 0 := by
  have d := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0:ℝ))).mp
    ((opening a r s).mono Ioi_subset_Ici_self)
  have nz : -2*a.re*(r-s) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) (sub_ne_zero.mpr hrs)
  filter_upwards [d.eventually_ne nz] with t ht
  intro e
  simp [slope_def_module,start,e] at ht

end
end APulso.Crosswind
