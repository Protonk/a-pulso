import APulso.RelayAcceleration
import APulso.RelayFamily
import APulso.OpeningSign

/-! The common kick changes an ordered comparison at second order
exactly when the new horizontal coefficient acquires a real part
at first order. Otherwise symmetry keeps the comparison unchanged. -/

namespace APulso.Crosswind.Relay
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex Set Filter
open scoped Topology
noncomputable section
variable (α b : ℂ)

def difference (b : ℂ) (r s t : ℝ) :=
  (marked (launch (1+r*I) b) t - marked (launch (1+s*I) b) t) -
    (marked (launch (r*I) b) t - marked (launch (s*I) b) t)

def slope (b : ℂ) (r s t : ℝ) :=
  (markedRate (launch (1+r*I) b) t - markedRate (launch (1+s*I) b) t) -
    (markedRate (launch (r*I) b) t - markedRate (launch (s*I) b) t)

theorem created :
    (PeriodicIVP.flow.value (launch α b) 0).val mode.k = 0 ∧
    HasDerivWithinAt (fun t => (PeriodicIVP.flow.value (launch α b) t).val mode.k 1)
      (-4*I*b) (Ici 0) 0 := by
  constructor
  · rw [PeriodicIVP.flow.initial,vacant]
  · simpa only [PeriodicIVP.flow.initial,← born α b,rate] using
      Trip.coordinate_right (launch α b) mode.k 1 le_rfl (PeriodicIVP.flow.positive (launch α b))

variable (r s : ℝ)

theorem work (t : ℝ) (ht : 0 ≤ t) :
    difference b r s t =
      ((family b).incomingWork (1+r*I) t - (family b).incomingWork (1+s*I) t) -
      ((family b).incomingWork (r*I) t - (family b).incomingWork (s*I) t) := by
  rw [(family b).part _ ht,(family b).part (1+s*I) ht,(family b).part (r*I) ht,
    (family b).part (s*I) ht,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  rfl

theorem continuous : ContinuousOn (difference b r s) (Ici 0) := by
  have cont (x : ℂ) : ContinuousOn (marked (launch x b)) (Ici 0) :=
    marked_cont _ (fun _ h => ((family b).live x h).2)
  exact ((cont (1+r*I)).sub (cont (1+s*I))).sub ((cont (r*I)).sub (cont (s*I)))

theorem start : difference b r s 0 = 0 := by simp [difference,initial_value]

theorem right (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (difference b r s) (slope b r s t) (Ici t) t := by
  have h (x : ℂ) := marked_right (launch x b) ht ((family b).live x ht).2
  exact ((h (1+r*I)).sub (h (1+s*I))).sub ((h (r*I)).sub (h (s*I)))

theorem flat : slope b r s 0 = 0 := by
  simp [slope,initial_rate,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem second :
    HasDerivWithinAt (slope b r s) (-8*b.im*(r-s)) (Ici 0) 0 := by
  apply (((initial_second (1+r*I) b).sub (initial_second (1+s*I) b)).sub
    ((initial_second (r*I) b).sub (initial_second (s*I) b))).congr_deriv
  simp only [Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two,Complex.mul_re,Complex.mul_im]
  ring

theorem second_from_row :
    HasDerivWithinAt (slope b r s) (-2*(rate α b mode.k 1).re*(r-s)) (Ici 0) 0 := by
  apply (second b r s).congr_deriv
  have generated : (rate α b mode.k 1).re = 4 * b.im := by
    rw [born]
    norm_num [Complex.mul_re,Complex.mul_im]
  rw [generated]
  ring

theorem separates (hb : b.im ≠ 0) (hrs : r ≠ s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < -8*b.im*(r-s) * difference b r s t :=
  opening_sign (continuous b r s) (right b r s) (start b r s) (flat b r s) (second b r s)
    (mul_ne_zero (mul_ne_zero (by norm_num) hb) (sub_ne_zero.mpr hrs))

theorem hidden (hb : b.im = 0) {t : ℝ} (ht : 0 ≤ t) : difference b r s t = 0 := by
  rw [difference,split b r hb ht,split b s hb ht,add_sub_add_left_eq_sub,sub_self]

theorem private_iff (hrs : r ≠ s) :
    (∀ t : ℝ, 0 ≤ t → difference b r s t = 0) ↔ b.im = 0 := by
  refine ⟨fun quiet => by_contra fun hb => ?_,fun hb t ht => hidden b r s hb ht⟩
  obtain ⟨t,ht,pos⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (separates b r s hb hrs)).exists
  simp [quiet t (le_of_lt ht)] at pos

end
end APulso.Crosswind.Relay
