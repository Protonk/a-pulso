import APulso.RelayBalanceRates

/-! The rate of the horizontal wave and the rate at which the common
kick changes a comparison can be prescribed independently. -/

namespace APulso.Crosswind
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open APulso.Interference APulso.Interference.Cosine Complex Set
noncomputable section

/-- The same difference can be measured with two orthogonal inputs. -/
theorem Family.diagonals (F : Family) (u v : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    F.effect (u+v) t - F.effect (u-v) t =
      2 * ((F.effect (u+v) t - F.effect u t) - (F.effect v t - F.effect 0 t)) := by
  have sub (k) : F.run (u-v) t k 2 = F.run u t k 2 - F.run v t k 2 := by
    rw [eq_sub_iff_add_eq,← F.z_add _ _ ht,sub_add_cancel]
  have z (k) : F.run 0 t k 2 = 0 := (F.base ht).flat k
  simp only [F.formula _ ht,F.z_add _ _ ht,sub,z,star_add,star_sub,star_zero,
    mul_add,mul_sub,add_mul,sub_mul,Complex.add_re,Complex.sub_re,mul_zero,zero_re]
  ring

namespace Balance
variable (b c m : ℝ) (α : ℂ)

def signal (b : ℝ) (t : ℝ) :=
  ((PeriodicIVP.flow.value (base b) t).val mode.k 1).re

theorem signal_eq {t : ℝ} (ht : 0 ≤ t) :
    ((PeriodicIVP.flow.value (launch b c m α) t).val mode.k 1).re = signal b t :=
  congrArg Complex.re (sub_eq_zero.mp ((common b c m α ht).second mode.k))

theorem signal_start : signal b 0 = 1 := by
  rw [signal,PeriodicIVP.flow.initial,← zero b 0 0,(initial b 0 0 0).2.2.2,one_re]

theorem signal_rate : HasDerivWithinAt (signal b) (4*(b-1)) (Ici 0) 0 := by
  have h := Trip.coordinate_right (base b) mode.k 1 le_rfl (PeriodicIVP.flow.positive _)
  have r := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 h
  rw [PeriodicIVP.flow.initial,← zero b 0 0] at r
  unfold signal
  rw [← zero b 0 0]
  apply r.congr_deriv
  change (rate b 0 0 0 mode.k 1).re = _
  rw [wave]
  norm_num [Complex.mul_re]

theorem reading :
    marked (launch b c m α) 0 = c * α.re * α.im := by
  obtain ⟨q,p,h,_⟩ := initial b c m α
  simp [marked,PeriodicIVP.flow.initial,q,p,h,Complex.mul_re,Complex.mul_im]
  ring

theorem reading_rate :
    HasDerivWithinAt (marked (launch b c m α))
      (-(α.re^2) + (b*c + c^2 - 1)*α.im^2 + (m-2-c*(3+b))*α.re*α.im) (Ici 0) 0 := by
  obtain ⟨q,p,h,_⟩ := initial b c m α
  apply (marked_right _ le_rfl (PeriodicIVP.flow.positive _)).congr_deriv
  simp only [markedRate,PeriodicIVP.flow.initial,q,p,h]
  have e := recipient b c m α
  have f := neighbour b c m α
  have g := wind b c m α
  unfold rate at e f g
  rw [e,f,g]
  simp [Complex.mul_re,Complex.mul_im]
  ring

def difference (b c m : ℝ) (t : ℝ) :=
  (marked (launch b c m (1+I)) t - marked (launch b c m 1) t) -
  (marked (launch b c m I) t - marked (launch b c m 0) t)

theorem work {t : ℝ} (ht : 0 ≤ t) :
    let W := (family b c m).incomingWork
    (W (1+I) t - W 1 t) - (W I t - W 0 t) = difference b c m t := by
  let F := family b c m
  change (F.incomingWork (1+I) t - F.incomingWork 1 t) -
    (F.incomingWork I t - F.incomingWork 0 t) = _
  rw [F.part 0 ht,F.part (1+I) ht,F.part 1 ht,F.part I ht,
    add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  rfl

theorem orientations {t : ℝ} (ht : 0 ≤ t) :
    marked (launch b c m (1+I)) t - marked (launch b c m (1-I)) t =
      2 * difference b c m t :=
  (family b c m).diagonals 1 I ht

theorem start : difference b c m 0 = c := by simp [difference,reading]

theorem first :
    HasDerivWithinAt (difference b c m) (m-2-c*(3+b)) (Ici 0) 0 := by
  have d := reading_rate b c m
  apply (((d (1+I)).sub (d 1)).sub ((d I).sub (d 0))).congr_deriv
  simp
  ring

/-- Choose the rates even after prescribing the current comparison.
The same b and thus the same planar history works for every v. -/
theorem prescribe (u : ℝ) :
    ∃ B : ℝ, signal B 0 = 1 ∧ HasDerivWithinAt (signal B) u (Ici 0) 0 ∧
      ∀ c v : ℝ, ∃ M : ℝ, difference B c M 0 = c ∧
        HasDerivWithinAt (difference B c M) v (Ici 0) 0 := by
  refine ⟨1+u/4,signal_start _,(signal_rate _).congr_deriv (by ring),?_⟩
  intro C v
  exact ⟨v+2+C*(3+(1+u/4)),start _ _ _,(first _ _ _).congr_deriv (by ring)⟩

end Balance
end
end APulso.Crosswind
