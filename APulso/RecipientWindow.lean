import APulso.BalancedRecipient

/-! A common comparison time for growth and help. The initial readings
may be negative. The bounds on the drives must hold until the test. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Set
open scoped InnerProductSpace
noncomputable section

def heatTime (l T : ℝ) := (Real.exp (l*T) - 1) / l

theorem damped_lower {f F : ℝ → ℝ} {T l m : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (cont : ContinuousOn f (Icc 0 T))
    (law : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (F s - l * f s) (Ici s) s)
    (bound : ∀ s ∈ Ico 0 T, m ≤ F s) :
    f 0 + m * heatTime l T ≤ Real.exp (l*T) * f T := by
  let E := fun t : ℝ => Real.exp (l*t)
  have c : Continuous E := by unfold E; fun_prop
  have d (s : ℝ) : HasDerivWithinAt E (E s * l) (Ici s) s := by
    simpa only [E,mul_one] using (((hasDerivAt_id' s).const_mul l).exp.hasDerivWithinAt
      (s := Ici s))
  have fall := SlowMode.decrease (f := fun s => m * heatTime l s - E s * f s)
    (d := fun s => E s * (m - F s)) hT
    ((continuousOn_const.mul ((c.continuousOn.sub continuousOn_const).div_const l)).sub
      (c.continuousOn.mul cont))
    (by
      intro s hs
      apply ((((d s).sub_const 1).div_const l).const_mul m |>.sub
        ((d s).mul (law s hs))).congr_deriv
      field_simp
      ring)
    (fun s hs => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (bound s hs)))
  simp only [E,heatTime,mul_zero,Real.exp_zero,sub_self,zero_div,one_mul] at fall
  unfold heatTime
  linarith only [fall]

variable {a : State} {T : ℝ} {q k : Lattice}

theorem coefficient_cont (live : T ∈ (flowPrefix a).attained) (q : Lattice) :
    ContinuousOn (fun s => (PeriodicIVP.flow.value a s).val q) (Icc 0 T) := by
  let read := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 q).comp PeriodicL2.unweight
  apply (read.continuous.comp_continuousOn (Arc.of_coast live).regular).congr
  exact fun s _ => (PeriodicL2.unweight_modes (PeriodicIVP.flow.value a s).property.1.1
    (fun _ => rfl) q).symm

theorem gain_cont (live : T ∈ (flowPrefix a).attained) (q : Lattice) :
    ContinuousOn (fun s => gain (PeriodicIVP.flow.value a s) q) (Icc 0 T) := by
  have i := Trip.retained_cont (fun _ => True) a q live
  have c := coefficient_cont live q
  simp only [retained_all] at i
  exact (Complex.continuous_re.comp_continuousOn (c.inner (𝕜 := ℂ) i)).sub
    (continuousOn_const.mul (c.norm.pow 2))

theorem help_cont (live : T ∈ (flowPrefix a).attained) (off : q ∉ (Rows.pair k).keys) :
    ContinuousOn (fun s => let u := PeriodicIVP.flow.value a s; effect u k u.val q) (Icc 0 T) := by
  have i := Trip.retained_cont (fun _ => True) a q live
  have j := Trip.retained_cont (fun p => p ∉ (Rows.pair k).keys) a q live
  simp only [retained_all] at i
  simp only [retained_outside] at j
  simp only [effect_eq_removed _ off]
  exact Complex.continuous_re.comp_continuousOn ((coefficient_cont live q).inner (𝕜 := ℂ) (i.sub j))

theorem direct_in_window (live : T ∈ (flowPrefix a).attained)
    (hq : q ≠ 0) (off : q ∉ (Rows.pair k).keys)
    (gives : rowWork (PeriodicIVP.flow.value a T) k < 0) {m n : ℝ}
    (bound : ∀ s ∈ Ico 0 T, let u := PeriodicIVP.flow.value a s
      m ≤ gainDrive u q ∧ n ≤ helpDrive u k q)
    (growth : 0 < gain a q + m * heatTime (length q ^ 2) T)
    (help : 0 < effect a k a.val q + n * heatTime (length q ^ 2) T) :
    let u := PeriodicIVP.flow.value a T
    0 < gain u q ∧ rowWork u k < 0 ∧ 0 < effect u k u.val q := by
  have lt := sq_pos_of_pos (zero_lt_one.trans_le (frequency_gap hq))
  have l (s : ℝ) (hs : s ∈ Ico 0 T) : s ∈ (flowPrefix a).attained :=
    ⟨hs.1,fun _ h => hs.2.trans (live.2 _ h)⟩
  have g := damped_lower (F := fun s => gainDrive (PeriodicIVP.flow.value a s) q)
    live.1 lt (gain_cont live q) (fun s hs => gain_deriv (l s hs) q) (fun s hs => (bound s hs).1)
  have e := damped_lower (F := fun s => helpDrive (PeriodicIVP.flow.value a s) k q)
    live.1 lt (help_cont live off) (fun s hs => help_deriv (l s hs) off) (fun s hs => (bound s hs).2)
  rw [PeriodicIVP.flow.initial] at g e
  exact ⟨pos_of_mul_pos_right (growth.trans_le g) (Real.exp_pos _).le,gives,
    pos_of_mul_pos_right (help.trans_le e) (Real.exp_pos _).le⟩

end
end APulso.Brocot
