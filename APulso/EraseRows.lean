import APulso.EraseMoment

/-! Close the two innermost rows. The velocity of the original wave
has a residual proportional to a single scalar after each pulse. -/

namespace APulso.Erase
open Set Real MeasureTheory
noncomputable section

def p (t : ℝ) := exp (-t)

theorem dp (t : ℝ) : HasDerivAt p (-p t) t := by
  unfold p
  simpa using (hasDerivAt_id' t).neg.exp

@[fun_prop] theorem cp : Continuous p :=
  continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt

theorem pp (t : ℝ) : 0 < p t := exp_pos _

theorem square (t : ℝ) : exp (-2*t) = p t ^ 2 := by
  rw [show -2*t = -t + -t by ring,exp_add,p,sq]

def coeff : ℕ → ℝ
  | 0 => 2
  | n+1 => coeff n * (2/((n+1:ℝ)*(n+2)))

theorem coeff_pos (m : ℕ) : 0 < coeff m := by
  induction m with
  | zero => norm_num [coeff]
  | succ m ih => rw [coeff]; positivity

theorem coeff_cap (m : ℕ) : coeff m ≤ 4 * (1/2:ℝ)^m := by
  induction m with
  | zero => norm_num [coeff]
  | succ m ih =>
    cases m with
    | zero => norm_num [coeff]
    | succ m =>
      rw [coeff,pow_succ,← mul_assoc]
      apply mul_le_mul ih _ (by positivity) (by positivity)
      field_simp
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) m]

def y (d t : ℝ) := U d 0 1 t + 2 * (exp (-2*t) * U d 1 0 t)

def dy (d t : ℝ) := U d 0 2 t +
  2 * (exp (-2*t) * U d 1 1 t - 2 * (exp (-2*t)*U d 1 0 t))

def R (d : ℝ) : ℕ → ℝ → ℝ
  | 0, t => p t * y d t
  | m+1, t => coeff m * exp (-((m:ℝ)+2)*t) * U d m 0 t

def flux (d t : ℝ) := 8 * (exp (-2*t)*U d 0 0 t)
def residual (d t : ℝ) := ∫ b in 0..t, flux d b
def remnant (d : ℝ) := 8 * moment d 2 (U d 0 0)

def wave (d t : ℝ) := 2 * p t * (y d t + residual d t)
def drive (d t : ℝ) := 2 * p t * (dy d t + flux d t)

variable {d t : ℝ}

theorem pulse (hd : 0 ≤ d) (m : ℕ) : Pulse (U d m) d := (valid hd).solved.pulse m

theorem y_der (hd : 0 ≤ d) (t : ℝ) : HasDerivAt (y d) (dy d t) t := by
  have de := ((hasDerivAt_id' t).const_mul (-2)).exp
  apply (((pulse hd 0).der 1 t).add ((de.mul ((pulse hd 1).der 0 t)).const_mul 2)).congr_deriv
  unfold dy
  ring

theorem flux_cont (hd : 0 ≤ d) : Continuous (flux d) := by
  have c := (pulse hd 0).cont 0
  unfold flux
  fun_prop

theorem wave_der (hd : 0 ≤ d) (t : ℝ) :
    HasDerivAt (wave d) (drive d t - wave d t) t := by
  have cf := flux_cont hd
  have db : HasDerivAt (residual d) (flux d t) t :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  apply (((dp t).const_mul 2).mul ((y_der hd t).add db)).congr_deriv
  unfold drive wave
  rw [Pi.add_apply]
  ring

theorem drive_cont (hd : 0 ≤ d) : Continuous (drive d) := by
  have c := flux_cont hd
  have c₀ := (pulse hd 0).cont 2
  have c₁ := (pulse hd 1).cont 1
  have c₂ := (pulse hd 1).cont 0
  unfold drive dy
  fun_prop

theorem off (hd : 0 ≤ d) (ht : t ∉ Ioo d (d+1)) (j : ℕ) : R d j t = 0 := by
  cases j <;> simp [R,y,(pulse hd _).off _ _ ht]

theorem drive_off (hd : 0 ≤ d) (ht : t ∉ Ioo d (d+1)) : drive d t = 0 := by
  simp [drive,dy,flux,(pulse hd _).off _ _ ht]

theorem wave_early (hd : 0 ≤ d) (ht : 0 ≤ t) (le : t ≤ d) : wave d t = 0 := by
  have empty : residual d t = 0 := by
    unfold residual
    rw [intervalIntegral.integral_congr (g := fun _ => 0),intervalIntegral.integral_zero]
    rw [uIcc_of_le ht]
    intro x hx
    simp [flux,(pulse hd 0).off _ x (fun h => h.1.not_ge (hx.2.trans le))]
  simp [wave,empty,y,(pulse hd _).off _ t (fun h => h.1.not_ge le)]

theorem wave_late (hd : 0 ≤ d) (ht : d+1 ≤ t) : wave d t = 2 * p t * remnant d := by
  have after : (∫ b in d+1..t, flux d b) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0),intervalIntegral.integral_zero]
    rw [uIcc_of_le ht]
    intro x hx
    simp [flux,(pulse hd 0).off _ x (fun h => h.2.not_ge hx.1)]
  have before : (∫ b in 0..d, flux d b) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0),intervalIntegral.integral_zero]
    rw [uIcc_of_le hd]
    intro x hx
    simp [flux,(pulse hd 0).off _ x (fun h => h.1.not_ge hx.2)]
  have i := (flux_cont hd).intervalIntegrable (μ := volume)
  rw [wave,residual,← intervalIntegral.integral_add_adjacent_intervals (i 0 d) (i d t),
    ← intervalIntegral.integral_add_adjacent_intervals (i d (d+1)) (i (d+1) t),before,after]
  simp [y,(pulse hd _).off _ t (fun h => h.2.not_ge ht),flux,remnant,moment,
    intervalIntegral.integral_const_mul]

theorem remnant_pos (hd : 0 ≤ d) : 0 < remnant d := by
  have h := lower hd 0 (show (0:ℝ) ≤ 2 by norm_num)
  exact mul_pos (by norm_num) (lt_of_lt_of_le (mul_pos (exp_pos _) (mass_pos _)) h)

theorem remnant_cap (hd : 0 ≤ d) : remnant d ≤ 8 * bound 0 * p d ^ 2 := by
  have h := upper hd 0 (show (0:ℝ) ≤ 2 by norm_num)
  rw [square] at h
  unfold remnant
  nlinarith


theorem zero_law (hd : 0 ≤ d) (t : ℝ) : HasDerivAt (R d 0)
    (-R d 0 t - 4 * p t * R d 1 t + drive d t / 2) t := by
  apply ((dp t).mul (y_der hd t)).congr_deriv
  norm_num [R,coeff,drive,flux]
  ring

private theorem tail_der (hd : 0 ≤ d) (t : ℝ) (m : ℕ) :
    HasDerivAt (R d (m+1))
      (-(m+2:ℝ)*R d (m+1) t + coeff m * exp (-((m:ℝ)+2)*t) * U d m 1 t) t := by
  have e := ((hasDerivAt_id' t).const_mul (-((m:ℝ)+2))).exp
  apply ((e.const_mul (coeff m)).mul ((pulse hd m).der 0 t)).congr_deriv
  rw [R]
  ring

theorem row_law (hd : 0 ≤ d) (t : ℝ) (m : ℕ) : HasDerivAt (R d (m+1))
    (-(1+(m+1:ℝ)^2)*R d (m+1) t + 2*p t*(R d m t - R d (m+2) t)) t := by
  apply (tail_der hd t m).congr_deriv
  cases m with
  | zero =>
    norm_num [R,coeff,y,p,show (-3:ℝ)*t = -t + -2*t by ring,
      show (-2:ℝ)*t = -t + -t by ring, exp_add]
    ring
  | succ m =>
    have recu : U d m 0 t = U d (m+1) 0 t + alpha m * U d (m+1) 1 t +
        kappa m * (exp (-2*t) * U d (m+2) 0 t) := (valid hd).recursion m t
    simp only [R,coeff,recu,alpha,kappa,Nat.cast_succ, p]
    rw [show -((m:ℝ)+1+2)*t = -t + -((m:ℝ)+2)*t by ring,
        show -((m:ℝ)+1+1+2)*t = -2*t + -((m:ℝ)+2)*t by ring,exp_add,exp_add]
    rw [show (m:ℝ)+1+1 = m+2 by ring,show (m:ℝ)+1+2 = m+3 by ring]
    field_simp
    ring

end
end APulso.Erase
