import APulso.RelayArrival
import APulso.RelayBalanceX
import APulso.RelaySurplus

/-! Retain an arbitrary positive fraction of the dissipation in
§1.32.11. Five applications of Young's inequality use half of the
gap left by β. Integrate the actual balance with the factor 1+X. -/

namespace APulso.RelayAbsorb
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

open RelayRoots RelayLate RelaySurplus

private theorem young {δ z q r : ℝ} (hd : 0 < δ) (hz : 0 ≤ z) (hq : 0 ≤ q)
    (h : r^2 ≤ z*q) : r ≤ δ*z + q/δ := by
  have eq : z*q = δ*z * (q/δ) := by field_simp
  rw [eq] at h
  exact (Real.le_sqrt_of_sq_le h).trans (by
    rw [Real.sqrt_mul (by positivity)]
    nlinarith only [Real.sq_sqrt (show 0 ≤ δ*z by positivity),
      Real.sq_sqrt (show 0 ≤ q/δ by positivity),
      sq_nonneg (Real.sqrt (δ*z) - Real.sqrt (q/δ)), show 0 ≤ δ*z + q/δ by positivity])

/-- The fourth power of the omitted H¹ norm enters with a coefficient
of order δ⁻³. The other three coefficients are of order δ⁻¹. -/
def charge (δ M A h w e g : ℝ) :=
  312/δ * h + (A^2/δ)^2/δ * w + M^2/δ * e + 1/δ * g

theorem charge_nn {δ h w e g : ℝ} (hd : 0 < δ) (M A : ℝ)
    (hh : 0 ≤ h) (hw : 0 ≤ w) (he : 0 ≤ e) (hg : 0 ≤ g) :
    0 ≤ charge δ M A h w e g := by
  unfold charge
  positivity

/-- The row bound is asymmetric. One omitted input in a rejected
pair leaves a factor of Y and requires a second use of Young. -/
theorem absorb {β x y z h w e g p F : ℝ} (M A : ℝ) (hb : β < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hh : 0 ≤ h) (hw : 0 ≤ w)
    (he : 0 ≤ e) (hg : 0 ≤ g) (interp : y^2 ≤ x*z)
    (upper : p ≤ F + Real.sqrt h * Real.sqrt 312 * y +
        Real.sqrt z * (M * Real.sqrt e + A * Real.sqrt (w*y)) + Real.sqrt z * Real.sqrt g) :
    2 * (p-z) + (1-β)*z ≤
      2 * (max (F-β*z) 0 / (1+x) + charge ((1-β)/10) M A h (w^2) e g) * (1+x) := by
  let δ := (1-β)/10
  have hd : 0 < δ := div_pos (sub_pos.mpr hb) (by norm_num)
  have i : Real.sqrt h * Real.sqrt 312 * y ≤ δ*z + 312/δ*h*x := by
    refine (young hd hz (by positivity : 0 ≤ 312*h*x) ?_).trans_eq (by ring)
    rw [mul_pow, mul_pow, Real.sq_sqrt hh, Real.sq_sqrt (by norm_num)]
    exact (mul_le_mul_of_nonneg_left interp (by positivity)).trans_eq (by ring)
  have j : Real.sqrt z * (M * Real.sqrt e) ≤ δ*z + M^2/δ*e := by
    refine (young hd hz (by positivity : 0 ≤ M^2*e) ?_).trans_eq (by ring)
    rw [mul_pow, mul_pow, Real.sq_sqrt hz, Real.sq_sqrt he]
  have k : Real.sqrt z * (A * Real.sqrt (w*y)) ≤ δ*z + (A^2/δ*w*y) := by
    refine (young hd hz (by positivity : 0 ≤ A^2*(w*y)) ?_).trans_eq (by ring)
    rw [mul_pow, mul_pow, Real.sq_sqrt hz, Real.sq_sqrt (mul_nonneg hw hy)]
  have l : A^2/δ*w*y ≤ δ*z + (A^2/δ)^2/δ*w^2*x := by
    refine (young hd hz (by positivity : 0 ≤ (A^2/δ*w)^2*x) ?_).trans_eq (by ring)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left interp (sq_nonneg _)).trans_eq (by ring)
  have m : Real.sqrt z * Real.sqrt g ≤ δ*z + 1/δ*g := by
    refine (young hd hz hg ?_).trans_eq (by ring)
    rw [mul_pow, Real.sq_sqrt hz, Real.sq_sqrt hg]
  have n := le_max_left (F-β*z) 0
  rw [mul_assoc 2, add_mul, div_mul_cancel₀ _ (show 1+x ≠ 0 by positivity)]
  change _ ≤ 2 * (_ + charge δ M A h (w^2) e g * _)
  unfold charge
  have gap : 10*δ*z = (1-β)*z := by unfold δ; ring
  linarith only [upper,i,j,k,l,m,n,gap,
    show 0 ≤ 312/δ*h + (A^2/δ)^2/δ*w^2 + M^2/δ*e*x + 1/δ*g*x by positivity]

variable {a : State} {u v g : ℝ → State} {b s t H β : ℝ}

/-- Integrate the balance with any integrable charge. The terminal
dissipation is retained when applying Grönwall to 1+X. -/
theorem integrated {f : ℝ → ℝ} (arc : Arc u (fun r => (g r).val) s t)
    (st : s ≤ t) (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s t))
    (hb : β < 1) (i : IntervalIntegrable f volume s t) (n : ∀ r ∈ Icc s t, 0 ≤ f r)
    (bound : ∀ r ∈ Icc s t,
      2 * ((∑' k, SupplyRoots.production (u r) k) + RelayBalanceX.work (u r) (g r) - Z (u r)) +
      (1-β) * Z (u r) ≤ f r * (1 + X (u r))) :
    (1-β) * (∫ r in s..t, Z (u r)) ≤ (1 + X (u s)) * Real.exp (∫ r in s..t, f r) := by
  have cx : ContinuousOn (fun r => 1 + X (u r)) (Icc s t) :=
    continuousOn_const.add (RelayOpen.X_cont arc)
  have cz := RelayOpen.Z_cont arc
  have cp := (RelayBalanceX.production_cont arc).add (RelayBalanceX.work_cont arc cg)
  have budget (y) (hy : y ∈ Icc s t) :
      1 + X (u y) + (∫ r in s..y, (1-β) * Z (u r)) ≤
      1 + X (u s) + ∫ r in s..y, f r * (1 + X (u r)) := by
    have sub : Icc s y ⊆ Icc s t := Icc_subset_Icc_right hy.2
    have ip := (cp.mono sub).intervalIntegrable_of_Icc hy.1 (μ := volume)
    have iz := (cz.mono sub).intervalIntegrable_of_Icc hy.1 (μ := volume)
    have r := i.mono_set (show uIcc s y ⊆ uIcc s t by rw [uIcc_of_le hy.1, uIcc_of_le st]; exact sub)
    have j := r.mul_continuousOn (show ContinuousOn (fun r => 1 + X (u r)) (uIcc s y) by
      rw [uIcc_of_le hy.1]; exact cx.mono sub)
    have h := intervalIntegral.integral_mono_on hy.1
      (((ip.sub iz).const_mul 2).add (iz.const_mul (1-β))) j (fun r hr => bound r (sub hr))
    rw [intervalIntegral.integral_add ((ip.sub iz).const_mul 2) (iz.const_mul (1-β)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ip iz] at h
    simp only [Pi.add_apply] at h
    linarith only [h, RelayBalanceX.balance (arc.restrict le_rfl hy.2) hy.1 (cg.mono sub)]
  have gr := SupplyEnergy.energy st cx i ((cz.const_mul (1-β)).intervalIntegrable_of_Icc st)
    n (fun r _ => mul_nonneg (sub_nonneg.mpr hb.le) (Z_nn _)) budget
  rw [intervalIntegral.integral_const_mul] at gr
  exact (le_add_of_nonneg_left (add_nonneg zero_le_one (X_nn _))).trans gr

/-- Use (49) after restarting at the attained date s. Both endpoints
and the whole arc in the conclusion belong to the original run. -/
theorem large (base : Prefix a g b H s v) (hb : 0 ≤ b)
    (cg : ContinuousOn (fun r => hilbert5 (g r)) (Icc 0 H))
    (miss : forcedEndpoint g b H a = none) (B : ℝ) :
    ∃ t u, Prefix a g b H t u ∧ s ≤ t ∧ u s = v s ∧ B < ∫ r in s..t, Z (u r) := by
  have no : ¬ ∃ w, w s = v s ∧ Arc w (fun r => (g r).val) s H := by
    rintro ⟨w,i,hw⟩
    obtain ⟨_,ini,joined⟩ := base.arc.glue hw base.date.1 base.date.2 i.symm
    rw [joined.endpoint (base.date.1.trans base.date.2) (ini.trans base.init)] at miss
    contradiction
  obtain ⟨t,st,w,ini,hw,high⟩ := RelayArrival.large_Z
    ⟨hb.trans base.date.1,base.date.2⟩ cg no B
  obtain ⟨u,init,hu⟩ := base.arc.glue hw base.date.1 st.1 ini.symm
  have hi := (hu.restrict le_rfl st.1).unique base.arc init
    (right_mem_Icc.mpr base.date.1)
  have same := (hu.restrict base.date.1 le_rfl).unique hw (hi.trans ini.symm)
  refine ⟨t,u,⟨⟨base.date.1.trans st.1,st.2.le⟩,init.trans base.init,hu⟩,st.1,hi,high.trans_eq ?_⟩
  exact intervalIntegral.integral_congr (by
    rw [uIcc_of_le st.1]; exact fun _ hr => congrArg Z (same hr).symm)

end
end APulso.RelayAbsorb
