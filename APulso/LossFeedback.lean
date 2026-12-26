import APulso.Balanced
import APulso.ReturnSignal
import APulso.LossArc
import APulso.ForcedValue

/-! A single autonomous feedback law can forget an initial difference.
Its response to the measured shear amplitude is continuous and gives
forward uniqueness from shear data. The two realized force histories
need not agree. -/

namespace APulso.Feedback
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Nine Set DrivenRows
noncomputable section

/-- Read the amplitude of the vertical cosine in the first direction. -/
def amplitude (u : State) : ℝ := 2 * (row u 0).re

theorem amplitude_ux (a : ℝ → ℝ) (x : ℝ) : amplitude (ux a x) = a x := by
  simp [amplitude,x_row]
  ring

/-- Real.sqrt is zero on negative inputs. The resulting drift always
points toward zero, with speed twice the square root of the distance. -/
def drift (a : ℝ) := 2 * (Real.sqrt (-a) - Real.sqrt a)

def controller (a : ℝ) := a + drift a

theorem continuous_controller : Continuous controller := by
  unfold controller drift
  fun_prop

/-- No linear bound on the gain from zero holds, even on an
arbitrarily small interval of positive amplitudes. -/
theorem unbounded_gain {r K : ℝ} (hr : 0 < r) (hk : 0 ≤ K) :
    ∃ a ∈ Ioo 0 r, K * a < |controller a - controller 0| := by
  have h := Real.sqrt_pos.mpr hr
  let x := min (Real.sqrt r / 2) (1 / (K+1))
  have hx : 0 < x := by unfold x; positivity
  have small : x < Real.sqrt r := (min_le_left _ _).trans_lt (by linarith)
  have cap : x * (K+1) ≤ 1 := (le_div_iff₀ (by positivity : 0 < K+1)).mp
    (min_le_right _ _)
  refine ⟨x^2, ⟨sq_pos_of_pos hx, ((sq_lt_sq₀ hx.le h.le).mpr small).trans_eq
    (Real.sq_sqrt hr.le)⟩, ?_⟩
  apply lt_of_lt_of_le _ (neg_le_abs _)
  simp only [controller,drift,Real.sqrt_sq hx.le,
    Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg x)),neg_zero,Real.sqrt_zero]
  linarith only [mul_le_mul_of_nonneg_right cap hx.le,hx]

/-- The compensating linear term cancels the mode's unit heat damping. -/
def force (u : State) := Wave.cosine xMode (controller (amplitude u))

def Evolves (u : ℝ → State) (s t : ℝ) := Arc u (fun x => (force (u x)).val) s t

variable {u v : ℝ → State} {s t c : ℝ}

private theorem command_cont (hu : Evolves u s t) :
    ContinuousOn (fun x => controller (amplitude (u x))) (Icc s t) :=
  continuous_controller.comp_continuousOn
    ((Complex.continuous_re.comp_continuousOn (row_cont hu 0)).const_mul 2)

/-- Every realized forcing is continuous in the H⁵ topology. -/
theorem force_continuous (hu : Evolves u s t) :
    ContinuousOn (fun x => hilbert5 (force (u x))) (Icc s t) := by
  apply ((command_cont hu).smul (continuousOn_const (c := hilbert5 (Wave.cosine xMode 1)))).congr
  intro x _
  apply lp.ext
  funext k
  change length k ^ 5 • (force (u x)).val k =
    controller (amplitude (u x)) • length k ^ 5 • (Wave.cosine xMode 1).val k
  rw [force, Wave.cosine_scaled xMode (controller _), Pi.smul_apply, smul_comm]

private theorem reduction (hu : Evolves u s t) (st : s ≤ t)
    (init : u s = Wave.cosine xMode c) :
    ∃ a : ℝ → ℝ, Continuous a ∧ a s = c ∧ EqOn u (ux a) (Icc s t) ∧
      ∀ x ∈ Icc s t, HasDerivAt a (drift (a x)) x := by
  let g (x : ℝ) := controller (amplitude (u x))
  have cg : ContinuousOn g (Icc s t) := command_cont hu
  let G := IccExtend st (fun x : Icc s t => g x)
  have cG : Continuous G := (continuousOn_iff_continuous_domRestrict.mp cg).Icc_extend'
  have same (x : ℝ) (hx : x ∈ Icc s t) : G x = g x := IccExtend_of_mem st _ hx
  let a (x : ℝ) := c * Real.exp (-(x-s)) + response 1 s x G
  let a' (x : ℝ) := -a x + G x
  have da (x : ℝ) : HasDerivAt a (a' x) x := by
    apply (((((hasDerivAt_id' x).sub_const s).neg.exp).const_mul c).add
      (response_deriv 1 s cG x)).congr_deriv
    simp only [a',a,Pi.neg_apply]
    ring
  have start : a s = c := by simp [a,response]
  have arc : Arc (ux a) (fun x => (force (u x)).val) s t := by
    have h := x_arc a a' da s t
    refine ⟨h.regular, ?_⟩
    intro x hx k
    have eq : (a' + a) x = g x := by
      simp only [Pi.add_apply, a', same x ⟨hx.1,hx.2.le⟩]; ring
    have law := h.equation x hx k
    change HasDerivWithinAt _ (_ + (Wave.cosine xMode ((a' + a) x)).val k) _ _ at law
    rw [eq] at law
    exact law
  have agree := Arc.unique hu arc (by simp [init,ux,start])
  refine ⟨a,continuous_iff_continuousAt.mpr (fun x => (da x).continuousAt),start,agree,?_⟩
  intro x hx
  apply (da x).congr_deriv
  rw [show a' x = -a x + G x from rfl,same x hx]
  unfold g
  rw [agree hx,amplitude_ux,controller]
  ring

private theorem antitone_drift : Antitone drift := by
  intro x y h
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (Real.sqrt_le_sqrt (neg_le_neg h)) (Real.sqrt_le_sqrt h)) (by norm_num)

/-- Even among arbitrary regular solutions, the controller has at most
one trajectory from each initial state on this shear line. -/
theorem unique_from_shear (hu : Evolves u s t) (hv : Evolves v s t)
    (st : s ≤ t) (u0 : u s = Wave.cosine xMode c) (v0 : v s = Wave.cosine xMode c) :
    EqOn u v (Icc s t) := by
  obtain ⟨a,ca,ha,ua,da⟩ := reduction hu st u0
  obtain ⟨b,cb,hb,vb,db⟩ := reduction hv st v0
  intro x hx
  have dec := integrate_upper (f := fun y => (a y - b y)^2) (g := fun _ => 0)
    hx.1 ((ca.sub cb).pow 2).continuousOn continuousOn_const (by
      intro y hy
      have hy' : y ∈ Icc s t := ⟨hy.1, hy.2.le.trans hx.2⟩
      refine ⟨_,(((da y hy').sub (db y hy')).fun_pow 2).hasDerivWithinAt,?_⟩
      simp only [Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
      rcases le_total (a y) (b y) with h|h
      · exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h))
          (sub_nonneg.mpr (antitone_drift h))
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
        (sub_nonpos.mpr (antitone_drift h)))
  have zero : (a x - b x)^2 ≤ 0 := by simpa [ha,hb] using dec
  have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm zero (sq_nonneg _)))
  rw [ua hx,vb hx,ux,ux,eq]

/-- Positive branch at extinction time T. -/
def branch (T x : ℝ) := (max 0 (T-x))^2

private theorem branch_deriv (T x : ℝ) : HasDerivAt (branch T) (drift (branch T x)) x := by
  apply ((square_pos_part _).comp x ((hasDerivAt_id' x).const_sub T)).congr_deriv
  have h : 0 ≤ max 0 (T-x) := le_max_left _ _
  rw [drift,branch,Real.sqrt_sq h,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _))]
  ring

private theorem realize (a : ℝ → ℝ) (ha : ∀ x, HasDerivAt a (drift (a x)) x) (s t : ℝ) :
    Evolves (ux a) s t := by
  have eq : (fun x => drift (a x)) + a = fun x => controller (a x) := by
    funext x
    rw [Pi.add_apply,controller,add_comm]
  have h := x_arc _ _ ha s t
  rw [eq] at h
  simp only [Evolves,force,amplitude_ux]
  exact h

/-- Distinct initial velocities under one forward-unique feedback law
coalesce exactly at T and remain identical at all later times. -/
theorem collision (T H : ℝ) (ht : 0 < T) (th : T ≤ H) :
    Evolves (ux (branch T)) 0 H ∧ Evolves (ux (-branch T)) 0 H ∧
      ux (branch T) 0 ≠ ux (-branch T) 0 ∧ ux (branch T) H = ux (-branch T) H ∧
      ∀ x, ux (branch T) x = ux (-branch T) x ↔ T ≤ x := by
  have meet (x : ℝ) : ux (branch T) x = ux (-branch T) x ↔ T ≤ x := by
    constructor
    · intro e
      have h := congrArg amplitude e
      rw [amplitude_ux,amplitude_ux,Pi.neg_apply] at h
      by_contra! bad
      have p : 0 < branch T x := pow_pos (lt_max_of_lt_right (sub_pos.mpr bad)) 2
      linarith
    · intro h
      simp [ux,branch,max_eq_left (sub_nonpos.mpr h)]
  refine ⟨realize _ (branch_deriv T) _ _, realize _ ?_ _ _,
    fun eq => ht.not_ge ((meet 0).mp eq), (meet H).mpr th, meet⟩
  · intro x
    apply (branch_deriv T x).neg.congr_deriv
    simp only [drift,Pi.neg_apply,neg_neg]
    ring

/-- Each switch-off reading and the entire accumulated action profile
agree on these two different histories. -/
theorem scalar_agreement (T t : ℝ) :
    Toromi.Lifetime.observable (ux (branch T) t) =
      Toromi.Lifetime.observable (ux (-branch T) t) ∧
    arcWeight (ux (branch T)) 0 t = arcWeight (ux (-branch T)) 0 t := by
  simp only [ux, Wave.cosine_unit_reading xMode xLength xNorm, Pi.neg_apply, neg_sq,
    arcWeight, Wave.cosine_wiener, abs_neg, and_self]

/-- After merger, even the full set of discounted terminal tests on
each realized drive agrees. Both endpoints are attained. -/
theorem all_replies (T H : ℝ) (ht : 0 < T) (th : T ≤ H) (φ : State → ℝ) :
    let u := ux (branch T)
    let v := ux (-branch T)
    forcedValue (force ∘ u) 0 H φ (u 0) = forcedValue (force ∘ v) 0 H φ (v 0) := by
  intro u v
  obtain ⟨hu,hv,_,same,_⟩ := collision T H ht th
  have st := ht.le.trans th
  exact (Arc.value (g := force ∘ u) hu st rfl φ).trans
    ((congrArg₂ (· * ·) (scalar_agreement T H).2 (congrArg φ same)).trans
      (Arc.value (g := force ∘ v) hv st rfl φ).symm)

/-- The gain bound for backward uniqueness fails along these very
solutions, in every left neighborhood of the merger. -/
theorem near_merger {s T : ℝ} (hs : 0 ≤ s) (st : s < T) (C : ℝ) :
    let u := ux (branch T)
    let v := ux (-branch T)
    ¬ Arc.ForceControl u v (fun x => (force (u x)).val) (fun x => (force (v x)).val) s T C := by
  intro u v control
  obtain ⟨hu,hv,_,same,meet⟩ := collision T T (hs.trans_lt st) le_rfl
  exact st.not_ge ((meet s).mp
    (Arc.backward_of_cost (Arc.restrict hu hs le_rfl) (Arc.restrict hv hs le_rfl)
      control same (left_mem_Icc.mpr st.le)))

end
end APulso.Feedback
