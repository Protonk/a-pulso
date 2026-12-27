import Toromi.H5Translation

/-! Spatial translations acting continuously on the weighted Fourier space. -/

namespace APulso.Frame
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.MildState Toromi.H5Translation Filter
open scoped Topology
noncomputable section

def shift (b : Fin 3 → ℝ) (x : State) : State :=
  translate 0 (b 0) (translate 1 (b 1) (translate 2 (b 2) x))

theorem shift_bound (b : Fin 3 → ℝ) (x : State) : ‖shift b x‖ ≤ ‖x‖ :=
  (translate_bound _ _ _).trans ((translate_bound _ _ _).trans (translate_bound _ _ _))

def rate (e : Fin 3 → ℝ) (k : Lattice) : ℝ := ∑ j, e j * coordinate j k

theorem shift_mode (e : Fin 3 → ℝ) (r : ℝ) (x : State) (k : Lattice) :
    (shift (r • e) x).val k = Complex.exp (Complex.I * (r * rate e k : ℝ)) • x.val k := by
  simp only [shift, translate_apply, character, smul_smul, ← Complex.exp_add, rate,
    Fin.sum_univ_three, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add]
  congr 2
  ring

private theorem fixed (j : Fin 3) (x : State) :
    Continuous (fun s => translate j s x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let f (s : ℝ) (k : Lattice) := ‖character j s k - character j t k‖^2 * ‖x.val k‖^2
  have hs : Summable (fun k => ‖x.val k‖^2) := by
    simpa using (lp.memℓp x.val).summable (by norm_num : 0 < (2:ENNReal).toReal)
  have each (k) : Tendsto (fun s => f s k) (𝓝 t) (𝓝 0) := by
    have h : Continuous (fun s => f s k) := by dsimp [f,character]; fun_prop
    simpa [f] using h.tendsto t
  have dom (s : ℝ) (k : Lattice) : ‖f s k‖ ≤ 4 * ‖x.val k‖^2 := by
    simp only [f, norm_mul, norm_pow, Real.norm_of_nonneg (norm_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := norm_sub_le (character j s k) (character j t k)
    rw [character_norm, character_norm] at h
    nlinarith [norm_nonneg (character j s k - character j t k)]
  have conv := tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ))
    (hs.mul_left 4) each (Eventually.of_forall dom)
  have sqn (s : ℝ) : ‖translate j s x - translate j t x‖^2 = ∑' k, f s k := by
    let y := (translate j s x - translate j t x).val
    have hn : ‖y‖^2 = ∑' k, ‖y k‖^2 := by
      simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
    change ‖y‖^2 = _
    rw [hn]
    apply tsum_congr
    intro k
    change ‖character j s k • x.val k - character j t k • x.val k‖^2 = _
    rw [←sub_smul,norm_smul,mul_pow]
  have limit := (Real.continuous_sqrt.tendsto _).comp conv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [tsum_zero, Real.sqrt_zero, Function.comp_def, ← sqn,
    Real.sqrt_sq (norm_nonneg _)] using limit

private theorem moving (j : Fin 3) {a : ℝ → ℝ} {g : ℝ → State}
    (ca : Continuous a) (cg : Continuous g) :
    Continuous (fun t => translate j (a t) (g t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (cg.sub (continuous_const (y := g t))).norm.add
    (((fixed j (g t)).comp ca).sub (continuous_const (y := translate j (a t) (g t)))).norm
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) (by simpa only [Pi.add_apply, Pi.sub_apply, sub_self, norm_zero, add_zero, Function.comp_apply] using h.tendsto t)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (translate j (a s) (g t)) _).trans
  rw [← map_sub]
  exact add_le_add (translate_bound _ _ _) le_rfl

theorem continuous_shift {b : ℝ → Fin 3 → ℝ} {g : ℝ → State}
    (cb : Continuous b) (cg : Continuous g) : Continuous (fun t => shift (b t) (g t)) :=
  moving 0 ((continuous_apply 0).comp cb) (moving 1 ((continuous_apply 1).comp cb) (moving 2 ((continuous_apply 2).comp cb) cg))

theorem continuousOn_shift {T : ℝ} {b : ℝ → Fin 3 → ℝ} {g : ℝ → State}
    (cb : Continuous b) (cg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t => shift (b t) (g t)) (Set.Icc 0 T) := by
  by_cases hT : 0 ≤ T
  case neg => simp [Set.Icc_eq_empty_of_lt (lt_of_not_ge hT)]
  have h := continuous_shift cb (cg.comp_continuous (continuous_id.max continuous_const |>.min
    (continuous_const (y := T))) (fun t => by
      change min (max t 0) T ∈ Set.Icc 0 T
      exact ⟨le_min (le_max_right _ _) (by assumption), min_le_right _ _⟩))
  exact h.continuousOn.congr fun t ht => by simp [max_eq_left ht.1, min_eq_left ht.2]

end
end APulso.Frame
