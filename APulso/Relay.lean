import APulso.PhaseDelay
import Mathlib.Analysis.Calculus.LHopital

/-! The solution with wind 2 cos y and vertical component cos x.
Distinguish the work of one neighbor from the total rate of a row.
The leading terms settle any finite list of signs. -/

namespace APulso.Relay
open APulso Toromi Toromi.SuccessorProcedure Toromi.Lifetime APulso.Slice Set Filter Topology
open scoped ComplexConjugate
noncomputable section

variable (c : ℤ → ℝ → ℂ) (chain_law : Chain c 1 1 2 1)
include chain_law

def rate (j : ℤ) (t : ℝ) :=
  (-(1 + (j:ℝ)^2)) • c j t + factor 1 1 2 t * (c (j-1) t + c (j+1) t)

theorem rate_cont (j : ℤ) : ContinuousOn (rate c j) (Icc 0 1) := by
  unfold rate
  exact ((chain_law.cont j).const_smul (-(1 + (j:ℝ)^2))).add
    ((show ContinuousOn (factor 1 1 2) (Icc 0 1) by unfold factor; fun_prop).mul
      ((chain_law.cont _).add (chain_law.cont _)))

theorem row_rate (j : ℤ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (c j) (rate c j t) t := by
  have h := rate_cont c chain_law j
  have eq : (fun x => ∫ s in (0:ℝ)..x, rate c j s) =ᶠ[𝓝 t] fun x => c j x - c j 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1.le
      ((chain_law.cont j).mono (Icc_subset_Icc_right hx.2.le))
    · intro s hs
      simpa only [rate,one_pow,mul_one] using
        (chain_law.law j s ⟨hs.1.le,hs.2.trans hx.2⟩).Ioi_of_Ici
    exact h.intervalIntegrable_of_Icc zero_le_one |>.mono_set
      (by rw [uIcc_of_le hx.1.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2.le)
  have ct := h.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have d := intervalIntegral.integral_hasDerivAt_right
    ((h.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((h.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) ct
  simpa using (d.congr_of_eventuallyEq eq.symm).add_const (c j 0)

variable (init : ∀ j, c j 0 = if j = 0 then 1/2 else 0)
include init

private theorem lift_limit (k : ℤ) (hk : k ≠ 0) (n : ℕ) (z : ℂ)
    (h : Tendsto (fun t : ℝ => rate c k t / (t:ℂ)^n) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun t : ℝ => c k t / (t:ℂ)^(n+1)) (𝓝[>] 0) (𝓝 (z / (n+1:ℂ))) := by
  have proj (P : ℂ →L[ℝ] ℝ) :
      Tendsto (fun t : ℝ => P (c k t / (t:ℂ)^(n+1))) (𝓝[>] 0) (𝓝 (P (z / (n+1:ℂ)))) := by
    have eq (a : ℂ) (r : ℝ) : P (a / (r:ℂ)) = P a / r := by
      rw [div_eq_inv_mul,← Complex.ofReal_inv,← Complex.real_smul,map_smul,smul_eq_mul,div_eq_inv_mul]
    simp only [← Complex.ofReal_pow,← Complex.ofReal_natCast,← Complex.ofReal_one,
      ← Complex.ofReal_add,eq]
    apply HasDerivAt.lhopital_zero_right_on_Ico zero_lt_one
      (f' := fun x => P (rate c k x)) (g' := fun x => (n+1:ℝ)*x^n)
    · exact fun x hx => P.hasFDerivAt.comp_hasDerivAt x (row_rate c chain_law k hx)
    · intro x _
      simpa using hasDerivAt_pow (n+1) x
    · exact P.continuous.comp_continuousOn ((chain_law.cont k).mono Ico_subset_Icc_self)
    · fun_prop
    · intro x hx
      have := hx.1
      positivity
    · simp [init,hk]
    · simp
    · have l := (P.continuous.continuousAt.tendsto.comp h).div_const (n+1:ℝ)
      simp only [Function.comp_def,← Complex.ofReal_pow,eq,div_div,mul_comm _ ((n:ℝ)+1)] at l
      exact l
  have a := (proj Complex.reCLM).ofReal
  have b := (proj Complex.imCLM).ofReal.mul_const Complex.I
  simpa only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im] using a.add b

def lead : ℕ → ℂ
  | 0 => 1/2
  | n+1 => -Complex.I * lead n / (n+1:ℂ)

theorem scaled (n : ℕ) (k : ℤ) (hk : (n:ℤ) ≤ k) :
    Tendsto (fun t : ℝ => c k t / (t:ℂ)^n) (𝓝[>] 0)
      (𝓝 (if k = (n:ℤ) then lead n else 0)) := by
  induction n generalizing k with
  | zero =>
    have l := (chain_law.cont k 0 ⟨le_rfl,zero_le_one⟩).mono_of_mem_nhdsWithin
      (show Icc (0:ℝ) 1 ∈ 𝓝[>] 0 from mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
    simpa [init,lead] using l.tendsto
  | succ n ih =>
    have b := ih (k-1) (by omega)
    have a := ih k (by omega)
    have d := ih (k+1) (by omega)
    rw [if_neg (show k ≠ (n:ℤ) by omega)] at a
    rw [if_neg (show k+1 ≠ (n:ℤ) by omega)] at d
    have f : Tendsto (factor 1 1 2) (𝓝[>] 0) (𝓝 (-Complex.I)) := by
      have cf : Continuous (factor 1 1 2) := by unfold factor; fun_prop
      rw [show -Complex.I = factor 1 1 2 0 by norm_num [factor]; ring]
      exact (cf.tendsto 0).mono_left nhdsWithin_le_nhds
    have l := (a.const_smul (-(1 + (k:ℝ)^2))).add (f.mul (b.add d))
    simp only [smul_zero,zero_add,add_zero] at l
    rw [show (if k = ((n+1:ℕ):ℤ) then lead (n+1) else 0) =
        -Complex.I * (if k-1 = (n:ℤ) then lead n else 0) / (n+1:ℂ) by
          by_cases h : k = ((n+1:ℕ):ℤ)
          · rw [if_pos h,if_pos (by omega),lead]
          rw [if_neg h,if_neg (by omega),mul_zero,zero_div]]
    apply lift_limit c chain_law init k (by omega) n
    simpa only [rate,add_div,mul_div_assoc,Complex.real_smul] using l

def flux (j : ℕ) (t : ℝ) :=
  (starRingEnd ℂ (c (j+1:ℤ) t) * (factor 1 1 2 t * c j t)).re

def gain (k : ℤ) (t : ℝ) := (starRingEnd ℂ (c k t) * rate c k t).re

omit chain_law init in
theorem power_rate (j : ℤ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (law : Chain c 1 1 2 1) :
    HasDerivAt (fun s => ‖c j s‖^2) (2 * gain c j t) t := by
  apply (row_rate c law j ht).norm_sq.congr_deriv
  rw [real_inner_eq_re_inner, RCLike.inner_apply,mul_comm (rate c j t)]
  rfl

omit chain_law init in
private theorem pos_pair {x y : ℝ → ℂ} {n p : ℕ} {a b : ℂ}
    (hx : Tendsto (fun t : ℝ => x t / (t:ℂ)^n) (𝓝[>] 0) (𝓝 a))
    (hy : Tendsto (fun t : ℝ => y t / (t:ℂ)^p) (𝓝[>] 0) (𝓝 b))
    (h : 0 < (starRingEnd ℂ a * b).re) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < (starRingEnd ℂ (x t) * y t).re := by
  have r := Complex.continuous_re.continuousAt.tendsto.comp
    ((Complex.conjCLE.continuous.continuousAt.tendsto.comp hx).mul hy)
  filter_upwards [r.eventually (lt_mem_nhds h),self_mem_nhdsWithin] with t ht ht0
  change 0 < t at ht0
  change 0 < (starRingEnd ℂ (x t / (t:ℂ)^n) * (y t / (t:ℂ)^p)).re at ht
  rw [map_div₀,map_pow,Complex.conj_ofReal,div_mul_div_comm,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.div_ofReal_re] at ht
  exact (div_pos_iff.mp ht).elim And.left
    (fun h => False.elim (by have := h.2; nlinarith [show 0 < t^n*t^p by positivity]))

private theorem signs (j : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < flux c j t ∧ 0 < gain c (j+1:ℤ) t := by
  have a := scaled c chain_law init j j le_rfl
  have b := scaled c chain_law init (j+1) (j+1) le_rfl
  have d := scaled c chain_law init j (j+1) (by omega)
  have e := scaled c chain_law init j (j+1+1) (by omega)
  simp only [Nat.cast_add,Nat.cast_one,if_true,if_neg (show (j:ℤ)+1 ≠ j by omega),
    if_neg (show (j:ℤ)+1+1 ≠ j by omega)] at a b d e
  have f : Tendsto (factor 1 1 2) (𝓝[>] 0) (𝓝 (-Complex.I)) := by
    have cf : Continuous (factor 1 1 2) := by unfold factor; fun_prop
    rw [show -Complex.I = factor 1 1 2 0 by norm_num [factor]; ring]
    exact (cf.tendsto 0).mono_left nhdsWithin_le_nhds
  have hp : 0 < (starRingEnd ℂ (lead (j+1)) * (-Complex.I * lead j)).re := by
    have nz : ∀ k, lead k ≠ 0 := by
      intro k
      induction k with
      | zero => norm_num [lead]
      | succ k ih =>
        rw [lead]
        exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ih)
          (by exact_mod_cast (show (k:ℝ)+1 ≠ 0 by positivity))
    rw [show -Complex.I * lead j = lead (j+1) * (j+1:ℂ) by
      rw [lead,div_mul_cancel₀ _ (by exact_mod_cast (show (j:ℝ)+1 ≠ 0 by positivity))],
      ← mul_assoc,Complex.conj_mul']
    simp
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    have := norm_pos_iff.mpr (nz (j+1))
    positivity
  have left : Tendsto (fun t : ℝ => factor 1 1 2 t * c j t / (t:ℂ)^j) (𝓝[>] 0)
      (𝓝 (-Complex.I * lead j)) := by simpa only [mul_div_assoc] using f.mul a
  have right : Tendsto (fun t : ℝ => rate c (j+1) t / (t:ℂ)^j) (𝓝[>] 0)
      (𝓝 (-Complex.I * lead j)) := by
    simpa only [rate,add_sub_cancel_right,add_div,mul_div_assoc,Complex.real_smul,
      mul_zero,zero_add,add_zero] using
      (d.const_mul (((-(1+(((j:ℤ)+1:ℤ):ℝ)^2)):ℝ):ℂ)).add (f.mul (a.add e))
  exact (pos_pair b left hp).and (pos_pair b right hp)

private theorem center :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c 0 t ≠ 0 ∧ gain c 0 t < 0 := by
  have hc := chain_law.cont 0
  have hg : ContinuousOn (gain c 0) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn ((Complex.conjCLE.continuous.comp_continuousOn hc).mul
      (rate_cont c chain_law 0))
  have h : Icc (0:ℝ) 1 ∈ 𝓝[>] 0 :=
    mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
  exact ((hc 0 ⟨le_rfl,zero_le_one⟩).mono_of_mem_nhdsWithin h).eventually
    (isOpen_ne_fun continuous_id (continuous_const (y := (0:ℂ))) |>.mem_nhds (by simp [init])) |>.and
    (((hg 0 ⟨le_rfl,zero_le_one⟩).mono_of_mem_nhdsWithin h).eventually
      (gt_mem_nhds (show gain c 0 0 < 0 by norm_num [gain,rate,init,Complex.real_smul])))

omit chain_law init

def wave := Phase.row 1 0

theorem wave_law : Chain wave 1 1 2 1 := Phase.law 1 0

theorem opening (j : ℤ) : wave j 0 = if j = 0 then 1/2 else 0 := by
  simp [wave,Phase.initial]

/-- Each finite initial stretch both receives and grows, even after
paying for diffusion and its own transfers to later rows. -/
theorem simultaneous (m : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t ∈ Ioo 0 ε,
    wave 0 t ≠ 0 ∧ gain wave 0 t < 0 ∧
      ∀ j : ℕ, j < m → 0 < flux wave j t ∧ 0 < gain wave (j+1:ℤ) t := by
  have all : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j : ℕ, j < m →
      0 < flux wave j t ∧ 0 < gain wave (j+1:ℤ) t :=
    (eventually_all_finite (finite_Iio m)).mpr (fun j _ => signs wave wave_law opening j)
  obtain ⟨δ,hd,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((center wave wave_law opening).and all)
  refine ⟨min δ 1,lt_min hd zero_lt_one,min_le_right ..,fun t ht => ?_⟩
  exact and_assoc.mp (h ⟨ht.1,ht.2.trans_le (min_le_left ..)⟩)

end
end APulso.Relay
