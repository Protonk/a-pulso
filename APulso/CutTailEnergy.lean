import APulso.CutRight
import APulso.CutTailClock
import APulso.SupplyConvolution

/-! For rows of frequency at least R, look back R⁻² units of time,
stopping at the initial date if needed. The slope controls the earlier
energy and the lattice convolution estimate controls subsequent work. -/

namespace APulso.CutFlow
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Brocot TerminalRows Filter Set MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

open Finset in
/-- Pair the convolution estimate with the slope on the high rows.
The absolute value is taken separately at each output. -/
theorem high_work_sq (v : State) (F : Finset Lattice) {R : ℝ} (rp : 0 < R)
    (high : ∀ p ∈ F, R ≤ length p) :
    R * (∑ p ∈ F, |LineWork.work v p|) ^ 2 ≤ 1248 * slopeSize v ^ 3 := by
  let x (q : Lattice) := ‖v.val q‖
  have z : x 0 = 0 := by simp [x,v.property.1.1]
  have h : HasSum (fun q => (length q * x q) ^ 2) (slopeSize v) := by
    simpa only [profile, pow_one, x, slopeSize] using squares v 1 (by decide)
  let c (p : Lattice) := ∑' q, x q * x (p-q)
  let D (p : Lattice) := (length p * c p)^2 / length p
  have nn (p) : 0 ≤ D p := div_nonneg (sq_nonneg _) (norm_nonneg _)
  have conv := SupplyConvolution.bound z z h h
  have b : ∑ p ∈ F, D p ≤ 312 * (slopeSize v * slopeSize v) :=
    (conv.1.sum_le_tsum F fun p _ => nn p).trans conv.2
  have a : ∑ p ∈ F, (length p * x p)^2 ≤ slopeSize v :=
    (h.summable.sum_le_tsum F fun _ _ => sq_nonneg _).trans_eq h.tsum_eq
  have z0 := lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
  have cs : (∑ p ∈ F, |LineWork.work v p|)^2 ≤
      (∑ p ∈ F, (length p * x p)^2) * ∑ p ∈ F, 4 / R * D p := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ => sq_nonneg _
    · exact fun p _ => mul_nonneg (by positivity) (nn p)
    intro p hp
    have pp := rp.trans_le (high p hp)
    have le : |LineWork.work v p| ≤ 2 * x p * (length p * c p) := by
      rw [LineWork.work, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_left (LocalH3.pointwise z0 z0 v.property.1.2.2 p) (norm_nonneg _)))
        zero_le_two
    refine (pow_le_pow_left₀ (abs_nonneg _) le 2).trans ?_
    calc
      _ = (length p * x p)^2 * (4 / length p * D p) := by unfold D; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) rp (high p hp)) (nn p)) (sq_nonneg _)
  rw [← mul_sum] at cs
  refine (mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul a
    (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 4 / R))
    (mul_nonneg (by positivity) (sum_nonneg fun p _ => nn p)) (sq_nonneg _))) rp.le).trans_eq ?_
  field_simp
  ring

/-- At a single date the upper bound on the scaled slope gives a
work bound on every finite subset of the high frequencies. -/
theorem high_work_le (v : State) (F : Finset Lattice) {R ρ M : ℝ} (rp : 0 < R)
    (high : ∀ p ∈ F, R ≤ length p) (pos : 0 < ρ) (upper : ρ * slopeSize v ≤ M) :
    (∑ p ∈ F, |LineWork.work v p|) ≤
      (Real.sqrt 1248 * M * Real.sqrt M / Real.sqrt R) / (ρ * Real.sqrt ρ) := by
  have nn := mul_nonneg pos.le (show 0 ≤ slopeSize v from sq_nonneg _)
  have mn := nn.trans upper
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp
  rw [div_pow,div_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1248),
    Real.sq_sqrt mn,Real.sq_sqrt rp.le,Real.sq_sqrt pos.le,
    le_div_iff₀ (by positivity),le_div_iff₀ rp]
  have cost := mul_le_mul_of_nonneg_right (high_work_sq v F rp high)
    (pow_nonneg pos.le 3)
  linarith only [cost,pow_le_pow_left₀ nn upper 3]

variable {u g : ℝ → State} {s T : ℝ}

/-- Enlarge the eventual bound once to include the initial prefix. -/
theorem scaled_slope_bound (run : Run u g s T) {B : ℝ}
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * slopeSize (u t) ≤ B) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Ico s T, Real.sqrt (T-t) * slopeSize (u t) ≤ M := by
  obtain ⟨b,hb,late⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp upper
  have arc := run.arc (max s b) ⟨le_max_left _ _,max_lt run.lt hb⟩
  have c : ContinuousOn (fun t => Real.sqrt (T-t)) (Icc s (max s b)) :=
    (continuousOn_const.sub continuousOn_id).sqrt
  obtain ⟨A,cap⟩ := isCompact_Icc.bddAbove_image (c.mul arc.slope_cont)
  refine ⟨max 1 (max A B),zero_lt_one.trans_le (le_max_left ..),fun t ht => ?_⟩
  refine le_trans ?_ (le_max_right ..)
  rcases le_total t b with le|ge
  · have mem : t ∈ Icc s (max s b) := ⟨ht.1,le.trans (le_max_right ..)⟩
    exact (cap (mem_image_of_mem _ mem)).trans (le_max_left ..)
  exact (show Real.sqrt (T-t) * slopeSize (u t) ≤ B from late ⟨ge,ht.2⟩).trans (le_max_right ..)

private theorem growth_le (u g : ℝ → State) (t : ℝ) (F : Finset Lattice) :
    ∑ p ∈ F, rowRate u g t p ≤
      (∑ p ∈ F, |LineWork.work (u t) p|) + (energy (u t) + energy (g t)) := by
  have e (v : State) : (∑ p ∈ F, ‖v.val p‖^2) ≤ energy v :=
    ((LineSupply.energy_sum v).summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq
      (LineSupply.energy_sum v).tsum_eq
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (e _) (e _)))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have f := sq_nonneg ‖(u t).val p - (g t).val p‖
  rw [norm_sub_sq_real] at f
  refine le_trans ?_ (add_le_add (le_abs_self _) le_rfl)
  simp only [rowRate,vectorField,one_smul,PeriodicStability.laplacian,inner_add_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,LineWork.work]
  linarith only [f,mul_nonneg (sq_nonneg (length p)) (sq_nonneg ‖(u t).val p‖)]

/-- Over any interval of duration at most R⁻², the selected rows
gain at most a constant divided by R in energy. -/
theorem high_energy_increment (run : Run u g s T) {M K : ℝ} (mn : 0 ≤ M) (kn : 0 ≤ K)
    (upper : ∀ q ∈ Ico s T, Real.sqrt (T-q) * slopeSize (u q) ≤ M)
    (cost : ∀ q ∈ Ico s T, energy (u q) + energy (g q) ≤ K)
    {z y R : ℝ} (start : s ≤ z) (le : z ≤ y) (lt : y < T) (hr : 1 ≤ R)
    (short : y-z ≤ 1/R^2) (F : Finset Lattice) (high : ∀ p ∈ F, R ≤ length p) :
    R * ((∑ p ∈ F, ‖(u y).val p‖^2) - (∑ p ∈ F, ‖(u z).val p‖^2)) ≤
      4 * (Real.sqrt 1248 * M * Real.sqrt M) + K := by
  let A := Real.sqrt 1248 * M * Real.sqrt M
  have arc := (run.arc y ⟨start.trans le,lt⟩).restrict start le_rfl
  have cg := run.force3.mono (Icc_subset_Icc start lt.le)
  have ce : ContinuousOn (fun q => ∑ p ∈ F, ‖(u q).val p‖^2) (Icc z y) :=
    continuousOn_finsetSum F fun p _ => (OutputMass.row_cont arc.regular p).norm.pow 2
  have cr : ContinuousOn (fun q => ∑ p ∈ F, rowRate u g q p) (Icc z y) := by
    refine continuousOn_finsetSum F fun p _ => ?_
    have c := OutputMass.row_cont arc.regular p
    simp only [rowRate,vectorField,one_smul,PeriodicStability.laplacian]
    exact (c.inner (𝕜 := ℝ) (((c.const_smul (-(length p)^2 : ℝ)).add
      (PairDuhamel.nonlinear_cont arc p)).add (OutputMass.row_cont cg p))).const_mul 2
  have inc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le le ce
    (fun q hq => HasDerivWithinAt.fun_sum (fun p _ =>
      (rowRate_deriv run ⟨start.trans hq.1.le,hq.2.trans lt⟩ p).Ioi_of_Ici))
    (cr.intervalIntegrable_of_Icc le)
  rw [← inc]
  have pos := zero_lt_one.trans_le hr
  refine le_trans (mul_le_mul_of_nonneg_left ?_ pos.le)
    (tail_clock A K (by unfold A; positivity) kn le lt hr short)
  refine intervalIntegral.integral_mono_on le (cr.intervalIntegrable_of_Icc le)
    ((tail_clock_cont _ _ lt).intervalIntegrable_of_Icc le) (fun q hq => ?_)
  have mem : q ∈ Ico s T := ⟨start.trans hq.1,hq.2.trans_lt lt⟩
  exact (growth_le u g q F).trans (add_le_add
    (high_work_le _ F pos high (Real.sqrt_pos.mpr (sub_pos.mpr mem.2)) (upper q mem))
    (cost q mem))

/-- At one date each squared frequency contributes a weight of at least R². -/
theorem high_energy_le_slope (v : State) {R : ℝ} (rn : 0 ≤ R)
    (F : Finset Lattice) (high : ∀ p ∈ F, R ≤ length p) :
    R^2 * (∑ p ∈ F, ‖v.val p‖^2) ≤ slopeSize v := by
  have h := squares v 1 (by decide)
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_)
    ((h.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq)
  intro p hp
  rw [profile,pow_one,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rn (high p hp) 2) (sq_nonneg _)

/-- A single constant works for every attained date, cutoff and
finite set of rows above that cutoff. -/
theorem energy_tail_of_slope (run : Run u g s T) {B : ℝ}
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * slopeSize (u t) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Ico s T, ∀ R : ℝ, 1 ≤ R → ∀ F : Finset Lattice,
      (∀ p ∈ F, R ≤ length p) → R * (∑ p ∈ F, ‖(u y).val p‖^2) ≤ C := by
  obtain ⟨M,mp,bound⟩ := scaled_slope_bound run upper
  obtain ⟨G,cap⟩ := isCompact_Icc.bddAbove_image (RelayCost.energy_cont run.force3)
  let K := RelayLate.reserve (u s) g s T + G
  have cost (q) (hq : q ∈ Ico s T) : energy (u q) + energy (g q) ≤ K :=
    add_le_add (run.energy_le hq) (cap (mem_image_of_mem _ (Ico_subset_Icc_self hq)))
  have kn := (add_nonneg (energy_nn _) (energy_nn _)).trans (cost s ⟨le_rfl,run.lt⟩)
  have sn : 0 ≤ slopeSize (u s) := sq_nonneg _
  refine ⟨M + slopeSize (u s) + (4 * (Real.sqrt 1248 * M * Real.sqrt M) + K),
    by positivity,fun y hy R hr F high => ?_⟩
  have rp := zero_lt_one.trans_le hr
  let z := max s (y-1/R^2)
  have start : s ≤ z := le_max_left ..
  have le : z ≤ y := max_le hy.1 (sub_le_self _ (by positivity))
  have short : y-z ≤ 1/R^2 := by linarith only [show y-1/R^2 ≤ z from le_max_right ..]
  have early : R * (∑ p ∈ F, ‖(u z).val p‖^2) ≤ M + slopeSize (u s) := by
    have h := high_energy_le_slope (u z) rp.le F high
    rcases le_total (y-1/R^2) s with first|later
    · rw [show z = s from max_eq_left first] at h ⊢
      exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hr (by decide : 2 ≠ 0))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (h.trans (le_add_of_nonneg_left mp.le))
    have root : 1/R ≤ Real.sqrt (T-z) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow,one_pow,show z = y-1/R^2 from max_eq_right later]
      linarith only [hy.2]
    have paid := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/R)
    rw [← mul_assoc,show 1/R * R^2 = R by field_simp] at paid
    exact paid.trans ((mul_le_mul_of_nonneg_right root (sq_nonneg _)).trans
      ((bound z ⟨start,le.trans_lt hy.2⟩).trans (le_add_of_nonneg_right sn)))
  have gain := high_energy_increment run mp.le kn bound cost start le hy.2 hr short F high
  linarith only [early,gain]

end
end APulso.CutFlow
