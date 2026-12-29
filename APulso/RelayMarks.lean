import APulso.RelayRank
import APulso.SupplyLabels
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The heat receipt at a receiving row and the finite-rank tests of
§1.33.2. The direction comes from the receiving date and the eligible
inputs from the earlier date. The cap stops each row separately. -/

namespace APulso.RelayMarks
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Brocot SupplyBound FourierProducts
open Set MeasureTheory Filter Topology
open scoped Classical InnerProductSpace
noncomputable section

abbrev Rows := ℝ → Set Lattice

def direction (v : State) (k : Lattice) : CVec := ‖v.val k‖⁻¹ • v.val k

def component (u : ℝ → State) (k : Lattice) (t r : ℝ) : ℝ :=
  along (direction (u t) k) (bilinear (u r).val (u r).val k)

def excluded (u : ℝ → State) (P Q : Rows) (k : Lattice) (r : ℝ) : ℝ :=
  ∑' q, (eligible k (P r) (Q r))ᶜ.indicator (fun p => ‖incoming (u r) k p‖) q

/-- Both inequalities are strict, and concern the same earlier date r. -/
def Passing (u : ℝ → State) (η M : ℝ) (P Q : Rows) (k : Lattice) (t r : ℝ) : Prop :=
  M * Real.sqrt (length k * inputSquares (u r) k) < component u k t r ∧
  excluded u P Q k r < η * component u k t r

/-- Extend by zero including at the two endpoints of the receipt interval. -/
def integrand (u : ℝ → State) (s η M : ℝ) (P Q : Rows) (k : Lattice) (t r : ℝ) : ℝ :=
  if r ∈ Ioo s t ∧ Passing u η M P Q k t r then
    Real.exp (-(length k ^ 2) * (t-r)) * component u k t r else 0

def heatReceipt (u : ℝ → State) (s η M : ℝ) (P Q : Rows) (k : Lattice) (t : ℝ) : ℝ :=
  ∫ r, integrand u s η M P Q k t r

/-- P gives the preceding depth. The other eligibility test uses the
preceding stage at this depth, also at the earlier date. -/
def stage (u : ℝ → State) (s θ η M : ℝ) (P : Rows) : ℕ → Rows
  | 0 => fun _ => ∅
  | j+1 => fun t => {k | if j < RelayRank.cap (length k) then
      0 < ‖(u t).val k‖ ∧ θ * ‖(u t).val k‖ <
        heatReceipt u s η M P (stage u s θ η M P j) k t
    else k ∈ stage u s θ η M P j t}

def marked (u : ℝ → State) (s θ η M : ℝ) : ℕ → Rows
  | 0 => fun t => {k | 0 < ‖(u t).val k‖}
  | d+1 => fun t => {k | k ∈ stage u s θ η M (marked u s θ η M d) (RelayRank.cap (length k)) t}

/-- The last active test at positive depth. Depth zero tests occupancy alone. -/
def receipt (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (t : ℝ) (k : Lattice) : ℝ :=
  match d with
  | 0 => 0
  | d+1 => heatReceipt u s η M (marked u s θ η M d)
      (stage u s θ η M (marked u s θ η M d) (RelayRank.cap (length k) - 1)) k t

variable {u : ℝ → State} {s θ η M t b : ℝ} {k : Lattice} {d j : ℕ} {P Q : Rows}

theorem stage_step (active : j < RelayRank.cap (length k)) :
    k ∈ stage u s θ η M P (j+1) t ↔
      0 < ‖(u t).val k‖ ∧ θ * ‖(u t).val k‖ <
        heatReceipt u s η M P (stage u s θ η M P j) k t := by
  simp only [stage, mem_ofPred_eq, if_pos active]

theorem stage_min (u : ℝ → State) (s θ η M : ℝ) (P : Rows) (j : ℕ) (t : ℝ) (k : Lattice) :
    k ∈ stage u s θ η M P j t ↔
      k ∈ stage u s θ η M P (min j (RelayRank.cap (length k))) t := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases active : j < RelayRank.cap (length k)
    · rw [min_eq_left active]
    rw [min_eq_right (by omega : RelayRank.cap (length k) ≤ j+1)]
    rw [min_eq_right (le_of_not_gt active)] at ih
    simpa only [stage, mem_ofPred_eq, if_neg active] using ih

theorem marked_succ :
    k ∈ marked u s θ η M (d+1) t ↔
      0 < ‖(u t).val k‖ ∧ θ * ‖(u t).val k‖ < receipt u s θ η M (d+1) t k := by
  simp only [marked, mem_ofPred_eq, receipt, RelayRank.cap, Nat.add_sub_cancel]
  exact stage_step (Nat.lt_succ_self _)

theorem occupied (mem : k ∈ marked u s θ η M d t) : 0 < ‖(u t).val k‖ := by
  cases d with
  | zero => exact mem
  | succ d => exact (marked_succ.mp mem).1

theorem passed (hd : 0 < d) (mem : k ∈ marked u s θ η M d t) :
    θ * ‖(u t).val k‖ < receipt u s θ η M d t k := by
  cases d with
  | zero => omega
  | succ d => exact (marked_succ.mp mem).2

theorem earlier_of_pos (pos : 0 < heatReceipt u s η M P Q k t) :
    ∃ r ∈ Ioo s t, Passing u η M P Q k t r := by
  by_contra! no
  have vanish : integrand u s η M P Q k t = fun _ => 0 := by
    funext r
    exact if_neg fun h => no r h.1 h.2
  rw [heatReceipt, vanish, integral_zero] at pos
  exact lt_irrefl _ pos

theorem earlier (hθ : 0 ≤ θ) (mem : k ∈ marked u s θ η M (d+1) t) :
    ∃ r ∈ Ioo s t, Passing u η M (marked u s θ η M d)
      (stage u s θ η M (marked u s θ η M d) (RelayRank.cap (length k) - 1)) k t r :=
  earlier_of_pos ((mul_nonneg hθ (norm_nonneg _)).trans_lt (passed (Nat.succ_pos _) mem))

theorem after_start (hθ : 0 ≤ θ) (hd : 0 < d) (mem : k ∈ marked u s θ η M d t) : s < t := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨r,hr,_⟩ := earlier hθ mem
    exact hr.1.trans hr.2

theorem direction_norm (v : State) (k : Lattice) (hk : 0 < ‖v.val k‖) :
    ‖direction v k‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le), inv_mul_cancel₀ hk.ne']

/-- An actual passing date supplies an eligible pair with strictly
positive combined contribution. A split with equal inputs is silent. -/
theorem pair {r : ℝ} (occ : 0 < ‖(u t).val k‖) (hM : 0 ≤ M) (hη : η < 1)
    (pass : Passing u η M P Q k t r) :
    ∃ q ∈ eligible k (P r) (Q r), k-q ≠ q ∧
      0 < along (direction (u t) k) (combined (u r) (k-q) q) := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp [(u t).property.1.1] at occ
  have few : 32 * ((∅ : Finset Lattice).card : ℝ) ≤ (1 - η) ^ 2 * M ^ 2 * length k := by
    have hk' : 0 ≤ length k := norm_nonneg _
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  obtain ⟨q,hq,pos⟩ := SupplyLabels.outside hk (direction_norm _ _ occ).le hM hη pass.1
    pass.2.le (SupplyLabels.eligible_swap k (P r) (Q r)) ∅ few
  refine ⟨q, hq.1, ?_, pos⟩
  intro eq
  simp [combined, incoming, advectTerm, eq, (u r).property.1.2.2,
    projection, along] at pos

/-! ### Regularity on an attained prefix -/

variable {f : ℝ → Coeffs}

/-- Openness is relative to the interval on which the arc is given. -/
def OpenDates (s b : ℝ) (P : Rows) : Prop :=
  ∀ k, IsOpen {r : Icc s b | k ∈ P r}

private theorem row_cont (arc : Arc u f s b) (q : Lattice) :
    Continuous (fun r : Icc s b => (u r).val q) := by
  let get := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 q).comp PeriodicL2.unweight
  refine (continuousOn_iff_continuous_domRestrict (s := Icc s b)
    (f := fun r => (u r).val q)).mp ?_
  apply (get.continuous.comp_continuousOn arc.regular).congr
  intro r _
  exact (PeriodicL2.unweight_modes (E := hilbert3 (u r))
    (u r).property.1.1 (fun _ => rfl) q).symm

private theorem component_cont (arc : Arc u f s b) (k : Lattice) (t : ℝ) :
    ContinuousOn (component u k t) (Icc s b) := by
  have cm : ContinuousOn (fun r => mild (u r)) (Icc s b) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr arc.regular
  have c := (MildEquation.continuous_force k).comp_continuousOn cm
  have cb : ContinuousOn (fun r => bilinear (u r).val (u r).val k) (Icc s b) := by
    apply ((continuousOn_const (c := (length k ^ 3)⁻¹)).fun_smul c).congr
    intro r _
    simp only [Function.comp_apply, MildEquation.force_mode, raw_mild, PeriodicStability.weighted]
    by_cases hk : k = 0
    · simp [hk, (nonlinear_legal (u r)).1]
    exact (inv_smul_smul₀ (pow_ne_zero 3 (zero_lt_one.trans_le (frequency_gap hk)).ne') _).symm
  exact Complex.continuous_re.comp_continuousOn
    ((continuousOn_const (c := direction (u t) k)).inner (𝕜 := ℂ) cb)

private theorem excluded_measurable (arc : Arc u f s b)
    (p : OpenDates s b P) (q : OpenDates s b Q) (k : Lattice) :
    Measurable (fun r : Icc s b => excluded u P Q k r) := by
  apply Measurable.tsum (f := fun a (r : Icc s b) =>
    (eligible k (P r) (Q r))ᶜ.indicator (fun z => ‖incoming (u r) k z‖) a)
  intro a
  have eset : IsOpen {r : Icc s b | a ∈ eligible k (P r) (Q r)} :=
    ((p a).inter (p (k-a))).union ((q a).union (q (k-a)))
  have obs : Continuous (fun r : Icc s b => ‖incoming (u r) k a‖) :=
    continuousOn_iff_continuous_domRestrict.mp (incoming_cont arc k a).norm
  exact obs.measurable.indicator eset.measurableSet.compl

private theorem pass_measurable (arc : Arc u f s b)
    (p : OpenDates s b P) (q : OpenDates s b Q) (η M : ℝ) (k : Lattice) (t : ℝ) :
    MeasurableSet {r : Icc s b | Passing u η M P Q k t r} := by
  have ci : Measurable (fun r : Icc s b => inputSquares (u r) k) := by
    apply Measurable.tsum (f := fun a (r : Icc s b) =>
      profile 1 (u r).val a ^ 2 * ‖(u r).val (k-a)‖ ^ 2)
    intro a
    exact (((continuous_const.mul (row_cont arc a).norm).pow 2).mul
      ((row_cont arc (k-a)).norm.pow 2)).measurable
  have cb : Measurable (fun r : Icc s b => component u k t r) :=
    (continuousOn_iff_continuous_domRestrict.mp (component_cont arc k t)).measurable
  exact (measurableSet_lt (measurable_const.mul (measurable_const.mul ci).sqrt) cb).inter
    (measurableSet_lt (excluded_measurable arc p q k) (measurable_const.mul cb))

/-- Only the earlier eligibility masks vary with the integration variable.
Their relative openness suffices for measurability of the strict tests. -/
theorem integrable (arc : Arc u f s b) (p : OpenDates s b P) (q : OpenDates s b Q)
    (η M : ℝ) (k : Lattice) (ht : t ∈ Icc s b) :
    Integrable (integrand u s η M P Q k t) := by
  let A := {r | r ∈ Ioo s t ∧ Passing u η M P Q k t r}
  have sub : A ⊆ Icc s b := fun _ h => ⟨h.1.1.le, h.1.2.le.trans ht.2⟩
  have meas : MeasurableSet A := by
    have m : MeasurableSet ((Subtype.val : Icc s b → ℝ) ⁻¹' A) :=
      (measurable_subtype_coe measurableSet_Ioo).inter (pass_measurable arc p q η M k t)
    have image := (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr m
    rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_self_of_subset_left sub] at image
  have ci : ContinuousOn (fun r => Real.exp (-(length k ^ 2) * (t-r)) *
      component u k t r) (Icc s b) :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).mul (component_cont arc k t)
  have hi : IntegrableOn (fun r => Real.exp (-(length k ^ 2) * (t-r)) *
      component u k t r) (Icc s b) := ci.integrableOn_compact isCompact_Icc
  have eq : integrand u s η M P Q k t = A.indicator (fun r =>
      Real.exp (-(length k ^ 2) * (t-r)) * component u k t r) := by
    funext r
    by_cases hr : r ∈ A
    · rw [indicator_of_mem hr]
      exact if_pos hr
    rw [indicator_of_notMem hr]
    exact if_neg hr
  rw [eq]
  exact (integrable_indicator_iff meas).mpr (hi.mono_set sub)

theorem integrand_nonneg (hM : 0 ≤ M) (r : ℝ) :
    0 ≤ integrand u s η M P Q k t r := by
  unfold integrand
  split
  · rename_i h
    exact mul_nonneg (Real.exp_pos _).le ((mul_nonneg hM (Real.sqrt_nonneg _)).trans h.2.1.le)
  · exact le_rfl

/-- For nonnegative receipts, continuity where the reference integrand
is nonzero suffices. Clip nearby integrands by the reference integrand
to get an integrable majorant and a lower bound for each nearby receipt. -/
private theorem persists {F : Icc s b → ℝ → ℝ} {t : Icc s b} {g : Icc s b → ℝ}
    (int : ∀ y, Integrable (F y)) (nn : ∀ y r, 0 ≤ F y r)
    (cont : ∀ r, F t r ≠ 0 → Tendsto (fun y => F y r) (𝓝 t) (𝓝 (F t r)))
    (cg : ContinuousAt g t) (big : g t < ∫ r, F t r) :
    ∀ᶠ y in 𝓝 t, g y < ∫ r, F y r := by
  let cut (y : Icc s b) (r : ℝ) := min (F y r) (F t r)
  have hi (y) : Integrable (cut y) := (int y).inf (int t)
  have lim (r) : Tendsto (fun y => cut y r) (𝓝 t) (𝓝 (F t r)) := by
    by_cases h : F t r = 0
    · apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun y => (min_eq_right (h.trans_le (nn y r))).symm
    simpa only [min_self] using (cont r h).min (tendsto_const_nhds (x := F t r))
  have hc : Tendsto (fun y => ∫ r, cut y r) (𝓝 t) (𝓝 (∫ r, F t r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F t)
      (Eventually.of_forall fun y => (hi y).aestronglyMeasurable) ?_ (int t)
      (Eventually.of_forall lim)
    refine Eventually.of_forall fun y => Eventually.of_forall fun r => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ cut y r from le_min (nn y r) (nn t r))]
    exact min_le_right _ _
  filter_upwards [cg.tendsto.eventually_lt hc big] with y hy
  exact hy.trans_le (integral_mono (hi y) (int y) (fun r => min_le_left _ _))

private theorem active_cont (arc : Arc u f s b) {t : Icc s b} (occ : 0 < ‖(u t).val k‖)
    (r : ℝ) (active : integrand u s η M P Q k t r ≠ 0) :
    Tendsto (fun y : Icc s b => integrand u s η M P Q k y r) (𝓝 t)
      (𝓝 (integrand u s η M P Q k t r)) := by
  have h : r ∈ Ioo s (t : ℝ) ∧ Passing u η M P Q k t r := by
    by_contra no
    exact active (if_neg no)
  have row := (row_cont arc k).tendsto t
  have dir : Tendsto (fun y : Icc s b => direction (u y) k) (𝓝 t) (𝓝 (direction (u t) k)) :=
    (row.norm.inv₀ occ.ne').smul row
  have c : Tendsto (fun y : Icc s b => component u k y r) (𝓝 t) (𝓝 (component u k t r)) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (dir.inner (𝕜 := ℂ) (tendsto_const_nhds (x := bilinear (u r).val (u r).val k)))
  have ht := continuous_subtype_val.tendsto t
  have heat : Continuous (fun y : Icc s b => Real.exp (-(length k ^ 2) * ((y:ℝ)-r))) := by
    fun_prop
  rw [integrand, if_pos h]
  apply ((heat.tendsto t).mul c).congr'
  filter_upwards [tendsto_const_nhds.eventually_lt ht h.1.2,
    tendsto_const_nhds.eventually_lt c h.2.1,
    tendsto_const_nhds.eventually_lt (tendsto_const_nhds.mul c) h.2.2] with y hy h₁ h₂
  exact (if_pos (show r ∈ Ioo s (y:ℝ) ∧ Passing u η M P Q k y r from
    ⟨⟨h.1.1,hy⟩,h₁,h₂⟩)).symm

theorem stage_open (arc : Arc u f s b) (hM : 0 ≤ M) (p : OpenDates s b P)
    (θ η : ℝ) (j : ℕ) : OpenDates s b (stage u s θ η M P j) := by
  induction j with
  | zero =>
    intro k
    simp [stage]
  | succ j ih =>
    intro k
    by_cases active : j < RelayRank.cap (length k)
    · simp only [stage_step active]
      refine isOpen_iff_mem_nhds.mpr ?_
      intro t ht
      have co := (row_cont arc k).norm
      have keep := tendsto_const_nhds.eventually_lt (co.tendsto t) ht.1
      have pay := persists (F := fun y : Icc s b => integrand u s η M P (stage u s θ η M P j) k y)
        (fun y => integrable arc p ih η M k y.property)
        (fun y r => integrand_nonneg hM r) (active_cont arc ht.1)
        ((continuous_const.mul co).continuousAt) ht.2
      exact keep.and pay
    simp only [stage, mem_ofPred_eq, if_neg active]
    exact ih k

/-- The actual marked rows form relatively open sets of dates on any
attained arc. Neither endpoint of the arc has been omitted. -/
theorem marked_open (arc : Arc u f s b) (hM : 0 ≤ M) (θ η : ℝ) (d : ℕ) :
    OpenDates s b (marked u s θ η M d) := by
  induction d with
  | zero =>
    intro k
    exact isOpen_lt continuous_const (row_cont arc k).norm
  | succ d ih =>
    intro k
    exact stage_open arc hM ih θ η (RelayRank.cap (length k)) k

/-- Enlarging the relay set lowers the excluded absolute sum. -/
private theorem excluded_le {Q' : Rows} {r : ℝ} (sub : Q r ⊆ Q' r) :
    excluded u P Q' k r ≤ excluded u P Q k r := by
  have inc : eligible k (P r) (Q r) ⊆ eligible k (P r) (Q' r) := by
    intro a h
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl (sub h))
    · exact .inr (.inr (sub h))
  have sm := (incoming_sum (u r) k).summable.norm
  refine (sm.indicator (eligible k (P r) (Q' r))ᶜ).tsum_le_tsum ?_
    (sm.indicator (eligible k (P r) (Q r))ᶜ)
  intro a
  by_cases ha : a ∈ eligible k (P r) (Q' r)
  · rw [indicator_of_notMem (show a ∉ (eligible k (P r) (Q' r))ᶜ from fun h => h ha)]
    exact indicator_nonneg (fun _ _ => norm_nonneg _) _
  rw [indicator_of_mem (show a ∈ (eligible k (P r) (Q' r))ᶜ from ha),
    indicator_of_mem (show a ∈ (eligible k (P r) (Q r))ᶜ from fun h => ha (inc h))]

theorem heatReceipt_mono {Q' : Rows} (arc : Arc u f s b) (hM : 0 ≤ M)
    (p : OpenDates s b P) (q : OpenDates s b Q) (q' : OpenDates s b Q')
    (sub : ∀ r ∈ Icc s b, Q r ⊆ Q' r) (ht : t ∈ Icc s b) :
    heatReceipt u s η M P Q k t ≤ heatReceipt u s η M P Q' k t := by
  refine integral_mono (integrable arc p q η M k ht) (integrable arc p q' η M k ht) ?_
  intro r
  by_cases h : r ∈ Ioo s t ∧ Passing u η M P Q k t r
  · have hs := sub r ⟨h.1.1.le, h.1.2.le.trans ht.2⟩
    have good : Passing u η M P Q' k t r :=
      ⟨h.2.1, (excluded_le hs).trans_lt h.2.2⟩
    exact (if_pos h).trans_le (if_pos ⟨h.1,good⟩).symm.le
  exact (if_neg h).trans_le (integrand_nonneg hM r)

theorem stage_mono (arc : Arc u f s b) (hM : 0 ≤ M) (p : OpenDates s b P)
    (θ η : ℝ) (ht : t ∈ Icc s b) : Monotone (fun j => stage u s θ η M P j t) := by
  apply monotone_nat_of_le_succ
  intro j
  induction j generalizing t with
  | zero => exact empty_subset _
  | succ j ih =>
    intro k hk
    by_cases act : j+1 < RelayRank.cap (length k)
    · have prev := (stage_step (Nat.lt_trans (Nat.lt_succ_self j) act)).mp hk
      apply (stage_step act).mpr
      exact ⟨prev.1, prev.2.trans_le (heatReceipt_mono arc hM p (stage_open arc hM p θ η j)
        (stage_open arc hM p θ η (j+1)) (fun r hr => ih hr) ht)⟩
    simp only [stage, mem_ofPred_eq, if_neg act]
    exact hk

end
end APulso.RelayMarks
