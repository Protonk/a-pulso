import APulso.HeatOverlap
import APulso.TimeSize
import APulso.PairDuhamel
import APulso.MovingExcess
import Toromi.GlobalControlSymbol

/-! Use the actual nonlinear coefficient at each output, after summing
all incoming vectors. The heat rate belongs to the output key. -/

namespace APulso.OutputMass
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.PeriodicL2 Set MeasureTheory Finset
open PairDuhamel
noncomputable section

variable {s b t H : ℝ} {u g : ℝ → State}

/-- The harmless positive rate at zero acts on the mean-zero row. -/
def rate (k : Lattice) := max 1 (length k ^ 2)

theorem pos (k : Lattice) : 0 < rate k := zero_lt_one.trans_le (le_max_left _ _)

def gamma (v : State) (F : Finset Lattice) :=
  ∑ k ∈ F, ‖bilinear v.val v.val k‖ / rate k

def input (u g : ℝ → State) (k : Lattice) (t : ℝ) :=
  (‖nonlinear u t k‖ + ‖(g t).val k‖) / rate k

def part (v : State) (F : Finset Lattice) := ∑ k ∈ F, ‖v.val k‖

theorem part_le (v : State) (F : Finset Lattice) : part v F ≤ wiener v.val :=
  (summable_masses v.property.1.1
    (lower_order v.property.1.1 (by decide : 3 ≤ 5) v.property.2)).2.1.sum_le_tsum F
      (fun _ _ => norm_nonneg _)

theorem gamma_nn (v : State) (F : Finset Lattice) : 0 ≤ gamma v F :=
  sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (pos k).le

theorem gamma_le (v : State) (F : Finset Lattice) : gamma v F ≤ wiener v.val ^ 2 / 2 := by
  obtain ⟨sm,cap⟩ := wiener_self v
  refine le_trans (sum_le_sum fun k _ => ?_)
    ((sm.sum_le_tsum F (fun _ _ =>
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))).trans cap)
  by_cases hk : k = 0
  · simp [hk, (Brocot.nonlinear_legal v).1]
  have h := frequency_gap hk
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀
    (zero_lt_one.trans_le h) ((show length k ≤ length k ^ 2 by nlinarith).trans
      (le_max_right _ _))) (norm_nonneg _)

theorem input_le (u g : ℝ → State) (F : Finset Lattice) (t : ℝ) :
    (∑ k ∈ F, input u g k t) ≤ gamma (u t) F + wiener (g t).val := by
  simp only [input, PairDuhamel.nonlinear, add_div, sum_add_distrib, gamma]
  exact add_le_add le_rfl (le_trans (sum_le_sum fun k _ =>
    div_le_self (norm_nonneg _) (le_max_left _ _)) (part_le _ F))

theorem row_cont (h : ContinuousOn (fun t => hilbert3 (u t)) (Icc s b)) (k : Lattice) :
    ContinuousOn (fun t => (u t).val k) (Icc s b) := by
  let get := (lp.evalCLM ℝ (fun _ : Lattice => CVec) 2 k).comp unweight
  apply (get.continuous.comp_continuousOn h).congr
  intro t _
  exact (unweight_modes (E := hilbert3 (u t)) (u t).property.1.1 (fun _ => rfl) k).symm

theorem gamma_cont {f : ℝ → Coeffs} (hu : Arc u f s b) (F : Finset Lattice) :
    ContinuousOn (fun t => gamma (u t) F) (Icc s b) :=
  continuousOn_finsetSum F fun k _ => (nonlinear_cont hu k).norm.div_const _

theorem input_cont (hu : Arc u (fun t => (g t).val) s b)
    (hg : ContinuousOn (fun t => hilbert3 (g t)) (Icc s b)) (k : Lattice) :
    ContinuousOn (input u g k) (Icc s b) :=
  ((nonlinear_cont hu k).norm.add (row_cont hg k).norm).div_const _

/-- No change of trajectory is involved in splitting the integral. -/
theorem row (hu : Arc u (fun t => (g t).val) s b)
    (hg : ContinuousOn (fun t => hilbert3 (g t)) (Icc s b)) (ht : t ∈ Icc s b) (k : Lattice) :
    (u t).val k = Real.exp (-rate k * (t-s)) • (u s).val k +
      ∫ v in s..t, Real.exp (-rate k * (t-v)) • (nonlinear u v k + (g v).val k) := by
  let w v := Real.exp (-rate k * (t-v))
  let z v := (u v).val k
  let D v := nonlinear u v k + (g v).val k
  have cw : ContinuousOn w (Icc s t) := by unfold w; fun_prop
  have cz := (row_cont hu.regular k).mono (Icc_subset_Icc_right ht.2)
  have cD : ContinuousOn D (Icc s t) :=
    ((nonlinear_cont hu k).add (row_cont hg k)).mono (Icc_subset_Icc_right ht.2)
  have d (v) (hv : v ∈ Ioo s t) :
      HasDerivWithinAt (fun x => w x • z x) (w v • D v) (Ioi v) v := by
    have dw : HasDerivAt w (w v * rate k) v := by
      simpa [w] using (((hasDerivAt_id' v).const_sub t).const_mul (-rate k)).exp
    apply (dw.hasDerivWithinAt.smul
      (hu.equation v ⟨hv.1.le,hv.2.trans_le ht.2⟩ k)).Ioi_of_Ici.congr_deriv
    have eq : rate k • z v = length k ^ 2 • z v := by
      by_cases hk : k = 0
      · simp [z, hk, (u v).property.1.1]
      rw [rate, max_eq_right (one_le_pow₀ (frequency_gap hk))]
    rw [mul_smul, eq]
    simp only [D, PairDuhamel.nonlinear, vectorField, PeriodicStability.laplacian, one_smul, z]
    module
  have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (cw.fun_smul cz) d ((cw.fun_smul cD).intervalIntegrable_of_Icc ht.1)
  change z t = w s • z s + ∫ v in s..t, w v • D v
  rw [eq, show w t = 1 by simp [w], one_smul, add_sub_cancel]

theorem row_bound (hu : Arc u (fun t => (g t).val) s b)
    (hg : ContinuousOn (fun t => hilbert3 (g t)) (Icc s b)) (ht : t ∈ Icc s b) (k : Lattice) :
    ‖(u t).val k‖ ≤ ‖(u s).val k‖ + HeatOverlap.response (rate k) s (input u g k) t := by
  rw [row hu hg ht]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (pos k).le) (sub_nonneg.mpr ht.1)))
  unfold HeatOverlap.response
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1
  · refine MeasureTheory.ae_of_all _ fun v _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, input, mul_comm (rate k),
      mul_assoc, mul_div_cancel₀ _ (pos k).ne']
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.exp_pos _).le
  · have cw : Continuous (fun v => rate k * Real.exp (-rate k * (t-v))) := by fun_prop
    exact (cw.continuousOn.mul ((input_cont hu hg k).mono
      (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1

theorem mass_bound (hu : Arc u (fun t => (g t).val) s b)
    (hg : ContinuousOn (fun t => hilbert3 (g t)) (Icc s b)) (ht : t ∈ Icc s b)
    (F : Finset Lattice) :
    part (u t) F ≤ wiener (u s).val +
      ∑ k ∈ F, HeatOverlap.response (rate k) s (input u g k) t := by
  have le := sum_le_sum (s := F) fun k _ => row_bound hu hg ht k
  rw [sum_add_distrib] at le
  exact le.trans (add_le_add (part_le _ _) le_rfl)

open TimeSize

private theorem mass_cont (hg : ContinuousOn (fun t => hilbert3 (g t)) (Icc s b)) :
    ContinuousOn (fun t => wiener (g t).val) (Icc s b) :=
  (path_masses hg (fun t _ => (g t).property.1.1) (fun _ _ _ => rfl)).2.1

private theorem input_nn (u g : ℝ → State) (k : Lattice) (t : ℝ) : 0 ≤ input u g k t :=
  div_nonneg (by positivity) (pos k).le

theorem finite_bound (hu : Arc u (fun t => (g t).val) s b)
    (hg : ContinuousOn (fun t => hilbert3 (g t)) (Icc s b)) (sb : s ≤ b)
    (F : Finset Lattice) :
    size s b (fun t => part (u t) F) ≤ Real.sqrt (b-s) * wiener (u s).val +
      2 * (size s b (fun t => gamma (u t) F) + size s b (fun t => wiener (g t).val)) := by
  let x t := ∑ k ∈ F, input u g k t
  let y t := ∑ k ∈ F, HeatOverlap.response (rate k) s (input u g k) t
  let a := wiener (u s).val
  have ca : ContinuousOn (fun _ => a) (Icc s b) := continuousOn_const
  have cx : ContinuousOn x (Icc s b) := continuousOn_finsetSum F fun k _ => input_cont hu hg k
  have cy : ContinuousOn y (Icc s b) :=
    continuousOn_finsetSum F fun k _ => HeatOverlap.response_cont sb _ (input_cont hu hg k)
  have cp : ContinuousOn (fun t => part (u t) F) (Icc s b) :=
    continuousOn_finsetSum F fun k _ => (row_cont hu.regular k).norm
  have cap : size s b y ≤ 2 * size s b x := by
    have sq : (∫ t in s..b, y t ^ 2) ≤ 4 * ∫ t in s..b, x t ^ 2 :=
      HeatOverlap.square sb F (fun k _ => pos k) (fun k _ => input_cont hu hg k)
        (fun k _ t _ => input_nn u g k t)
    have h := Real.sqrt_le_sqrt sq
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at h
    exact h
  have cg := gamma_cont hu F
  have cf := mass_cont hg
  have a0 : 0 ≤ a := tsum_nonneg fun _ => norm_nonneg _
  refine (TimeSize.mono sb cp (ca.fun_add cy)
    (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (fun _ ht => mass_bound hu hg ht F)).trans ?_
  refine (triangle sb ca cy).trans (add_le_add (TimeSize.const sb a0).le (cap.trans ?_))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (TimeSize.mono sb cx (cg.fun_add cf)
    (fun t _ => sum_nonneg fun k _ => input_nn u g k t)
    (fun t _ => input_le u g F t)).trans (triangle sb cg cf)

open Filter Toromi.Lifetime
open scoped Topology

variable {a : State}

def allowance (a : State) (g : ℝ → State) (s H : ℝ) :=
  Real.sqrt (H-s) * wiener a.val + 2 * size s H (fun t => wiener (g t).val)

theorem size_restrict {x : ℝ → ℝ} (cx : ContinuousOn x (Icc s H)) (hb : b ∈ Icc s H) :
    size s b x ≤ size s H x :=
  Real.sqrt_le_sqrt (intervalIntegral.integral_mono_interval le_rfl hb.1 hb.2
    (ae_of_all _ (fun _ => sq_nonneg _))
    ((cx.fun_pow 2).intervalIntegrable_of_Icc (hb.1.trans hb.2)))

/-- The same finite set of outputs suffices before any further tests
of its nonlinear coefficients. -/
theorem one_set (hs : s ∈ Icc 0 H)
    (hg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (hb : b ∈ Icc s H) (hu : Arc u (fun t => (g t).val) s b)
    (init : u s = a) {η : ℝ} (small : 0 < η) :
    ∃ F : Finset Lattice, size s b (fun t => wiener (u t).val) <
      allowance a g s H + 2 * size s b (fun t => gamma (u t) F) + η := by
  have conv : Tendsto (fun F => size s b (fun t => part (u t) F)) atTop
      (𝓝 (size s b (fun t => wiener (u t).val))) :=
    (HeatCredit.present_limit hu hb.1).sqrt
  obtain ⟨F,hF⟩ := (conv.eventually (lt_mem_nhds (sub_lt_self _ small))).exists
  refine ⟨F, ?_⟩
  have cg := (Primitive.continuous3 hg).mono (Icc_subset_Icc_left hs.1)
  have le := finite_bound hu (cg.mono (Icc_subset_Icc_right hb.2)) hb.1 F
  rw [init] at le
  have up := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show b - s ≤ H - s by linarith only [hb.2]))
    (show 0 ≤ wiener a.val from tsum_nonneg fun _ => norm_nonneg _)
  unfold allowance
  linarith only [hF, le, up, size_restrict (mass_cont cg) hb]

def Budget (a : State) (g : ℝ → State) (s H K : ℝ) : Prop :=
  ∀ b ∈ Icc s H, ∀ u : ℝ → State, u s = a → Arc u (fun t => (g t).val) s b →
    ∀ F, size s b (fun t => gamma (u t) F) ≤ K

theorem budget_of_arrival (hu : Arc u (fun t => (g t).val) s H) (init : u s = a) :
    Budget a g s H (size s H (fun t => wiener (u t).val ^ 2 / 2)) := by
  intro b hb v hv arc F
  have same := arc.unique (hu.restrict le_rfl hb.2) (hv.trans init.symm)
  have c := ((mass_cont hu.regular).fun_pow 2).div_const 2
  refine le_trans ?_ (size_restrict c hb)
  apply TimeSize.mono hb.1 (gamma_cont arc F) (c.mono (Icc_subset_Icc_right hb.2))
    (fun _ _ => gamma_nn _ _)
  intro t ht
  simpa only [same ht] using gamma_le (v t) F

theorem costly_of_miss (hs : s ∈ Icc 0 H)
    (hg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (miss : ¬ ∃ u, u s = a ∧ Arc u (fun t => (g t).val) s H) (K : ℝ) :
    ∃ b ∈ Ico s H, ∃ u : ℝ → State, u s = a ∧ Arc u (fun t => (g t).val) s b ∧
      ∃ F, K < size s b (fun t => gamma (u t) F) := by
  obtain ⟨b,hb,u,init,hu,big⟩ :=
    HeatCredit.large_action hs hg miss ((allowance a g s H + 2*K + 1)^2)
  obtain ⟨F,hF⟩ := one_set hs hg ⟨hb.1,hb.2.le⟩ hu init zero_lt_one
  refine ⟨b,hb,u,init,hu,F,?_⟩
  have bound := Real.lt_sqrt_of_sq_lt big
  unfold TimeSize.size at hF ⊢
  linarith only [bound,hF]

/-- Test the forced endpoint with constant one. All cancellations have
already occurred in the bilinear coefficient used by gamma. -/
theorem reached_iff (hs : s ∈ Icc 0 H)
    (hg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) (a : State) :
    0 < forcedValue g s H (fun _ => 1) a ↔ ∃ K, Budget a g s H K := by
  rw [forcedValue_pos_iff hs.2]
  constructor
  · rintro ⟨u,init,hu⟩
    exact ⟨_,budget_of_arrival hu init⟩
  rintro ⟨K,cap⟩
  by_contra miss
  obtain ⟨b,hb,u,init,hu,F,big⟩ := costly_of_miss hs hg miss K
  exact big.not_ge (cap b ⟨hb.1,hb.2.le⟩ u init hu F)

/-- After the finite outputs are fixed, remove any continuous allowance
of bounded time size. The excess above a fraction of the instantaneous
Wiener mass is still required on that same set. -/
theorem reserve (hs : s ∈ Icc 0 H)
    (hg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (hb : b ∈ Icc s H) (hu : Arc u (fun t => (g t).val) s b)
    (init : u s = a) {η : ℝ} (small : 0 < η) :
    ∃ F : Finset Lattice, ∀ (α : ℝ), 0 ≤ α → ∀ D : ℝ → ℝ, ContinuousOn D (Icc s b) →
      (1/2-α) * size s b (fun t => wiener (u t).val) <
        size s b (fun t => max (gamma (u t) F - α * wiener (u t).val - D t) 0) +
          size s b D + (allowance a g s H + η)/2 := by
  obtain ⟨F,hF⟩ := one_set hs hg hb hu init small
  refine ⟨F, fun α hα D cD => ?_⟩
  let W t := wiener (u t).val
  let J t := max (gamma (u t) F - α * W t - D t) 0
  have cw : ContinuousOn W (Icc s b) := mass_cont hu.regular
  have cg := gamma_cont hu F
  have cj : ContinuousOn J (Icc s b) :=
    ((cg.sub (cw.const_mul α)).sub cD).sup continuousOn_const
  have le := TimeSize.mono hb.1 cg ((cj.fun_add cD).fun_add (cw.const_mul α))
    (fun _ _ => gamma_nn _ _) (fun t _ => by
      unfold J
      linarith only [le_max_left (gamma (u t) F - α * W t - D t) 0])
  have scale : size s b (fun t => α * W t) = α * size s b W := by
    unfold TimeSize.size
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]
  have all := le.trans (triangle hb.1 (cj.fun_add cD) (cw.const_mul α))
  rw [scale] at all
  change (1/2-α) * size s b W < size s b J + _ + _
  change size s b W < _ at hF
  linarith only [hF, all, triangle hb.1 cj cD]

/-- The prefix and the set of outputs come before the choice of D.
In particular a miss cannot be confined to one exceptional date. -/
theorem costly_excess (hs : s ∈ Icc 0 H)
    (hg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (miss : ¬ ∃ u, u s = a ∧ Arc u (fun t => (g t).val) s H)
    {α : ℝ} (nn : 0 ≤ α) (lt : α < 1/2) (C K : ℝ) :
    ∃ b ∈ Ico s H, ∃ u : ℝ → State, u s = a ∧ Arc u (fun t => (g t).val) s b ∧
      ∃ F, ∀ D : ℝ → ℝ, ContinuousOn D (Icc s b) → size s b D ≤ C →
        K < size s b (fun t => max (gamma (u t) F - α * wiener (u t).val - D t) 0) := by
  let A := K + C + (allowance a g s H + 1)/2
  obtain ⟨b,hb,u,init,hu,big⟩ := HeatCredit.large_action hs hg miss ((A/(1/2-α))^2)
  obtain ⟨F,excess⟩ := reserve hs hg ⟨hb.1,hb.2.le⟩ hu init zero_lt_one
  refine ⟨b,hb,u,init,hu,F,fun D cD cap => ?_⟩
  have lo : A < (1/2-α) * size s b (fun t => wiener (u t).val) :=
    (div_lt_iff₀' (sub_pos.mpr lt)).mp (Real.lt_sqrt_of_sq_lt big)
  unfold A at lo
  linarith only [excess α nn D cD, cap, lo]

end
end APulso.OutputMass
