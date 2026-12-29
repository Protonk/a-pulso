import APulso.RelayArray
import APulso.RelayOmitted

/-! Clip the comparison iterates at the actual amplitude. The finite
maxima keep the comparison on the same dates and rows through each
active step of (54). -/

namespace APulso.RelayClip
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter MeasureTheory
open RelayArray RelayOmitted RelayMarks RelayRank SupplyBound
open RelayKernel (paid weight)
open scoped Classical
noncomputable section

variable {u g : ℝ → State} {f : ℝ → Coeffs} {s b t θ η M : ℝ}
  {y w : Arr} {d j m : ℕ} {k : Lattice}

private theorem left_nn (x : State) (A : Set Lattice) (a : Lattice) :
    0 ≤ missing x A a := by
  unfold missing
  split <;> simp

private theorem left_le (x : State) (A : Set Lattice) (a : Lattice) :
    missing x A a ≤ ‖x.val a‖ := by
  unfold missing
  split <;> simp

private theorem product (x : State) (A : Set Lattice) {v : Lattice → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (nn : ∀ k, 0 ≤ v k) (dom : ∀ k, v k ≤ C * ‖x.val k‖) (k : Lattice) :
    Summable (fun a => missing x A a * v (k - a)) ∧
    (∑' a, missing x A a * v (k - a)) ≤ C * energy x := by
  have h : HasSum (fun a => ‖x.val a‖ ^ 2) (energy x) := by
    simpa [profile, Brocot.energy_eq] using Brocot.squares x 0 (by decide)
  have H := (h.add ((Equiv.subLeft k).hasSum_iff.mpr h)).mul_left (C / 2)
  have le (a : Lattice) : missing x A a * v (k - a) ≤
      C / 2 * (‖x.val a‖ ^ 2 + ‖x.val (k - a)‖ ^ 2) := by
    refine (mul_le_mul (left_le ..) (dom _) (nn _) (norm_nonneg _)).trans ?_
    linarith only [mul_nonneg hc (sq_nonneg (‖x.val a‖ - ‖x.val (k - a)‖))]
  have sum := Summable.of_nonneg_of_le (fun a => mul_nonneg (left_nn ..) (nn _)) le H.summable
  exact ⟨sum, (hasSum_le le sum.hasSum H).trans_eq (by ring)⟩

private theorem product_sum (ht : t ∈ Icc s b) (hy : Controlled u s b y)
    (A : Set Lattice) (k : Lattice) :
    Summable (fun a => missing (u t) A a * y t (k - a)) := by
  obtain ⟨C, hc, dom⟩ := hy.dom
  exact (product (u t) A hc (hy.nn t ht) (dom t ht) k).1

private theorem missing_ae (arc : Arc u f s b) {Q : RelayMarks.Rows}
    (op : OpenDates s b Q) (a : Lattice) :
    AEStronglyMeasurable (fun v => missing (u v) (Q v) a) (volume.restrict (Icc s b)) :=
  (aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
    (missing_measurable arc op a)).aestronglyMeasurable

/-- Each row of the input to K is integrable on the full prefix and
on any of its initial intervals, including at frequency zero. -/
theorem conv_integrable (arc : Arc u f s b) (ht : t ∈ Icc s b)
    (hM : 0 ≤ M) (θ η : ℝ) (d : ℕ) {y : Arr} (hy : Controlled u s b y) (k : Lattice) :
    IntervalIntegrable (fun v => length k * ∑' a,
      missing (u v) (marked u s θ η M d v) a * y v (k - a)) volume s t := by
  apply IntervalIntegrable.const_mul
  obtain ⟨C, hc, dom⟩ := hy.dom
  have p := marked_open arc hM θ η d
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  apply IntegrableOn.mono_set _ (Icc_subset_Icc_right ht.2)
  apply Integrable.mono_nonneg
    (((RelayLate.energy_cont arc).const_mul C).integrableOn_compact isCompact_Icc)
  · exact AEStronglyMeasurable.tsum fun a => (missing_ae arc p a).mul (hy.meas (k - a))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact tsum_nonneg fun a => mul_nonneg (left_nn ..) (hy.nn v hv _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact (product (u v) _ hc (hy.nn v hv) (dom v hv) k).2

theorem K_nn (ht : t ∈ Icc s b) (hθ : θ < 1) (hη : 0 < η)
    (hy : Controlled u s b y) (M : ℝ) (d : ℕ) (k : Lattice) :
    0 ≤ K u s θ η M d y t k := by
  refine mul_nonneg (div_nonneg zero_le_two (mul_nonneg hη.le (sub_nonneg.mpr hθ.le))) ?_
  apply intervalIntegral.integral_nonneg ht.1
  intro v hv
  have mem : v ∈ Icc s b := Icc_subset_Icc_right ht.2 hv
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _)
    (tsum_nonneg fun _ => mul_nonneg (left_nn ..) (hy.nn v mem _)))

theorem K_mono (arc : Arc u f s b) (ht : t ∈ Icc s b) (hθ : θ < 1)
    (hM : 0 ≤ M) (hη : 0 < η) (d : ℕ) (hy : Controlled u s b y)
    (hw : Controlled u s b w) (le : ∀ v ∈ Icc s b, ∀ a, y v a ≤ w v a) (k : Lattice) :
    K u s θ η M d y t k ≤ K u s θ η M d w t k := by
  have c := (RelayKernel.continuous (length k) t).continuousOn (s := uIcc s t)
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two
    (mul_nonneg hη.le (sub_nonneg.mpr hθ.le)))
  apply intervalIntegral.integral_mono_on ht.1
    ((conv_integrable arc ht hM θ η d hy k).continuousOn_mul c)
    ((conv_integrable arc ht hM θ η d hw k).continuousOn_mul c)
  intro v hv
  have mem : v ∈ Icc s b := Icc_subset_Icc_right ht.2 hv
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (product_sum mem hy _ k).tsum_le_tsum
    (fun a => mul_le_mul_of_nonneg_left (le v mem _) (left_nn ..)) (product_sum mem hw _ k)

theorem K_add (arc : Arc u f s b) (ht : t ∈ Icc s b) (hM : 0 ≤ M) (θ η : ℝ)
    (d : ℕ) (hy : Controlled u s b y) (hw : Controlled u s b w) (k : Lattice) :
    K u s θ η M d (y + w) t k = K u s θ η M d y t k + K u s θ η M d w t k := by
  have c := (RelayKernel.continuous (length k) t).continuousOn (s := uIcc s t)
  unfold K paid
  rw [← mul_add, ← intervalIntegral.integral_add
    ((conv_integrable arc ht hM θ η d hy k).continuousOn_mul c)
    ((conv_integrable arc ht hM θ η d hw k).continuousOn_mul c)]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le ht.1] at hv
  have mem : v ∈ Icc s b := Icc_subset_Icc_right ht.2 hv
  have a := product_sum mem hy (marked u s θ η M d v) k
  have e := product_sum mem hw (marked u s θ η M d v) k
  simp only [Pi.add_apply, mul_add, a.tsum_add e]

private theorem K_scale (u : ℝ → State) (s θ η M : ℝ) (d : ℕ)
    (y : Arr) (t : ℝ) (k : Lattice) (c : ℝ) :
    K u s θ η M d (fun v a => c * y v a) t k = c * K u s θ η M d y t k := by
  unfold K paid
  rw [mul_left_comm c, ← intervalIntegral.integral_const_mul c]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  simp only [mul_left_comm _ c, tsum_mul_left]

private theorem paid_cont {l : ℝ} {D : ℝ → ℝ} (sb : s ≤ b)
    (h : IntervalIntegrable D volume s b) :
    ContinuousOn (fun t => paid s t l D) (Icc s b) := by
  have i := h.continuousOn_mul (RelayKernel.continuous l b).continuousOn
  have cp := intervalIntegral.continuousOn_primitive_interval (a := s) (b := b)
    (f := fun v => weight l b v * D v) (μ := volume) (by
      rw [uIcc_of_le sb]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le sb).mp i)
  rw [uIcc_of_le sb] at cp
  have cw : Continuous (fun t => weight l t b) := by unfold RelayKernel.weight; fun_prop
  apply (cw.continuousOn.mul cp).congr
  intro t _
  change paid s t l D = weight l t b * ∫ v in s..t, weight l b v * D v
  rw [paid, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  change weight l t v * D v = weight l t b * (weight l b v * D v)
  rw [← mul_assoc, RelayKernel.weight, RelayKernel.weight, RelayKernel.weight, ← Real.exp_add]
  ring_nf

theorem K_cont (arc : Arc u f s b) (hM : 0 ≤ M) (θ η : ℝ)
    (d : ℕ) (hy : Controlled u s b y) (k : Lattice) :
    ContinuousOn (fun t => K u s θ η M d y t k) (Icc s b) := by
  rcases le_or_gt s b with sb | bs
  · exact continuousOn_const.mul (paid_cont sb
      (conv_integrable arc (right_mem_Icc.mpr sb) hM θ η d hy k))
  rw [Icc_eq_empty_of_lt bs]
  exact continuousOn_empty _

/-- Stop the comparison at the actual amplitude on each step.
The outer stage counter continues at every key. -/
def z (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) : ℕ → Arr
  | 0 => field u
  | j+1 => fun t k => min (field u t k) (K u s θ η M d (z u s θ η M d j) t k)

private theorem z_le (u : ℝ → State) (s θ η M : ℝ) (d j : ℕ) (t : ℝ) (k : Lattice) :
    z u s θ η M d j t k ≤ ‖(u t).val k‖ := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact min_le_left _ _

theorem cont_z (arc : Arc u f s b) (hθ : θ < 1) (hM : 0 ≤ M) (hη : 0 < η)
    (d j : ℕ) : Controlled u s b (z u s θ η M d j) := by
  induction j with
  | zero => exact controlled_field arc
  | succ j ih =>
    refine ⟨fun t ht k => le_min (norm_nonneg _) (K_nn ht hθ hη ih M d k),
      ⟨1, zero_le_one, fun t _ k => (z_le u s θ η M d (j+1) t k).trans_eq (one_mul _).symm⟩,
      fun k => ?_⟩
    exact ((controlled_field arc).meas k).inf
      ((K_cont arc hM θ η d ih k).aestronglyMeasurable measurableSet_Icc)

private theorem cont_h (arc : Arc u f s b) (hM : 0 ≤ M) (θ η : ℝ) (d j : ℕ) :
    Controlled u s b (h u s θ η M d j) := by
  have p := marked_open arc hM θ η d
  exact ⟨fun _ _ _ => left_nn ..,
    ⟨1, zero_le_one, fun _ _ _ => (left_le ..).trans_eq (one_mul _).symm⟩,
    fun k => missing_ae arc (stage_open arc hM p θ η j) k⟩

private theorem scale {c : ℝ} (hc : 0 ≤ c) (hy : Controlled u s b y) :
    Controlled u s b (fun t k => c * y t k) := by
  obtain ⟨C, hn, dom⟩ := hy.dom
  exact ⟨fun t ht k => mul_nonneg hc (hy.nn t ht k),
    ⟨c * C, mul_nonneg hc hn, fun t ht k =>
      (mul_le_mul_of_nonneg_left (dom t ht k) hc).trans_eq (mul_assoc ..).symm⟩,
    fun k => aestronglyMeasurable_const.mul (hy.meas k)⟩

/-- The value remaining at the cap depends on the output key. -/
def r (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) : Arr :=
  fun t k => z u s θ η M d (cap (length k)) t k

theorem cont_r (arc : Arc u f s b) (hθ : θ < 1) (hM : 0 ≤ M) (hη : 0 < η)
    (d : ℕ) : Controlled u s b (r u s θ η M d) :=
  ⟨fun t ht k => (cont_z arc hθ hM hη d (cap (length k))).nn t ht k,
    ⟨1, zero_le_one, fun t _ k =>
      (z_le u s θ η M d (cap (length k)) t k).trans_eq (one_mul _).symm⟩,
    fun k => (cont_z arc hθ hM hη d (cap (length k))).meas k⟩

/-- Maximum over stages 1 through m, with zero included. -/
private def peak (a : ℕ → Arr) : ℕ → Arr
  | 0 => fun _ _ => 0
  | n+1 => fun t k => max (peak a n t k) (a (n+1) t k)

private theorem peak_nn (a : ℕ → Arr) (m : ℕ) (t : ℝ) (k : Lattice) : 0 ≤ peak a m t k := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact le_max_of_le_left ih

private theorem peak_meas (a : ℕ → Arr) (m : ℕ) (k : Lattice)
    (meas : ∀ j, AEStronglyMeasurable (fun t => a j t k) (volume.restrict (Icc s b))) :
    AEStronglyMeasurable (fun t => peak a m t k) (volume.restrict (Icc s b)) := by
  induction m with
  | zero => exact aestronglyMeasurable_const
  | succ m ih => exact ih.sup (meas (m+1))

private theorem peak_le {a : ℕ → Arr} {B : ℝ} (nn : 0 ≤ B)
    (each : ∀ j, j < m → a (j+1) t k ≤ B) : peak a m t k ≤ B := by
  induction m with
  | zero => exact nn
  | succ m ih =>
    exact max_le (ih fun j hj => each j (Nat.lt_succ_of_lt hj)) (each m (Nat.lt_succ_self m))

private theorem le_peak (a : ℕ → Arr) (t : ℝ) (k : Lattice) (pos : 0 < j) (le : j ≤ m) :
    a j t k ≤ peak a m t k := by
  induction m, le using Nat.le_induction with
  | base =>
    cases j with
    | zero => omega
    | succ j => exact le_max_right _ _
  | succ m _ ih => exact le_max_of_le_left ih

/-- The largest positive difference before or at the cap. At stage
zero both arrays equal the amplitude, so the difference is zero. -/
def P (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) : Arr :=
  fun t k => peak (fun j v a => h u s θ η M d j v a - z u s θ η M d j v a)
    (cap (length k)) t k

/-- A single finite maximum controls every scaled iterate through m. -/
def V (u : ℝ → State) (s θ η M : ℝ) (d m : ℕ) : Arr :=
  peak (fun j t k => 32 ^ j * z u s θ η M d j t k) m

theorem cont_P (arc : Arc u f s b) (hθ : θ < 1) (hM : 0 ≤ M) (hη : 0 < η)
    (d : ℕ) : Controlled u s b (P u s θ η M d) := by
  refine ⟨fun _ _ _ => peak_nn .., ⟨1, zero_le_one, ?_⟩, ?_⟩
  · intro t ht k
    rw [one_mul]
    apply peak_le (norm_nonneg _)
    intro j _
    exact (sub_le_self _ ((cont_z arc hθ hM hη d (j+1)).nn t ht k)).trans (left_le ..)
  intro k
  apply peak_meas
  intro j
  exact ((cont_h arc hM θ η d j).meas k).sub ((cont_z arc hθ hM hη d j).meas k)

theorem cont_V (arc : Arc u f s b) (hθ : θ < 1) (hM : 0 ≤ M) (hη : 0 < η)
    (d m : ℕ) : Controlled u s b (V u s θ η M d m) := by
  refine ⟨fun _ _ _ => peak_nn .., ⟨32 ^ m, by positivity, ?_⟩, ?_⟩
  · intro t ht k
    apply peak_le (by positivity)
    intro j hj
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 32) hj)
      (z_le u s θ η M d (j+1) t k) ((cont_z arc hθ hM hη d (j+1)).nn t ht k) (by positivity)
  intro k
  apply peak_meas
  intro j
  exact aestronglyMeasurable_const.mul ((cont_z arc hθ hM hη d j).meas k)

theorem r_le (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (t : ℝ) (k : Lattice)
    {m : ℕ} (le : cap (length k) ≤ m) :
    (32 : ℝ) ^ cap (length k) * r u s θ η M d t k ≤ V u s θ η M d m t k :=
  le_peak (fun j v a => 32 ^ j * z u s θ η M d j v a) t k (Nat.succ_pos _) le

/-- The same maximum controls every earlier scaled input. At stage
zero the field supplies that input. -/
theorem V_le (arc : Arc u f s b) (ht : t ∈ Icc s b) (hθ : θ < 1)
    (hM : 0 ≤ M) (hη : 0 < η) (d m : ℕ) (k : Lattice) :
    V u s θ η M d m t k ≤
      32 * K u s θ η M d (field u + V u s θ η M d m) t k := by
  have cv := cont_V arc hθ hM hη d m
  have sum := (controlled_field arc).add cv
  apply peak_le (mul_nonneg (by norm_num) (K_nn ht hθ hη sum M d k))
  intro j hj
  have le (v : ℝ) (hv : v ∈ Icc s b) (a : Lattice) :
      32 ^ j * z u s θ η M d j v a ≤ (field u + V u s θ η M d m) v a := by
    rcases j.eq_zero_or_pos with eq | pos
    · subst j
      rw [pow_zero, one_mul]
      exact le_add_of_nonneg_right (cv.nn v hv a)
    exact (le_peak (fun n t k => 32 ^ n * z u s θ η M d n t k) v a pos hj.le).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  have bound := K_mono arc ht hθ hM hη d
    (scale (show 0 ≤ (32 : ℝ) ^ j by positivity) (cont_z arc hθ hM hη d j)) sum le k
  rw [K_scale] at bound
  change 32 ^ (j+1) * z u s θ η M d (j+1) t k ≤ _
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (min_le_right _ _)
    (show 0 ≤ (32 : ℝ) ^ j by positivity)).trans bound) (by norm_num)

private theorem active_le (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (t : ℝ) (k : Lattice)
    (le : j ≤ cap (length k)) :
    h u s θ η M d j t k ≤ P u s θ η M d t k + z u s θ η M d j t k := by
  apply sub_le_iff_le_add.mp
  rcases j.eq_zero_or_pos with eq | pos
  · subst j
    rw [start]
    change ‖(u t).val k‖ - ‖(u t).val k‖ ≤ _
    rw [sub_self]
    exact peak_nn ..
  exact le_peak (fun n v a => h u s θ η M d n v a - z u s θ η M d n v a) t k pos le

theorem omitted_le (u : ℝ → State) (s θ η M : ℝ) (d : ℕ) (t : ℝ) (k : Lattice) :
    missing (u t) (marked u s θ η M (d+1) t) k ≤ P u s θ η M d t k + r u s θ η M d t k := by
  rw [← stop u s θ η M d t k le_rfl]
  exact active_le u s θ η M d t k le_rfl

private theorem h_le (arc : Arc u f s b) (ht : t ∈ Icc s b) (hθ : θ < 1)
    (hM : 0 ≤ M) (hη : 0 < η) (d j : ℕ) (k : Lattice) :
    h u s θ η M d j t k ≤
      (P u s θ η M d + r u s θ η M d + z u s θ η M d j) t k := by
  rcases le_total j (cap (length k)) with active | late
  · exact (active_le u s θ η M d t k active).trans
      (add_le_add (le_add_of_nonneg_right ((cont_r arc hθ hM hη d).nn t ht k)) le_rfl)
  rw [stop u s θ η M d t k late]
  exact (omitted_le u s θ η M d t k).trans
    (le_add_of_nonneg_right ((cont_z arc hθ hM hη d j).nn t ht k))

theorem free_nn (u g : ℝ → State) (ht : t ∈ Icc s b)
    (hθ : θ < 1) (hM : 0 ≤ M) (k : Lattice) : 0 ≤ free u g s θ M t k := by
  refine mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hθ.le))
    (add_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ?_)
  exact intervalIntegral.integral_nonneg ht.1 fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (add_nonneg (norm_nonneg _)
      (mul_nonneg hM (Real.sqrt_nonneg _)))

/-- Clipping cannot increase the positive part of the difference in
(55). If clipping occurs, the next omitted amplitude already lies below
the field. Otherwise the two copies of K applied to z cancel exactly. -/
theorem P_le (arc : Arc u (fun v => (g v).val) s b)
    (cg : ContinuousOn (fun v => hilbert3 (g v)) (Icc s b)) (ht : t ∈ Icc s b)
    (hθ : θ < 1) (hM : 0 ≤ M) (hη : 0 < η) (d : ℕ) (k : Lattice) :
    P u s θ η M d t k ≤
      free u g s θ M t k + K u s θ η M d (P u s θ η M d + r u s θ η M d) t k := by
  have sum := (cont_P arc hθ hM hη d).add (cont_r arc hθ hM hη d)
  have nn := add_nonneg (free_nn u g ht hθ hM k) (K_nn ht hθ hη sum M d k)
  apply peak_le nn
  intro j active
  change h u s θ η M d (j+1) t k - min (field u t k)
    (K u s θ η M d (z u s θ η M d j) t k) ≤ _
  rcases le_total (field u t k) (K u s θ η M d (z u s θ η M d j) t k) with clip | normal
  · rw [min_eq_left clip]
    exact (sub_nonpos.mpr (left_le ..)).trans nn
  rw [min_eq_right normal, sub_le_iff_le_add]
  have cz := cont_z arc hθ hM hη d j
  have le := K_mono arc ht hθ hM hη d (cont_h arc hM θ η d j) (sum.add cz)
    (fun v hv a => h_le arc hv hθ hM hη d j a) k
  rw [K_add arc ht hM θ η d sum cz k] at le
  rw [add_assoc]
  exact (RelayOmitted.step arc cg ht hθ hM hη d active).trans (add_le_add le_rfl le)

end
end APulso.RelayClip
