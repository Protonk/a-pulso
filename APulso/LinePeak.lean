import APulso.LineSupply
import APulso.LineMotion
import APulso.LineBudget
import APulso.LineScale

/-! A summable majorant, one number per dyadic band, for the
attained row peaks. Neither the key nor the date of a peak has to
agree with the choice made in any other band. -/

namespace APulso.LinePeak
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Set MeasureTheory LineSupply LineScale TerminalRows
noncomputable section

variable {u g : ℝ → State} {s t T G : ℝ} {n : ℕ} {p : Lattice}

/-- The common energy bound is M and the force is bounded in H³ by G. -/
def bill (u : ℝ → State) (s T M G : ℝ) (n : ℕ) :=
  (1/4 : ℝ)^n * (‖hilbert3 (u s)‖^2 + 2*(T-s)*G^2) +
    (32*M) * ((2:ℝ)^(2*n) * ∫ r in s..T, high n (u r))

private theorem drive (v w : State) {M : ℝ} (energy_le : energy v ≤ M)
    (bound : ‖hilbert3 w‖ ≤ G)
    (lo : (2:ℝ)^n ≤ length p)
    (nl : ‖bilinear v.val v.val p‖ ^ 2 ≤ 16 * (2:ℝ)^(2*n) * energy v * high n v) :
    ‖bilinear v.val v.val p + w.val p‖ ^ 2 ≤
      2 * (1/4:ℝ)^n * G^2 + (32*M*(2:ℝ)^(2*n)) * high n v := by
  have control : ‖w.val p‖ ^ 2 ≤ (1/4:ℝ)^n * G^2 := by
    have hp : 1 ≤ length p := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans lo
    apply (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (n := 2) hp)).trans
    exact (dyadic_row_bound_h3 lo w).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) bound _) (by positivity))
  have paid := nl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left energy_le (by positivity)) (high_nn n v))
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  linarith only [control,paid,sq_nonneg (‖bilinear v.val v.val p‖ - ‖w.val p‖)]

private theorem integrate (h : Run u g s T) (ht : t ∈ Ico s T)
    (force : ∀ r ∈ Icc s T, ‖hilbert3 (g r)‖ ≤ G)
    (lo : (2:ℝ)^n ≤ length p)
    (source : ∀ r ∈ Icc s t,
      ‖bilinear (u r).val (u r).val p‖ ^ 2 ≤
        16 * (2:ℝ)^(2*n) * energy (u r) * high n (u r))
    (int : IntervalIntegrable (fun r => high n (u r)) volume s T)
    (payment : length p ^ 2 * ‖(u t).val p‖ ^ 2 ≤ length p ^ 2 * ‖(u s).val p‖ ^ 2 +
      ∫ r in s..t, ‖bilinear (u r).val (u r).val p + (g r).val p‖ ^ 2) :
    (2:ℝ)^(2*n) * ‖(u t).val p‖^2 ≤ bill u s T (RelayLate.reserve (u s) g s T) G n := by
  let M := RelayLate.reserve (u s) g s T
  have nn : 0 ≤ M := (sq_nonneg _).trans (h.energy_le ht)
  let A := 2 * (1/4:ℝ)^n * G^2
  let B := 32*M*(2:ℝ)^(2*n)
  have arc := h.arc t ht
  have left := ((PairDuhamel.nonlinear_cont arc p).add
    (OutputMass.row_cont (h.force3.mono (Icc_subset_Icc_right ht.2.le)) p)).norm.pow 2
  have right : IntervalIntegrable (fun r => high n (u r)) volume s t :=
    (high_cont arc n).intervalIntegrable_of_Icc ht.1
  have sub : Icc s t ⊆ Icc s T := Icc_subset_Icc_right ht.2.le
  have cmp : (∫ r in s..t, ‖bilinear (u r).val (u r).val p + (g r).val p‖ ^ 2) ≤
      ∫ r in s..t, A + B * high n (u r) := by
    apply intervalIntegral.integral_mono_on ht.1 (left.intervalIntegrable_of_Icc ht.1)
      (intervalIntegrable_const.add (right.const_mul B))
    intro r hr
    exact drive _ _ (h.energy_le ⟨hr.1,hr.2.trans_lt ht.2⟩) (force r (sub hr)) lo (source r hr)
  rw [intervalIntegral.integral_add intervalIntegrable_const (right.const_mul B),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at cmp
  have grow := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2.le
    (Filter.Eventually.of_forall fun r => high_nn n (u r)) int
  have cap := cmp.trans (add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2.le s) (by unfold A; positivity))
    (mul_le_mul_of_nonneg_left grow (by unfold B; positivity)))
  rw [mul_comm 2 n,pow_mul]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) lo 2) (sq_nonneg _)).trans
  apply payment.trans
  apply (add_le_add (dyadic_row_bound_h3 lo (u s)) cap).trans_eq
  unfold A B M bill
  ring

/-- The number at each band controls every attained row there,
even when each band is measured on a different closed prefix. -/
theorem envelope (h : Run u g s T) (force : ∀ r ∈ Icc s T, ‖hilbert3 (g r)‖ ≤ G) :
    Envelope u s T (bill u s T (RelayLate.reserve (u s) g s T) G) := by
  let M := RelayLate.reserve (u s) g s T
  have nn : 0 ≤ M := (sq_nonneg _).trans (h.energy_le (show s ∈ Ico s T from ⟨le_rfl,h.lt⟩))
  refine ⟨fun n => ?_,?_,fun t ht n p lo hi => ?_⟩
  · have nonneg : 0 ≤ ∫ r in s..T, high n (u r) :=
      intervalIntegral.integral_nonneg h.lt.le fun _ _ => high_nn _ _
    have pos := sub_pos.mpr h.lt
    change 0 ≤ bill u s T M G n
    unfold bill
    positivity
  · exact ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right
      (‖hilbert3 (u s)‖^2 + 2*(T-s)*G^2)).add ((LineBudget.summable h).mul_left (32*M))
  · exact integrate h ht force lo (fun r _ => nonlinear n (u r) p lo hi)
      (LineBudget.integrable h n)
      (LineMotion.payment (h.arc t ht) ht.1 (h.force.mono (Icc_subset_Icc_right ht.2.le)) p)

theorem exists_envelope (h : Run u g s T) :
    ∃ d : ℕ → ℝ, Envelope u s T d := by
  obtain ⟨G,cap⟩ := isCompact_Icc.bddAbove_image h.force3.norm
  exact ⟨_,envelope h (G := G) fun r hr => cap (mem_image_of_mem _ hr)⟩

end
end APulso.LinePeak
