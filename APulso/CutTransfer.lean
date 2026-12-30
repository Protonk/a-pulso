import APulso.CutFlow
import APulso.DonorTest

/-! At one attained state, resolve the net work of a finite cut by
destination. Internal transfers cancel in pairs. Each individual
transfer is integrable right up to the terminal date. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Finset MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

theorem edge_eq (v : State) (p q : Lattice) : edge v p q = 2 * Brocot.orderedWork v q p := rfl

theorem work_eq (v : State) (p : Lattice) : LineWork.work v p = 2 * Brocot.rowWork v p := rfl

theorem reverse (v : State) (p q : Lattice) : edge v p q = -edge v q p := by
  rw [edge_eq, edge_eq, Brocot.orderedWork_swap v p q, mul_neg]

theorem received (v : State) (q : Lattice) :
    HasSum (fun p => edge v p q) (LineWork.work v q) :=
  (Brocot.orderedWork_sum v q).mul_left 2

theorem sent (v : State) (p : Lattice) : HasSum (edge v p) (-LineWork.work v p) :=
  (received v p).neg.congr_fun fun q => reverse v p q

theorem internal (v : State) (F : Finset Lattice) :
    ∑ q ∈ F, ∑ p ∈ F, edge v p q = 0 := by
  have anti : (∑ q ∈ F, ∑ p ∈ F, edge v p q) = -(∑ q ∈ F, ∑ p ∈ F, edge v p q) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun q _ => reverse v p q
  linarith only [anti]

/-- The sum by destination counts just the edges from F to its
complement. It keeps the sign of each individual transfer. -/
theorem cross (v : State) (F : Finset Lattice) :
    HasSum (fun q => if q ∈ F then (0:ℝ) else ∑ p ∈ F, edge v p q) (out v F) := by
  let A (q : Lattice) := ∑ p ∈ F, edge v p q
  have total : HasSum A (out v F) := by
    rw [out, ← sum_neg_distrib]
    exact hasSum_sum (s := F) fun p _ => sent v p
  have inside : HasSum (fun q => if q ∈ F then A q else 0) (∑ q ∈ F, A q) := by
    simpa only [sum_ite_eq] using hasSum_sum (s := F) (fun q _ => hasSum_ite_eq q (A q))
  have eq : ∑ q ∈ F, A q = 0 := internal v F
  rw [eq] at inside
  have h := total.sub inside
  rw [sub_zero] at h
  exact h.congr_fun fun q => by by_cases hq : q ∈ F <;> simp [hq,A]

variable {u g : ℝ → State} {s T : ℝ}

theorem continuous (h : Run u g s T) (p q : Lattice) :
    ContinuousOn (fun t => edge (u t) p q) (Set.Ioo s T) := by
  intro r hr
  obtain ⟨t,rt,tt⟩ := exists_between hr.2
  have arc := h.arc t ⟨hr.1.le.trans rt.le,tt⟩
  have c : ContinuousOn (fun v => edge (u v) p q) (Set.Icc s t) :=
    ((OutputMass.row_cont arc.regular q).inner (𝕜 := ℝ)
      (FourierProducts.incoming_cont arc q p)).const_mul 2
  exact (c.continuousAt (Icc_mem_nhds hr.1 rt)).continuousWithinAt

/-- Neither an endpoint velocity nor a bound on the absolute sum
over infinitely many edges is used. -/
theorem edge_integrable (h : Run u g s T) (p q : Lattice) :
    IntervalIntegrable (fun t => edge (u t) p q) volume s T := by
  let B := Real.sqrt (RelayLate.reserve (u s) g s T)
  have bound : IntegrableOn (fun _ => 2 * (B * (length q * (B * B)))) (Set.Ioo s T) volume :=
    integrableOn_const measure_Ioo_lt_top.ne
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.lt.le]
  apply Integrable.mono' bound ((continuous h p q).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have cap := h.row (Set.Ioo_subset_Ico_self ht)
  have nn : 0 ≤ B := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs, edge, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans ?_) (by norm_num)
  refine mul_le_mul (cap q) ((ReturnQuota.at_output _ _ _).trans ?_) (norm_nonneg _) nn
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (cap p) (cap (q-p)) (norm_nonneg _) nn) (norm_nonneg _)

end
end APulso.CutFlow
