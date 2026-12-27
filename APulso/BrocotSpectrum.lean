import APulso.Brocot
import APulso.BrocotRate
import APulso.SlowMode

/-! Sum the refinements in three coordinate directions. Translations
are in turns, while Toromi uses angles. Divide squared slopes by (2π)². -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Set Filter Topology
noncomputable section

def weight (n : ℕ) (k : Lattice) : ℝ :=
  (∑ j : Fin 3, cost n (2 * Real.pi * vector k j)) / (2 * Real.pi)^2

private theorem full (k : Lattice) :
    (∑ j : Fin 3, (2 * Real.pi * vector k j)^2) / (2 * Real.pi)^2 = length k ^ 2 := by
  simp only [mul_pow,← Finset.mul_sum,length,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  field_simp

theorem weight_bounds (n : ℕ) (k : Lattice) : 0 ≤ weight n k ∧ weight n k ≤ length k ^ 2 := by
  refine ⟨div_nonneg (Finset.sum_nonneg (fun _ _ => cost_nonneg _ _)) (sq_nonneg _),?_⟩
  rw [← full k]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => cost_le _ _) (sq_nonneg _)

def Q (n : ℕ) (v : State) := meter (weight n) v

theorem Q_zero (v : State) : Q 0 v = 0 := by
  simp [Q,meter,weight,Fin.sum_univ_three,vector,periodic_root]

theorem capture (M : ℕ) {k : Lattice} (hk : k ∈ cube M) :
    length k ^ 2 ≤ 4 * weight (2*M) k := by
  have hk' := (mem_cube k M).mp hk
  simp only [radius,max_le_iff] at hk'
  have bound (j : Fin 3) : |vector k j| ≤ M := by
    have coord (i : ℤ) (hi : i.natAbs ≤ M) : |(i : ℝ)| ≤ M := by
      simpa using (Nat.cast_le (α := ℝ)).mpr hi
    fin_cases j
    · exact coord _ hk'.1
    · exact coord _ hk'.2.1
    · exact coord _ hk'.2.2
  rw [← full k,weight,← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro j _
  linarith only [cost_capture M _ (bound j)]

theorem Q_nonneg (n : ℕ) (v : State) : 0 ≤ Q n v :=
  tsum_nonneg fun k => mul_nonneg (weight_bounds n k).1 (sq_nonneg _)

theorem row_bound (n : ℕ) (v : State) (k : Lattice) :
    ‖weight n k * ‖v.val k‖ ^ 2‖ ≤ profile 1 v.val k ^ 2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_bounds n k).1 (sq_nonneg _))]
  simp only [profile,pow_one,mul_pow]
  exact mul_le_mul_of_nonneg_right (weight_bounds n k).2 (sq_nonneg _)

theorem Q_le (n : ℕ) (v : State) : Q n v ≤ sizeAt 1 v.val ^ 2 := by
  rw [sizeAt,totalSize,Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  have h := lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2
  exact (Summable.of_norm_bounded h (row_bound n v)).tsum_le_tsum
    (fun k => (le_abs_self _).trans (row_bound n v k)) h

theorem Q_limit (v : State) : Tendsto (fun n => Q n v) atTop (𝓝 (sizeAt 1 v.val ^ 2)) := by
  rw [sizeAt,totalSize,Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  unfold Q meter
  refine tendsto_tsum_of_dominated_convergence
    (lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2)
    ?_ (Eventually.of_forall fun n => row_bound n v)
  intro k
  simp only [profile,pow_one,mul_pow]
  rw [← full k]
  exact ((tendsto_finsetSum _ (fun j _ => cost_limit (2 * Real.pi * vector k j))).div_const
    ((2 * Real.pi)^2)).mul_const _

theorem Q_uniform (n : ℕ) (v : State) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    before (PeriodicIVP.flow.limit v) t → Q n (PeriodicIVP.flow.value v t) ≤ C := by
  obtain ⟨B,hB⟩ := cost_uniform n
  let D := (∑ _ : Fin 3, B) / (2 * Real.pi)^2
  have hd (k : Lattice) : weight n k ≤ D :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hB _) (sq_nonneg _)
  have dp := (weight_bounds n 0).1.trans (hd 0)
  refine ⟨D * energy v,fun t ht live => ?_⟩
  let u := PeriodicIVP.flow.value v t
  have he : energy u ≤ energy v := by
    have l := FlowEnergy.nonincrease_from v le_rfl ht live
    rw [PeriodicIVP.flow.initial] at l
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) l 2
  apply le_trans _ (mul_le_mul_of_nonneg_left he dp)
  rw [SlowMode.l2,← tsum_mul_left]
  have h : Summable (fun k => ‖u.val k‖^2) := by
    simpa [regular,profile] using lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2
  exact (Summable.of_norm_bounded (lower_order u.property.1.1 (by decide : 1 ≤ 5) u.property.2)
    (row_bound n u)).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right (hd k) (sq_nonneg _))
    (h.mul_left D)

theorem Q_mono (v : State) : Monotone (fun n => Q n v) := by
  intro n m h
  have hs (i : ℕ) := Summable.of_norm_bounded
    (lower_order v.property.1.1 (by decide : 1 ≤ 5) v.property.2) (row_bound i v)
  refine (hs n).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hs m)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => cost_mono _ h) (sq_nonneg _)

theorem Q_cont (n : ℕ) (v : State) {t : ℝ} (ht : 0 ≤ t)
    (live : before (PeriodicIVP.flow.limit v) t) :
    ContinuousOn (fun s => Q n (PeriodicIVP.flow.value v s)) (Icc 0 t) := by
  have c := PeriodicIVP.flow.continuous3 v t ht live
  exact (((reader (weight_bounds n)).continuous.comp_continuousOn c).norm.pow 2).congr
    fun _ _ => (read_meter (weight_bounds n) _).symm

theorem Q_budget (n : ℕ) (v : State) {t : ℝ} (ht : 0 ≤ t)
    (live : before (PeriodicIVP.flow.limit v) t) :
    energy (PeriodicIVP.flow.value v t) +
      2 * (∫ s in (0 : ℝ)..t, Q n (PeriodicIVP.flow.value v s)) ≤ energy v := by
  have cq := Q_cont n v ht live
  have ce := (sobolev_path _ v (by decide : 1 ≤ 3) ht live).pow 2
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht (cq.intervalIntegrable_of_Icc ht)
    (ce.intervalIntegrable_of_Icc ht) (fun s _ => Q_le n (PeriodicIVP.flow.value v s))
  have e := FlowEnergy.balance v le_rfl ht live
  rw [PeriodicIVP.flow.initial] at e
  exact (add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) _).trans_eq e

end
end APulso.Brocot
