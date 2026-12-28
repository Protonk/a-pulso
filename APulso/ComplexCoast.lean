import APulso.ComplexCoastTerms
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Complex time for a bounded launch on the cosine chain. On every
bounded right half-disk sum the entire terms uniformly. Differentiate
in the interior and recover the right derivative at launch by continuity. -/

namespace APulso.Interference.Cosine.ComplexCoast
open APulso.Slice Complex Set Filter Topology
noncomputable section

def row (c : ℤ → ℂ) (j : ℤ) (s : ℂ) := ∑' n, term c n j s

theorem initial (c : ℤ → ℂ) (j : ℤ) : row c j 0 = c j := by
  unfold row
  rw [tsum_eq_single 0]
  · simp [term]
  intro n hn
  cases n with
  | zero => contradiction
  | succ n => exact term_start c n j

private theorem bill (M R : ℝ) : HasSum (major M R) (M * Real.exp (2*R)) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact ((Real.summable_pow_div_factorial (2*R)).hasSum.mul_left M)

variable {c : ℤ → ℂ} {M : ℝ} (cap : ∀ j, ‖c j‖ ≤ M)
include cap

theorem expansion (j : ℤ) {s : ℂ} (hs : 0 ≤ s.re) :
    HasSum (fun n => term c n j s) (row c j s) :=
  (Summable.of_norm_bounded (bill M ‖s‖).summable (fun n => term_bound c cap n j hs)).hasSum

theorem bound (j : ℤ) {s : ℂ} (hs : 0 ≤ s.re) : ‖row c j s‖ ≤ M * Real.exp (2*‖s‖) := by
  have sum := (expansion cap j hs).summable.norm
  exact (norm_tsum_le_tsum_norm sum).trans ((sum.tsum_le_tsum
    (fun n => term_bound c cap n j hs) (bill M _).summable).trans_eq (bill M _).tsum_eq)

theorem on_disk (j : ℤ) (n : ℕ) {s : ℂ} (hs : 0 ≤ s.re) {R : ℝ}
    (hR : ‖s‖ < R) : ‖term c n j s‖ ≤ major M R n := by
  apply (term_bound c cap n j hs).trans
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hR.le (by norm_num)) n) (by positivity))
    ((norm_nonneg _).trans (cap 0))

theorem cont (j : ℤ) : ContinuousOn (row c j) {s | 0 ≤ s.re} := by
  intro s hs
  let U := {z : ℂ | 0 ≤ z.re} ∩ {z | ‖z‖ < ‖s‖+1}
  have d : ContinuousOn (row c j) U := continuousOn_tsum
    (fun n => (entire c n j).continuous.continuousOn) (bill M (‖s‖+1)).summable
    (fun n _ h => on_disk cap j n h.1 h.2)
  exact (d s ⟨hs,lt_add_one ‖s‖⟩).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ ((isOpen_lt continuous_norm continuous_const).mem_nhds
      (show s ∈ {z | ‖z‖ < ‖s‖+1} from lt_add_one ‖s‖)))

theorem row_rate (j : ℤ) {s : ℂ} (hs : 0 < s.re) : HasDerivAt (row c j)
    (-rate j * row c j s + gust s * (row c (j-1) s + row c (j+1) s)) s := by
  let U := {z : ℂ | 0 < z.re} ∩ {z | ‖z‖ < ‖s‖+1}
  have op : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have mem : s ∈ U := ⟨hs,lt_add_one ‖s‖⟩
  have d (n : ℕ) : DifferentiableOn ℂ (term c n j) U := (entire c n j).differentiableOn
  have localCap (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖term c n j z‖ ≤ major M (‖s‖+1) n :=
    on_disk cap j n (le_of_lt hz.1) hz.2
  have maj := (bill M (‖s‖+1)).summable
  have df := (differentiableOn_tsum_of_summable_norm maj d op localCap).differentiableAt
    (op.mem_nhds mem)
  apply df.hasDerivAt.congr_deriv
  apply (hasSum_deriv_of_summable_norm maj d op localCap mem).unique
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,(term_heat c j s).deriv]
  have diag := (hasSum_nat_add_iff' 1).mpr (expansion cap j hs.le)
  rw [Finset.sum_range_one] at diag
  have cross := ((expansion cap (j-1) hs.le).add (expansion cap (j+1) hs.le)).mul_left (gust s)
  rw [add_sub_right_comm,← mul_sub]
  exact ((diag.mul_left (-rate j)).add cross).congr_fun fun n => (term_rate c n j s).deriv

theorem holo (j : ℤ) : DiffContOnCl ℂ (row c j) {s | 0 < s.re} := by
  refine ⟨fun _ hs => (row_rate cap j hs).differentiableAt.differentiableWithinAt,?_⟩
  rw [closure_setOfPred_lt_re]
  exact cont cap j

theorem real_cont (j : ℤ) : ContinuousOn (fun t : ℝ => row c j t) (Ici 0) :=
  (cont cap j).comp continuous_ofReal.continuousOn (fun _ ht => ht)

theorem real_rate (j : ℤ) {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun r : ℝ => row c j r)
    (-rate j * row c j t + gust t * (row c (j-1) t + row c (j+1) t)) (Ici t) t := by
  let v := fun r : ℝ => row c j r
  let d := fun r : ℝ => -rate j * row c j r + gust r * (row c (j-1) r + row c (j+1) r)
  have law (r : ℝ) (hr : t < r) : HasDerivAt v (d r) r :=
    (row_rate cap j (s := r) (ht.trans_lt hr)).comp_ofReal
  have dc : ContinuousOn d (Ici 0) :=
    ((real_cont cap j).const_mul _).add ((show Continuous (fun r : ℝ => gust r) by
      unfold gust; fun_prop).continuousOn.mul ((real_cont cap _).add (real_cont cap _)))
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi t) (f := v)
    (fun r hr => (law r hr).differentiableAt.differentiableWithinAt)
    ((real_cont cap j t ht).mono (fun _ h => ht.trans_lt h |>.le))
    self_mem_nhdsWithin
  apply ((dc t ht).mono (show Ioi t ⊆ Ici 0 from fun _ h => ht.trans_lt h |>.le)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr using (law r hr).deriv.symm

theorem chain (T : ℝ) (_hT : 0 ≤ T) : Chain (fun i (t : ℝ) => row c i t) 1 1 2 T := by
  refine ⟨fun j => (real_cont cap j).mono Icc_subset_Ici_self,?_⟩
  intro j t ht
  apply (real_rate cap j ht.1).congr_deriv
  simp [rate,gust,factor,Complex.real_smul,ofReal_exp]
  ring

end
end APulso.Interference.Cosine.ComplexCoast
