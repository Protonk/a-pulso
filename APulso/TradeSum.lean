import APulso.CompanyTrade

/-! Sum all the exterior reports on an attained interval. For a fixed
finite cut the absolute sum has a continuous majorant. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory Filter
noncomputable section

variable {u g : ℝ → State} {s T d : ℝ} {F : Finset Lattice}

private theorem exterior_abs_bound (v : State) (F : Finset Lattice) (d : ℝ) :
    (∑' p, |exteriorWork v F d p|) ≤
      |d| * ∑ i ∈ F, 2*1*length i*‖v.val i‖*mixCost (fun p => ‖v.val p‖) v i := by
  refine Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) fun H => ?_
  have step (p) (_ : p ∈ H) : |exteriorWork v F d p| ≤ |d| * ∑ i ∈ F, |edge v p i| := by
    unfold exteriorWork
    split
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (abs_nonneg _)
  refine (Finset.sum_le_sum step).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm (s := H)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (abs_nonneg _)
  exact (((received v i).summable.abs).sum_le_tsum H fun _ _ => abs_nonneg _).trans
    (edge_abs_le_output (V := fun p => ‖v.val p‖) (A := 1) (by simp [Above]))

namespace Trade
variable (I : Trade u s T F d)

private theorem dominated (run : Run u g s T) :
    IntervalIntegrable (fun q => ∑' p, |exteriorWork (u q) F d p|) volume I.a I.b := by
  have hb : I.b ∈ Ico s T := ⟨I.start.trans I.span.le,I.stop⟩
  have major : ContinuousOn (fun q => |d| * ∑ i ∈ F,
      2*1*length i*‖(u q).val i‖*mixCost (fun p => ‖(u q).val p‖) (u q) i) (Icc I.a I.b) := by
    refine ContinuousOn.const_mul (continuousOn_finsetSum F fun i _ => ?_) _
    exact ((((OutputMass.row_cont (run.arc I.b hb).regular i).norm.const_mul _).mul
      (selfMixCost_cont run hb i)).mono (Icc_subset_Icc_left I.start))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le I.span.le]
  refine Integrable.mono' major.integrableOn_Icc ?_ (ae_of_all _ fun q => ?_)
  · exact (AEMeasurable.tsum fun p => (I.continuous run p).abs.aemeasurable
      measurableSet_Icc).aestronglyMeasurable
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
  exact exterior_abs_bound _ _ _

private theorem integrate (run : Run u g s T) (f : Lattice → ℝ → ℝ) (S : ℝ → ℝ)
    (cont : ∀ p, ContinuousOn (f p) (Icc I.a I.b))
    (le : ∀ p q, |f p q| ≤ |exteriorWork (u q) F d p|)
    (hs : ∀ q, HasSum (fun p => f p q) (S q)) :
    HasSum (fun p => (∫ q in I.a..I.b, f p q) / I.total) ((∫ q in I.a..I.b, S q) / I.total) := by
  apply HasSum.div_const
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun p q => |exteriorWork (u q) F d p|)
  · intro p
    rw [uIoc_of_le I.span.le]
    exact ((cont p).intervalIntegrable_of_Icc (μ := volume) I.span.le).1.1
  · exact fun p => ae_of_all _ fun q _ => by rw [Real.norm_eq_abs]; exact le p q
  · exact ae_of_all _ fun q _ => (exterior_sum (u q) F d).summable.abs
  · exact I.dominated run
  · exact ae_of_all _ fun q _ => hs q

theorem net_sum (run : Run u g s T) : HasSum I.net 1 := by
  have h := I.integrate run (fun p q => exteriorWork (u q) F d p)
    (fun q => signedCut (u q) F d) (I.continuous run) (fun _ _ => le_rfl)
    (fun q => exterior_sum (u q) F d)
  have pos : 0 < I.total := I.pos
  rwa [← div_self pos.ne']

theorem paid_summable (run : Run u g s T) : Summable I.paid := by
  let f := fun p q => max (exteriorWork (u q) F d p) 0
  have le (p q) : |f p q| ≤ |exteriorWork (u q) F d p| := by
    rw [abs_of_nonneg (show 0 ≤ f p q from le_max_right ..)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have sm (q) : Summable (fun p => f p q) :=
    Summable.of_norm_bounded (exterior_sum (u q) F d).summable.abs
      fun p => by rw [Real.norm_eq_abs]; exact le p q
  exact (I.integrate run f (fun q => ∑' p, f p q)
    (fun p => (I.continuous run p).sup continuousOn_const) le (fun q => (sm q).hasSum)).summable

end Trade
end
end APulso.CutFlow
