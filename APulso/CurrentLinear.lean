import APulso.CurrentBound

/-! At fixed wind and heat rate the transverse current is linear in
the initial rows. No bound on the total duration is needed. -/

namespace APulso.Slice.Current
open Set
noncomputable section

variable {z w : ℤ → ℝ → ℂ} {f : ℤ → ℂ} {a t : ℝ}

private theorem mix_summable (hz : Current z f a) (j : ℤ) (ht : 0 ≤ t) :
    Summable (fun p : ℤ => f p * (damp ((p:ℝ)^2) t * z (j-p) t)) := by
  obtain ⟨M,_,cap⟩ := hz.cap t ht
  exact (mix_bound hz.rapid ht (fun i => cap i t (right_mem_Icc.mpr ht)) j).1

theorem sub (hz : Current z f a) (hw : Current w f a) :
    Current (fun j t => z j t - w j t) f a := by
  refine ⟨hz.rapid,fun j => (hz.cont j).sub (hw.cont j),?_,?_⟩
  · intro H hH
    obtain ⟨M,m,cap⟩ := hz.cap H hH
    obtain ⟨N,n,bound⟩ := hw.cap H hH
    exact ⟨M+N,add_nonneg m n,fun j t ht =>
      (norm_sub_le _ _).trans (add_le_add (cap j t ht) (bound j t ht))⟩
  intro j t ht
  apply ((hz.law j t ht).sub (hw.law j t ht)).congr_deriv
  simp only [mul_sub,(hz.mix_summable j ht).tsum_sub (hw.mix_summable j ht)]
  ring

theorem unique (hz : Current z f a) (hw : Current w f a) (ha : 0 ≤ a)
    (init : ∀ j, z j 0 = w j 0) (j : ℤ) (ht : 0 ≤ t) : z j t = w j t :=
  sub_eq_zero.mp ((hz.sub hw).silent ha (fun i => sub_eq_zero.mpr (init i)) j ht)

theorem combine {ι : Type*} [Fintype ι] {u : ι → ℤ → ℝ → ℂ}
    (hf : Rapid f) (hu : ∀ i, Current (u i) f a) (b : ι → ℂ) :
    Current (fun j t => ∑ i, b i * u i j t) f a := by
  refine ⟨hf,fun j => continuousOn_finsetSum _ (fun i _ =>
    ((hu i).cont j).const_mul (b i)),?_,?_⟩
  · intro H hH
    choose M nn cap using fun i => (hu i).cap H hH
    refine ⟨∑ i, ‖b i‖ * M i,Finset.sum_nonneg (fun i _ =>
      mul_nonneg (norm_nonneg _) (nn i)),fun j t ht => ?_⟩
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (cap i j t ht) (norm_nonneg _)
  intro j t ht
  have der := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun i _ => ((hu i).law j t ht).const_mul (b i))
  apply der.congr_deriv
  have conv (i : ι) (_ : i ∈ Finset.univ) :
      Summable (fun p : ℤ => f p * (damp ((p:ℝ)^2) t * (b i * u i (j-p) t))) := by
    refine (((hu i).mix_summable j ht).mul_left (b i)).congr ?_
    intro p
    ring
  simp only [Finset.mul_sum,Summable.tsum_finsetSum conv,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add,← tsum_mul_left]
  congr 1
  · ring
  apply tsum_congr
  intro p
  ring

end
end APulso.Slice.Current
