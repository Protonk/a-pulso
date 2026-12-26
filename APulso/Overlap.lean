import APulso.Separate

/-! Evolve two primitives independently by heat and read the mean
of their product. Its derivative is minus twice the mean pairing of
the differentiated profiles. -/

namespace APulso.Slice
open Set Filter
open scoped Topology
noncomputable section

def overlap (a b : ℤ → ℂ) (t : ℝ) :=
  ∑' p : ℤ, damp (2*(p:ℝ)^2) t * (a p * b (-p))

namespace Overlap
variable {a b : ℤ → ℂ}

theorem mass (a : ℤ → ℂ) : 0 ≤ ∑' p, ‖a p‖ := tsum_nonneg fun _ => norm_nonneg _

theorem pair_summable (ha : Rapid a) (hb : Rapid b) :
    Summable (fun p : ℤ => ‖a p * b (-p)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (ha.mass.mul_right (∑' p, ‖b p‖))
  intro p
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb.mass.le_tsum _ (fun _ _ => norm_nonneg _)) (norm_nonneg _)

private theorem bound (a b : ℤ → ℂ) (p : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    ‖damp (2*(p:ℝ)^2) t * (a p * b (-p))‖ ≤ ‖a p * b (-p)‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (damp_norm (by positivity) ht)

theorem cont (ha : Rapid a) (hb : Rapid b) : ContinuousOn (overlap a b) (Ici 0) :=
  continuousOn_tsum (fun p => by unfold damp; fun_prop)
    (pair_summable ha hb) (fun p _ ht => bound a b p ht)

theorem rate (ha : Rapid a) (hb : Rapid b) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (overlap a b) (-2 * overlap (grad a) (grad b) t) (Ici t) t := by
  let d (p : ℤ) (s : ℝ) := -2 * (damp (2*(p:ℝ)^2) s * (grad a p * grad b (-p)))
  unfold overlap
  rw [← tsum_mul_left]
  refine series_right (d := d) (lt_add_one t) (g := fun p : ℤ => fun s =>
    damp (2*(p:ℝ)^2) s * (a p * b (-p))) (fun p => by unfold damp; fun_prop)
      ?_ (fun s hs => Summable.of_norm_bounded (pair_summable ha hb)
        (fun p => bound a b p (ht.trans hs.1)))
      ((pair_summable ha.grad hb.grad).mul_left ‖(-2:ℂ)‖) ?_
  · intro p s _
    apply ((damp_deriv _ _).mul_const _).hasDerivWithinAt.congr_deriv
    simp only [d,grad,Int.cast_neg,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.ofReal_pow,Complex.ofReal_intCast]
    linear_combination -2 * (p:ℂ)^2 * damp (2*(p:ℝ)^2) s * a p * b (-p) * Complex.I_sq
  · intro p s hs
    unfold d
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bound _ _ _ (ht.trans hs.1)) (norm_nonneg _)

theorem limit (ha : Rapid a) (hb : Rapid b) :
    Tendsto (overlap a b) atTop (𝓝 (a 0 * b 0)) := by
  let g (p : ℤ) := if p = 0 then a 0 * b 0 else 0
  have eq : (∑' p, g p) = a 0 * b 0 := by simp [g]
  rw [← eq]
  refine tendsto_tsum_of_dominated_convergence (g := g)
    (f := fun t (p : ℤ) => damp (2*(p:ℝ)^2) t * (a p * b (-p))) (pair_summable ha hb)
    ?_ (eventually_atTop.2 ⟨0,fun t ht p => bound _ _ p ht⟩)
  intro p
  by_cases h : p = 0
  · subst p; simp [damp,g]
  have l := Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (show -(2*(p:ℝ)^2) < 0 by
      exact neg_neg_of_pos (by positivity)) tendsto_id)
  simpa only [Function.comp_def,g,h,if_false,damp,Complex.ofReal_zero,zero_mul,id_eq] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
    l).mul_const (a p * b (-p))

theorem start (sep : Apart a b) : overlap a b 0 = 0 := by
  simpa [overlap] using sep.zero

end Overlap
end
end APulso.Slice
