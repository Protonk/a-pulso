import APulso.HelpCost

/-! A bound on every finite partial sum uses the same units for
launches with finite and infinite support. Count the vertical keys
(1,j,0) once each. The cosine shear stays fixed. -/

namespace APulso.Interference.Cosine
noncomputable section

def weight (j : ℤ) := Real.sqrt (1 + (j:ℝ)^2) ^ 5

def Stock (c : ℤ → ℂ) (M : ℝ) : Prop :=
  ∀ S : Finset ℤ, ∑ j ∈ S, weight j * ‖c j‖ ≤ M

theorem weight_pos (j : ℤ) : 0 < weight j := by unfold weight; positivity

theorem weight_sq (j : ℤ) : weight j ^ 2 = (1 + (j:ℝ)^2)^5 := by
  unfold weight
  rw [← pow_mul,mul_comm, pow_mul,Real.sq_sqrt (by positivity)]

theorem weight_neg (j : ℤ) : weight (-j) = weight j := by simp [weight]

theorem third_weight : 5 * weight 2 ≤ weight 3 := by
  have nn := weight_pos 3
  nlinarith [show (5 * weight 2)^2 ≤ weight 3^2 by
    rw [mul_pow,weight_sq,weight_sq]; norm_num]

theorem Profile.stock_iff (p : Profile) (M : ℝ) :
    Stock p.c M ↔ p.size weight ≤ M := by
  refine ⟨fun h => h _,fun h S => ?_⟩
  let J := Finset.Icc (-(p.width:ℤ)) p.width
  have trim : ∑ j ∈ J, weight j * ‖p.c j‖ = ∑ j ∈ S ∪ J, weight j * ‖p.c j‖ := by
    apply Finset.sum_subset Finset.subset_union_right
    intro j _ hj
    simp only [J,Finset.mem_Icc] at hj
    simp [p.off j (by omega)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun j _ _ => mul_nonneg (weight_pos j).le (norm_nonneg _))).trans (trim.symm.trans_le h)

end
end APulso.Interference.Cosine
