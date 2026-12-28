import APulso.HelpOrders

/-! How much does the next pair of transverse rows change each
derivative of the help? At the first possible order there is just one
path from the added row to the helper and none to the recipient. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure APulso.Slice APulso.Brocot
open Set Filter Topology
noncomputable section

variable (p : Profile) (m : ℕ) (w : ℂ)

theorem layer_zero (μ : ℝ) (j : ℤ) : p.layer 0 μ j 0 = p.c j := by
  simp [layer,Chain.layer,start]

theorem layer_step (n : ℕ) (μ : ℝ) (j : ℤ) :
    p.layer (n+1) μ j 0 =
      ((μ - (1+(j:ℝ)^2) : ℝ) : ℂ) * p.layer n μ j 0 +
      -Complex.I * (p.layer n (μ-1) (j-1) 0 + p.layer n (μ-1) (j+1) 0) := by
  have speed : factor 1 1 2 0 = -Complex.I := by norm_num [factor]; ring
  simp only [layer,Chain.layer,speed,one_pow,mul_one]

private theorem layer_inside (n : ℕ) (μ : ℝ) (j : ℤ) (h : n + j.natAbs ≤ m) :
    (p.edit (m+1) w).layer n μ j 0 = p.layer n μ j 0 := by
  induction n generalizing μ j with
  | zero => rw [layer_zero,layer_zero,p.unchanged w (by omega)]
  | succ n ih =>
    rw [layer_step,layer_step,ih μ j (by omega),ih _ (j-1) (by omega),ih _ (j+1) (by omega)]

private theorem layer_edge (n : ℕ) (μ : ℝ) (j : ℤ) (neg : j < 0)
    (edge : n + j.natAbs = m+1) :
    (p.edit (m+1) w).layer n μ j 0 =
      p.layer n μ j 0 + (-Complex.I)^n * w := by
  induction n generalizing μ j with
  | zero =>
    rw [layer_zero,layer_zero]
    simp only [edit,if_pos (show j = -((m+1:ℕ):ℤ) by omega),
      if_neg (show j ≠ ((m+1:ℕ):ℤ) by omega),sub_zero,pow_zero,one_mul]
  | succ n ih =>
    rw [layer_step,layer_step,p.layer_inside m w n _ j (by omega),
      p.layer_inside m w n _ (j+1) (by omega),ih _ (j-1) (by omega) (by omega),pow_succ]
    ring

private theorem terms_inside (n i j : ℕ) (c : n+i ≤ m) (l : n+j < m) :
    (p.edit (m+1) w).terms n i j 0 = p.terms n i j 0 := by
  induction n generalizing i j with
  | zero =>
    simp only [terms]
    rw [p.layer_inside m w i _ 0 (by simp; omega),
      p.layer_inside m w j _ (-1) (by simp; omega)]
  | succ n ih =>
    simp only [terms]
    rw [ih (i+1) j (by omega) (by omega),ih i (j+1) (by omega) (by omega)]

theorem lower_orders (l : ℕ) (h : l < m) :
    (p.edit (m+1) w).order l 0 = p.order l 0 :=
  p.terms_inside m w l 0 0 (by omega) (by omega)

theorem next_order :
    (p.edit (m+1) w).order m 0 =
      p.order m 0 + (star (p.c 0) * ((-Complex.I)^(m+1) * w)).re := by
  have edge (n j : ℕ) (e : n+j = m) :
      (p.edit (m+1) w).terms n 0 j 0 = p.terms n 0 j 0 +
        (star (p.c 0) * ((-Complex.I)^(m+1) * w)).re := by
    induction n generalizing j with
    | zero =>
      simp only [terms]
      rw [layer_zero,layer_zero,p.unchanged w (by simp),
        p.layer_edge m w j 0 (-1) (by decide) (by simp; omega),show j = m by omega,pow_succ,
        ← Complex.add_re]
      congr 1
      ring
    | succ n ih =>
      simp only [terms]
      rw [p.terms_inside m w n 1 j (by omega) (by omega),ih (j+1) (by omega),
        add_assoc]
  exact edge m 0 rfl

/-- The edit uses only the occupied central coefficient and the desired
change. It does not depend on how the rest of the profile will evolve. -/
def correction (δ : ℝ) : ℂ := δ / (star (p.c 0) * (-Complex.I)^(m+1))

theorem correction_add (h : p.c 0 ≠ 0) (δ : ℝ) :
    (p.edit (m+1) (p.correction m δ)).order m 0 = p.order m 0 + δ := by
  rw [next_order,← mul_assoc,correction,mul_div_cancel₀ _ (by simp [h]),Complex.ofReal_re]

theorem correction_neg (δ : ℝ) : p.correction m (-δ) = -p.correction m δ := by
  simp [correction,neg_div]

end
end APulso.Interference.Cosine.Profile
