import APulso.ShearBandRows

/-! Place a weight between the heat rates of rows n and n+1 on each
side of the vertical line. As in §1.22.6, the low rows are estimated
backwards and the high rows forwards. The high final rows now have a
bound even when the low final rows are prescribed and nonzero. -/

namespace APulso.ShearBand
open Set Real
noncomputable section

section Scalar
variable {s T t g M q : ℝ} {f r : ℝ → ℝ}

/-- A scalar solution stays below a barrier when started below it on
the side from which the weighted equation is damping. -/
private theorem upper (nn : 0 ≤ M) (c : ContinuousOn f (Icc s T))
    (h : ∀ x ∈ Ico s T, HasDerivWithinAt f (r x) (Ici x) x)
    (u : ∀ x ∈ Ico s T, |r x + q * f x| ≤ g*M)
    (edge : (g ≤ q ∧ |f s| ≤ M) ∨ (q ≤ -g ∧ |f T| ≤ M))
    (ht : t ∈ Icc s T) : f t ≤ M := by
  rcases edge with ⟨pos,init⟩ | ⟨neg,last⟩
  · have mono := OddPair.weighted (r := -r) q (-M) c.neg (fun x hx => (h x hx).neg) (by
      intro x hx
      simp only [Pi.neg_apply]
      linarith only [(abs_le.mp (u x hx)).2, mul_le_mul_of_nonneg_right pos nn])
    have le := mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
    simp only [Pi.neg_apply] at le
    have left : 0 ≤ exp (q*s) * (-f s - -M) :=
      mul_nonneg (exp_pos _).le (by linarith only [(abs_le.mp init).2])
    have v := (mul_nonneg_iff_of_pos_left (exp_pos _)).mp (left.trans le)
    linarith only [v]
  · have mono := OddPair.weighted q M c h (by
      intro x hx
      linarith only [(abs_le.mp (u x hx)).1, mul_le_mul_of_nonneg_right neg nn])
    have le := mono ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
    have right : exp (q*T) * (f T - M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (abs_le.mp last).2)
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (le.trans right) (exp_pos _))

private theorem barrier (nn : 0 ≤ M) (c : ContinuousOn f (Icc s T))
    (h : ∀ x ∈ Ico s T, HasDerivWithinAt f (r x) (Ici x) x)
    (u : ∀ x ∈ Ico s T, |r x + q * f x| ≤ g*M)
    (edge : (g ≤ q ∧ |f s| ≤ M) ∨ (q ≤ -g ∧ |f T| ≤ M))
    (ht : t ∈ Icc s T) : |f t| ≤ M := by
  refine abs_le.mpr ⟨neg_le.mp ?_, upper nn c h u edge ht⟩
  apply upper (f := -f) (r := -r) (q := q) (g := g) nn c.neg (fun x hx => (h x hx).neg) _ _ ht
  · intro x hx
    simpa only [Pi.neg_apply, mul_neg, ← neg_add, abs_neg] using u x hx
  · simpa only [Pi.neg_apply, abs_neg] using edge
end Scalar

variable {N : ℤ} {a u v : Line} {s T B g μ U : ℝ} {n : ℕ}

private def weighted (μ T : ℝ) (v : Line) (j : ℤ) (t : ℝ) :=
  exp (μ*(t-T)) * v j t

private theorem weighted_law (h : Rows N a s T v) (μ : ℝ) (j : ℤ) (t : ℝ) (ht : t ∈ Ico s T) :
    HasDerivWithinAt (weighted μ T v j)
      (-(rate N j - μ) * weighted μ T v j t +
        drive N (slice a t) (slice (weighted μ T v) t) j) (Ici t) t := by
  have d := (((hasDerivAt_id' t).sub_const T).const_mul μ).exp
  apply (d.hasDerivWithinAt.mul (h.law j t ht)).congr_deriv
  rw [show slice (weighted μ T v) t = exp (μ*(t-T)) • slice v t from rfl, drive_smul]
  unfold weighted
  ring

private theorem bounded_weight (h : Rows N a s T v) (μ : ℝ) :
    BddAbove {x : ℝ | ∃ j, ∃ t ∈ Icc s T, |weighted μ T v j t| = x} := by
  obtain ⟨M,cap⟩ := h.bounded
  refine ⟨exp (|μ| *(T-s))*M, ?_⟩
  rintro _ ⟨j,t,ht,rfl⟩
  rw [weighted, abs_mul, abs_of_pos (exp_pos _)]
  refine mul_le_mul (exp_le_exp.mpr ?_) (cap j t ht) (abs_nonneg _) (exp_pos _).le
  rw [show μ*(t-T) = -μ*(T-t) by ring]
  exact mul_le_mul (neg_le_abs _) (sub_le_sub_left ht.1 T)
    (sub_nonneg.mpr ht.2) (abs_nonneg _)

/-- The gap exceeds the full interaction bound. The same barrier works
for every row, with its endpoint selected by the sign of the diagonal. -/
private theorem across (h : Rows N a s T v) (ha : Bound N a s T B)
    (gap : B < g) (nn : 0 ≤ U)
    (edge : ∀ j, (g ≤ rate N j - μ ∧ v j s = 0) ∨
      (rate N j - μ ≤ -g ∧ |v j T| ≤ U)) :
    ∀ j, ∀ t ∈ Icc s T, |weighted μ T v j t| ≤ U := by
  intro j t ht
  have bn := ha.nonneg (ht.1.trans ht.2)
  have gp := bn.trans_lt gap
  let S := {x : ℝ | ∃ i, ∃ r ∈ Icc s T, |weighted μ T v i r| = x}
  let M := sSup S
  have cap (i) (r) (hr : r ∈ Icc s T) : |weighted μ T v i r| ≤ M :=
    le_csSup (bounded_weight h μ) ⟨i,r,hr,rfl⟩
  let C := max U (B*M/g)
  have cn : 0 ≤ C := nn.trans (le_max_left _ _)
  have price : B*M ≤ g*C := (div_le_iff₀' gp).mp (le_max_right _ _)
  have smaller : M ≤ C := by
    refine csSup_le ⟨_,j,t,ht,rfl⟩ ?_
    rintro _ ⟨i,r,hr,rfl⟩
    have c : ContinuousOn (weighted μ T v i) (Icc s T) :=
      (show Continuous (fun x => exp (μ*(x-T))) by fun_prop).continuousOn.mul (h.cont i)
    refine barrier (q := rate N i - μ) (g := g) cn c (weighted_law h μ i) ?_ ?_ hr
    · intro x hx
      rw [neg_mul, add_right_comm, neg_add_cancel, zero_add]
      exact (ha.drive_le (Ico_subset_Icc_self hx) (fun l => cap l x (Ico_subset_Icc_self hx))
        i).trans price
    · rcases edge i with ⟨ge,zero⟩ | ⟨le,last⟩
      · exact .inl ⟨ge, by simpa [weighted,zero] using cn⟩
      · exact .inr ⟨le, by simpa [weighted,C] using last.trans (le_max_left U (B*M/g))⟩
  refine (cap j t ht).trans ?_
  rcases le_max_iff.mp smaller with le|le
  · exact le
  have hm : M ≤ 0 := by
    by_contra! pos
    exact (mul_lt_mul_of_pos_right gap pos).not_ge ((le_div_iff₀' gp).mp le)
  exact hm.trans nn

/-- Uniqueness for a common launch, without a support restriction. -/
theorem Rows.unique (hu : Rows N a s T u) (hv : Rows N a s T v)
    (ha : Bound N a s T B) (init : ∀ j, u j s = v j s) :
    ∀ j, ∀ t ∈ Icc s T, u j t = v j t := by
  intro j t ht
  have e := across (μ := -(B+1)) (hu.sub hv ha) ha (lt_add_one B) (U := 0) le_rfl
    (fun i => .inl ⟨by unfold rate; nlinarith [sq_nonneg (N:ℝ), sq_nonneg (i:ℝ)],
      sub_eq_zero.mpr (init i)⟩) j t ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp (abs_nonpos_iff.mp e)).resolve_left (exp_pos _).ne')

def midpoint (N : ℤ) (n : ℕ) : ℝ := (N:ℝ)^2 + (n:ℝ)^2 + (n:ℝ) + 1/2

private theorem low_side (N : ℤ) {j : ℤ} (hj : j.natAbs ≤ n) :
    rate N j - midpoint N n ≤ -((n:ℝ) + 1/2) := by
  have le : |(j:ℝ)| ≤ (n:ℝ) := by
    exact_mod_cast (show |j| ≤ (n:ℤ) by rw [abs_eq_max_neg]; omega)
  unfold rate midpoint
  linarith only [sq_abs (j:ℝ), pow_le_pow_left₀ (abs_nonneg _) le 2]

private theorem high_side (N : ℤ) {j : ℤ} (hj : n < j.natAbs) :
    (n:ℝ) + 1/2 ≤ rate N j - midpoint N n := by
  have le : (n:ℝ)+1 ≤ |(j:ℝ)| := by
    exact_mod_cast (show (n:ℤ)+1 ≤ |j| by rw [abs_eq_max_neg]; omega)
  unfold rate midpoint
  linarith only [sq_abs (j:ℝ), pow_le_pow_left₀ (by positivity) le 2]

/-- A low terminal cap controls every weighted row. -/
theorem Rows.gap_bound (hv : Rows N a s T v) (ha : Bound N a s T B)
    (gap : B < (n:ℝ) + 1/2) (high : ∀ j : ℤ, n < j.natAbs → v j s = 0)
    (low : ∀ j : ℤ, j.natAbs ≤ n → |v j T| ≤ U) :
    ∀ j, ∀ t ∈ Icc s T, exp (midpoint N n*(t-T)) * |v j t| ≤ U := by
  have nn := (abs_nonneg _).trans (low 0 (by simp))
  have edge (j : ℤ) : ((n:ℝ)+1/2 ≤ rate N j - midpoint N n ∧ v j s = 0) ∨
      (rate N j - midpoint N n ≤ -((n:ℝ)+1/2) ∧ |v j T| ≤ U) := by
    rcases le_or_gt j.natAbs n with le|gt
    · exact .inr ⟨low_side N le,low _ le⟩
    · exact .inl ⟨high_side N gt,high _ gt⟩
  intro j t ht
  simpa only [weighted,abs_mul,abs_of_pos (exp_pos _)] using across hv ha gap nn edge j t ht

/-- Agreement on a sufficiently large terminal band detects any
difference whose initial support lies in that band. -/
theorem Rows.low_injective (hu : Rows N a s T u) (hv : Rows N a s T v)
    (ha : Bound N a s T B) (gap : B < (n:ℝ) + 1/2)
    (high : ∀ j : ℤ, n < j.natAbs → u j s = v j s)
    (low : ∀ j : ℤ, j.natAbs ≤ n → u j T = v j T) :
    ∀ j, ∀ t ∈ Icc s T, u j t = v j t := by
  intro j t ht
  have le := (hu.sub hv ha).gap_bound ha gap (U := 0)
    (fun i hi => sub_eq_zero.mpr (high i hi)) (fun i hi => by simp [low i hi]) j t ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right le (exp_pos _)))

/-- With zero high starting rows the terminal tail is small even when
the prescribed low terminal readings are nonzero. -/
theorem Rows.high_terminal (hv : Rows N a s T v) (ha : Bound N a s T B) (st : s ≤ T)
    (gap : B < (n:ℝ) + 1/2) (high : ∀ j : ℤ, n < j.natAbs → v j s = 0)
    (low : ∀ j : ℤ, j.natAbs ≤ n → |v j T| ≤ U)
    (j : ℤ) (hj : n < j.natAbs) : |v j T| ≤ B*U/((n:ℝ)+1/2) := by
  let μ := midpoint N n
  have nn := (abs_nonneg _).trans (low 0 (by simp))
  have cap (i) (x) (hx : x ∈ Icc s T) : |weighted μ T v i x| ≤ U := by
    rw [weighted,abs_mul,abs_of_pos (exp_pos _)]
    exact hv.gap_bound ha gap high low i x hx
  have bn := ha.nonneg st
  have pos := bn.trans_lt gap
  have cn : 0 ≤ B*U/((n:ℝ)+1/2) := by positivity
  have c : ContinuousOn (weighted μ T v j) (Icc s T) :=
    (show Continuous (fun x => exp (μ*(x-T))) by fun_prop).continuousOn.mul (hv.cont j)
  suffices |weighted μ T v j T| ≤ B*U/((n:ℝ)+1/2) by simpa [weighted] using this
  refine barrier (q := rate N j - μ) (g := (n:ℝ)+1/2) cn c (weighted_law hv μ j)
    ?_ (.inl ⟨high_side N hj, by simpa [weighted,high j hj] using cn⟩) (right_mem_Icc.mpr st)
  intro x hx
  rw [neg_mul, add_right_comm, neg_add_cancel, zero_add, mul_div_cancel₀ _ pos.ne']
  exact ha.drive_le (Ico_subset_Icc_self hx) (fun l => cap l x (Ico_subset_Icc_self hx)) j

end
end APulso.ShearBand
