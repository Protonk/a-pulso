import APulso.Slice

/-! Right derivatives at switch-off. Each differentiation can cross
at most one row. The part odd under transverse reflection never
contributes to the measured row. -/

namespace APulso.Slice
open Set Filter
open scoped Topology
noncomputable section

/-- Repeated right differentiation of a single reading. -/
def jet : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, f => f
  | n+1, f => fun t => derivWithin (jet n f) (Ici t) t

namespace Chain

variable {z : ℤ → ℝ → ℂ} {K N b H : ℝ}

/-- Weighting a row by exp(μ t) keeps the derivative within the same
family. A transfer shifts the weight, while a diagonal step preserves it. -/
private def layer (z : ℤ → ℝ → ℂ) (K N b : ℝ) : ℕ → ℝ → ℤ → ℝ → ℂ
  | 0, μ, j => fun t => (Real.exp (μ*t) : ℂ) * z j t
  | n+1, μ, j => fun t =>
    ((μ - (K^2+((j:ℝ)*N)^2) : ℝ) : ℂ) * layer z K N b n μ j t +
    factor K N b 0 * (layer z K N b n (μ-N^2) (j-1) t + layer z K N b n (μ-N^2) (j+1) t)

private theorem layer_cont (hz : Chain z K N b H) (n : ℕ) (μ : ℝ) (j : ℤ) :
    ContinuousOn (layer z K N b n μ j) (Icc 0 H) := by
  induction n generalizing μ j with
  | zero =>
    rw [layer]
    exact ContinuousOn.mul (by fun_prop) (hz.cont _)
  | succ n ih =>
    rw [layer]
    exact ((ih _ _).const_mul _).add (((ih _ _).add (ih _ _)).const_mul _)

private theorem layer_rate (hz : Chain z K N b H) (n : ℕ) (μ : ℝ) (j : ℤ)
    (t : ℝ) (ht : t ∈ Ico 0 H) :
    HasDerivWithinAt (layer z K N b n μ j) (layer z K N b (n+1) μ j t) (Ici t) t := by
  induction n generalizing μ j with
  | zero =>
    apply (((((hasDerivAt_id' t).const_mul μ).exp.ofReal_comp).hasDerivWithinAt).mul
      (hz.law j t ht)).congr_deriv
    simp only [layer, factor, Complex.real_smul, mul_zero, neg_zero, Real.exp_zero,
      show (μ - N^2)*t = μ*t + -(N^2*t) by ring, Real.exp_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_add, Complex.ofReal_one]
    ring
  | succ n ih =>
    exact ((ih μ j).const_mul _).add (((ih _ (j-1)).add (ih _ (j+1))).const_mul _)

private theorem jet_eq (hz : Chain z K N b H) (n : ℕ) (j : ℤ) :
    EqOn (jet n (z j)) (layer z K N b n 0 j) (Ico 0 H) := by
  induction n with
  | zero => intro t _; simp [jet,layer]
  | succ n ih =>
    intro t ht
    have eq : jet n (z j) =ᶠ[𝓝[≥] t] layer z K N b n 0 j := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
        with x hx hxH using ih ⟨ht.1.trans hx,hxH⟩
    exact ((hz.layer_rate n 0 j t ht).congr_of_eventuallyEq_of_mem eq self_mem_Ici).derivWithin
      (uniqueDiffWithinAt_Ici _)

/-- Every right derivative used here exists on the open-ended interval. -/
theorem jet_rate (hz : Chain z K N b H) (n : ℕ) (j : ℤ) (t : ℝ) (ht : t ∈ Ico 0 H) :
    HasDerivWithinAt (jet n (z j)) (jet (n+1) (z j) t) (Ici t) t := by
  rw [hz.jet_eq (n+1) j ht]
  apply (hz.layer_rate n 0 j t ht).congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
    with x hx hxH using hz.jet_eq n j ⟨ht.1.trans hx,hxH⟩

theorem jet_cont (hz : Chain z K N b H) (n : ℕ) (j : ℤ) :
    ContinuousOn (jet n (z j)) (Ico 0 H) :=
  ((hz.layer_cont n 0 j).mono Ico_subset_Icc_self).congr (hz.jet_eq n j)

private theorem pair_next (z : ℤ → ℝ → ℂ) (K N b : ℝ) (n : ℕ) (μ : ℝ) (j : ℤ) :
    pair (layer z K N b (n+1) μ) j 0 =
    ((μ - (K^2+((j:ℝ)*N)^2) : ℝ) : ℂ) * pair (layer z K N b n μ) j 0 +
    factor K N b 0 * (pair (layer z K N b n (μ-N^2)) (j-1) 0 +
      pair (layer z K N b n (μ-N^2)) (j+1) 0) := by
  simp only [pair,layer,Int.cast_neg,neg_mul,neg_sq,
    show -j-1 = -(j+1) by omega, show -j+1 = -(j-1) by omega]
  ring

private theorem interior (K N b : ℝ) {m : ℕ}
    (quiet : ∀ j : ℤ, j.natAbs < m → pair z j 0 = 0)
    (n : ℕ) (μ : ℝ) (j : ℤ) (inside : n + j.natAbs < m) :
    pair (layer z K N b n μ) j 0 = 0 := by
  induction n generalizing μ j with
  | zero =>
    simpa [pair,layer] using quiet j (by omega)
  | succ n ih =>
    rw [pair_next, ih μ j (by omega), ih _ (j-1) (by omega), ih _ (j+1) (by omega)]
    simp

private theorem edge (K N b : ℝ) {m : ℕ}
    (quiet : ∀ j : ℤ, j.natAbs < m → pair z j 0 = 0)
    (n : ℕ) (μ : ℝ) (j : ℤ) (pos : 0 < j) (reach : n + j.natAbs = m) :
    pair (layer z K N b n μ) j 0 = (factor K N b 0)^n * pair z m 0 := by
  induction n generalizing μ j with
  | zero =>
    rw [show (m:ℤ) = j by omega]
    simp [pair,layer]
  | succ n ih =>
    rw [pair_next, interior _ _ _ quiet n μ j (by omega),
      interior _ _ _ quiet n _ (j-1) (by omega), ih _ (j+1) (by omega) (by omega)]
    ring

private theorem center_zero {w : ℤ → ℝ → ℂ} : pair w 0 0 = 0 ↔ w 0 0 = 0 := by
  rw [pair,neg_zero,← two_mul]
  simp

/-- At positive order m with no closer visible rows, the two shortest
paths each cross m edges and neither makes a diagonal step. -/
theorem jet_formula (hz : Chain z K N b H) (live : 0 < H) {m : ℕ} (pos : 0 < m)
    (quiet : ∀ j : ℤ, j.natAbs < m → pair z j 0 = 0) :
    jet m (z 0) 0 = (factor K N b 0)^m * pair z m 0 := by
  obtain _ | n := m
  · omega
  have zero := center_zero.mp (interior K N b quiet n 0 0 (by omega))
  have one := edge K N b quiet n (-N^2) 1 (by omega) (by omega)
  simp only [hz.jet_eq _ _ ⟨le_rfl,live⟩, layer, zero, mul_zero, zero_add, zero_sub]
  rw [add_comm, ← pair, one]
  ring

/-- No transfer is lost when the speed is nonzero. The first m
derivative readings, starting with order zero, vanish exactly when
the symmetric row pairs at distance less than m are absent. -/
theorem quiet_iff (hz : Chain z K N b H) (live : 0 < H)
    (ne : factor K N b 0 ≠ 0) (m : ℕ) :
    (∀ l < m, jet l (z 0) 0 = 0) ↔ (∀ j : ℤ, j.natAbs < m → pair z j 0 = 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    constructor
    · intro h j hj
      have h₀ := ih.mp (fun l hl => h l (by omega))
      by_cases lower : j.natAbs < m
      · exact h₀ j lower
      by_cases empty : m = 0
      · rw [show j = 0 by omega, center_zero]
        exact h 0 (by omega)
      have term := h m (by omega)
      rw [hz.jet_formula live (by omega) h₀] at term
      have hit := (mul_eq_zero.mp term).resolve_left (pow_ne_zero _ ne)
      rcases (show j = m ∨ j = -(m:ℤ) by omega) with rfl|rfl
      · exact hit
      simpa [pair,add_comm] using hit
    · intro q l hl
      by_cases zero : l = 0
      · subst l
        exact center_zero.mp (q _ (by omega))
      rw [hz.jet_formula live (by omega) (fun j hj => q j (by omega)), q _ (by omega), mul_zero]

end Chain
end
end APulso.Slice
