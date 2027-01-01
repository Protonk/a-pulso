import APulso.CutRowConvolution

/-! On each attained prefix, the heat term bounds a weighted row
by the larger of its initial value and the source bound. Absorb
half the supremum on that prefix to obtain a uniform bound. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Set Filter
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T t M : ℝ}

/-- A row cannot cross any strictly higher level. At a contact
with such a level, its squared norm has negative right derivative. -/
theorem row_heat_bound (run : Run u g s T) (ht : t ∈ Ico s T) (p : Lattice) {G : ℝ}
    (start : length p ^ 2 * ‖(u s).val p‖ ≤ G)
    (source : ∀ q ∈ Ico s t, ‖bilinear (u q).val (u q).val p + (g q).val p‖ ≤ G) :
    length p ^ 2 * ‖(u t).val p‖ ≤ G := by
  by_contra! bad
  have nn := (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans start
  have pos := pos_of_mul_pos_left (nn.trans_lt bad) (norm_nonneg _)
  obtain ⟨B,lo,hi⟩ := exists_between ((div_lt_iff₀' pos).mpr bad)
  have bp := (div_nonneg nn pos.le).trans_lt lo
  have arc := run.arc t ht
  have cap : ‖(u t).val p‖^2 ≤ B^2 := by
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f := fun q => ‖(u q).val p‖^2) (f' := fun q => rowRate u g q p)
      (B := fun _ => B^2) (B' := fun _ => 0)
      ((OutputMass.row_cont arc.regular p).norm.pow 2)
      (fun q hq => (arc.equation q hq p).norm_sq)
      (pow_le_pow_left₀ (norm_nonneg _) (((le_div_iff₀' pos).mpr start).trans lo.le) 2)
      (fun q => hasDerivAt_const q _) ?_ (right_mem_Icc.mpr ht.1)
    intro q hq eq
    have hit : ‖(u q).val p‖ = B := (sq_eq_sq₀ (norm_nonneg _) bp.le).mp eq
    have strict := (source q hq).trans_lt ((div_lt_iff₀' pos).mp lo)
    have est := (le_abs_self _).trans (abs_real_inner_le_norm ((u q).val p)
      (bilinear (u q).val (u q).val p + (g q).val p))
    rw [hit] at est
    unfold rowRate
    rw [vectorField,one_smul,PeriodicStability.laplacian,add_assoc,inner_add_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hit]
    linarith only [est,mul_lt_mul_of_pos_left strict bp]
  exact hi.not_ge ((sq_le_sq₀ (norm_nonneg _) bp.le).mp cap)

private theorem row_h3 (v : State) (p : Lattice) :
    max ‖v.val p‖ (length p ^ 2 * ‖v.val p‖) ≤ ‖hilbert3 v‖ := by
  by_cases zero : p = 0
  · simp [zero,v.property.1.1]
  have lo := frequency_gap zero
  have cap : ‖length p ^ 3 • v.val p‖ ≤ ‖hilbert3 v‖ :=
    lp.norm_apply_le_norm (by norm_num) (hilbert3 v) p
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at cap
  exact (max_le (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ lo))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ lo (by decide)) (norm_nonneg _))).trans cap

/-- The supremum on each closed prefix is finite by continuity
in H³. Its bound after absorption is independent of the prefix. -/
theorem row_bound_of_slope (run : Run u g s T)
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * Brocot.slopeSize (u t) ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Ico s T, ∀ p : Lattice, length p ^ 2 * ‖(u t).val p‖ ≤ A := by
  obtain ⟨H,_,conv⟩ := row_convolution_half run upper
  obtain ⟨G,force⟩ := isCompact_Icc.bddAbove_image run.force3.norm
  let S := ‖hilbert3 (u s)‖
  refine ⟨max 1 (max S (2*(H+G))),zero_lt_one.trans_le (le_max_left ..),fun t ht p => ?_⟩
  let values := {x : ℝ | ∃ q ∈ Icc s t, ∃ k : Lattice, length k ^ 2 * ‖(u q).val k‖ = x}
  let A := sSup values
  have member (q) (hq : q ∈ Icc s t) (k : Lattice) :
      length k ^ 2 * ‖(u q).val k‖ ∈ values := ⟨q,hq,k,rfl⟩
  have bounded : BddAbove values := by
    obtain ⟨B,cap⟩ := isCompact_Icc.bddAbove_image (run.arc t ht).regular.norm
    refine ⟨B,?_⟩
    rintro x ⟨q,hq,k,rfl⟩
    exact (max_le_iff.mp (row_h3 (u q) k)).2.trans (cap (mem_image_of_mem _ hq))
  have bound (q) (hq : q ∈ Icc s t) (k : Lattice) :
      length k ^ 2 * ‖(u q).val k‖ ≤ A := le_csSup bounded (member q hq k)
  have step : A ≤ max S (A/2 + H + G) := by
    refine csSup_le ⟨_,member t (right_mem_Icc.mpr ht.1) p⟩ ?_
    rintro x ⟨q,hq,k,rfl⟩
    refine row_heat_bound run ⟨hq.1,hq.2.trans_lt ht.2⟩ k
      ((max_le_iff.mp (row_h3 (u s) k)).2.trans (le_max_left ..)) ?_
    intro r hr
    have rt : r ∈ Icc s t := ⟨hr.1,hr.2.le.trans hq.2⟩
    have mem : r ∈ Ico s T := ⟨hr.1,rt.2.trans_lt ht.2⟩
    have source := conv r mem A (bound r rt) k
    have drive := (max_le_iff.mp (row_h3 (g r) k)).1.trans
      (force (mem_image_of_mem _ (Ico_subset_Icc_self mem)))
    exact ((norm_add_le ..).trans (add_le_add source drive)).trans (le_max_right ..)
  refine (bound t (right_mem_Icc.mpr ht.1) p).trans (le_trans ?_ (le_max_right ..))
  rcases le_max_iff.mp step with initial|driven
  · exact initial.trans (le_max_left ..)
  exact le_max_of_le_right (by linarith only [driven])

/-- The projected nonlinear coefficient is uniformly bounded at
every frequency and every attained date. -/
theorem row_source_of_slope (run : Run u g s T)
    (upper : ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * Brocot.slopeSize (u t) ≤ M) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Ico s T, ∀ p : Lattice,
      ‖bilinear (u t).val (u t).val p‖ ≤ A := by
  obtain ⟨H,nn,conv⟩ := row_convolution_half run upper
  obtain ⟨A,pos,cap⟩ := row_bound_of_slope run upper
  exact ⟨A/2+H,by positivity,fun t ht => conv t ht A (cap t ht)⟩

end
end APulso.CutFlow
