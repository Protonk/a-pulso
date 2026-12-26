import APulso.LossArc
import Mathlib.Topology.UniformSpace.Dini

/-! Forward comparison for a one-sided force law. The difference
of applied forces can be large in norm. The estimate only charges
its real inner product with the difference of states. -/

namespace APulso.Energy
open Toromi.GlobalControl Set Filter
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {z b h : ι → ℝ → E} {r : ι → ℝ} {D : ℝ → ℝ} {s t K : ℝ}

private theorem row {p : ℝ → ℝ} {f : ℝ → E} {v w : E} {x R : ℝ}
    (hr : 0 ≤ R) (hk : 0 < K) (pos : 0 < p x)
    (dp : HasDerivAt p (-(K + 2) * p x) x)
    (law : HasDerivWithinAt f ((-R) • f x + (v + w)) (Ici x) x)
    (gain : inner ℝ (f x) w ≤ ‖f x‖ ^ 2) :
    ∃ d, HasDerivWithinAt (fun y => p y * ‖f y‖ ^ 2) d (Ici x) x ∧
      d ≤ p x * (‖v‖ ^ 2 / K - R * ‖f x‖ ^ 2) := by
  refine ⟨_,dp.hasDerivWithinAt.mul law.norm_sq,?_⟩
  have square := sq_nonneg ‖K • f x - v‖
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at square
  have cross : 2 * inner ℝ (f x) v ≤ K * ‖f x‖ ^ 2 + ‖v‖ ^ 2 / K := by
    field_simp
    linarith only [square]
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_left cross pos.le,mul_le_mul_of_nonneg_left gain pos.le,
    mul_nonneg pos.le (mul_nonneg hr (sq_nonneg ‖f x‖))]

omit [InnerProductSpace ℝ E] in
/-- Uniformly truncate the dissipation on a compact interval, retaining
any designated row. This uses continuity of the full sum and positivity. -/
theorem truncate (rate : ∀ i, 0 ≤ r i) (cont : ∀ i, ContinuousOn (z i) (Icc s t))
    (cd : ContinuousOn D (Icc s t))
    (diss : ∀ x ∈ Icc s t, HasSum (fun i => r i * ‖z i x‖ ^ 2) (D x))
    (j : ι) {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Finset ι, j ∈ S ∧ ∀ x ∈ Icc s t, D x - ∑ i ∈ S, r i * ‖z i x‖ ^ 2 ≤ δ := by
  classical
  let F (S : Finset ι) (x : ℝ) := ∑ i ∈ S, r i * ‖z i x‖ ^ 2
  have cv (S : Finset ι) : ContinuousOn (F S) (Icc s t) := by unfold F; fun_prop
  have mono (x : ℝ) (_ : x ∈ Icc s t) : Monotone (F · x) := fun _ _ inc =>
    Finset.sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => mul_nonneg (rate i) (sq_nonneg _))
  have uni := Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc cv mono cd diss
  obtain ⟨S,hS,sub⟩ := (((Metric.tendstoUniformlyOn_iff.mp uni) δ hd).and
    (eventually_ge_atTop ({j} : Finset ι))).exists
  refine ⟨S,sub (by simp),fun x hx => ?_⟩
  exact (le_abs_self _).trans ((Real.dist_eq _ _).symm.le.trans (hS x hx).le)

/-- A force with row-wise one-sided gain at most one preserves forward
uniqueness in the presence of a dissipation-bounded coupling. -/
theorem terminal_zero (st : s ≤ t) (hk : 0 < K) (rate : ∀ i, 0 ≤ r i)
    (cont : ∀ i, ContinuousOn (z i) (Icc s t)) (cd : ContinuousOn D (Icc s t))
    (diss : ∀ x ∈ Icc s t, HasSum (fun i => r i * ‖z i x‖ ^ 2) (D x))
    (law : ∀ x ∈ Ico s t, ∀ i,
      HasDerivWithinAt (z i) ((-r i) • z i x + (b i x + h i x)) (Ici x) x)
    (cost : ∀ x ∈ Ico s t, ∀ S : Finset ι, (∑ i ∈ S, ‖b i x‖ ^ 2) ≤ K * D x)
    (gain : ∀ x ∈ Ico s t, ∀ i, inner ℝ (z i x) (h i x) ≤ ‖z i x‖ ^ 2)
    (init : ∀ i, z i s = 0) : ∀ i, z i t = 0 := by
  intro j
  by_contra bad
  let p (x : ℝ) := Real.exp (-(K + 2) * (x-s))
  have hp (x : ℝ) : 0 < p x := Real.exp_pos _
  have dp (x : ℝ) : HasDerivAt p (-(K + 2) * p x) x := by
    apply ((((hasDerivAt_id' x).sub_const s).const_mul (-(K+2))).exp).congr_deriv
    unfold p
    ring
  let J := p t * ‖z j t‖ ^ 2
  have pos : 0 < J := mul_pos (hp t) (sq_pos_of_pos (norm_pos_iff.mpr bad))
  let δ := J / (t-s + 1)
  have hd : 0 < δ := div_pos pos (by linarith)
  obtain ⟨S,hj,lim⟩ := truncate rate cont cd diss j hd
  let F (i : ι) (x : ℝ) := p x * ‖z i x‖ ^ 2
  have cp : Continuous p := by unfold p; fun_prop
  have cf : ContinuousOn (fun x => ∑ i ∈ S, F i x) (Icc s t) := by unfold F; fun_prop
  have le := integrate_upper (g := fun _ => δ) st cf continuousOn_const (by
    intro x hx
    choose d der bd using fun i => row (rate i) hk (hp x) (dp x) (law x hx i) (gain x hx i)
    refine ⟨_,HasDerivWithinAt.fun_sum (u := S) (A := F) (A' := d) (fun i _ => der i),?_⟩
    apply (Finset.sum_le_sum (s := S) (fun i _ => bd i)).trans
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_div]
    have hs : (∑ i ∈ S, ‖b i x‖ ^ 2) / K ≤ D x :=
      (div_le_iff₀ hk).mpr ((cost x hx S).trans_eq (mul_comm _ _))
    have bound := (sub_le_sub hs (le_refl _)).trans (lim x ⟨hx.1,hx.2.le⟩)
    apply (mul_le_mul_of_nonneg_left bound (hp x).le).trans
    exact mul_le_of_le_one_left hd.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hx.1))))
  have hjt := (Finset.single_le_sum (f := fun i => F i t)
    (fun i _ => mul_nonneg (hp t).le (sq_nonneg _)) hj).trans le
  simp only [F,init,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,
    Finset.sum_const_zero,zero_add,intervalIntegral.integral_const,smul_eq_mul] at hjt
  have eq : δ * (t - s + 1) = J := div_mul_cancel₀ _ (by linarith)
  change J ≤ _ at hjt
  linarith only [eq,hjt,hd]

end
end APulso.Energy
