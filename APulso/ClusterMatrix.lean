import APulso.Cluster
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix

/-! The normalized output derivatives from high frequencies converge
to a transposed Vandermonde matrix. The exact finite systems thus have
uniformly bounded solutions once the high frequencies are far enough
from the fixed base frequency. -/

namespace APulso.Slice.Cluster
open Matrix Filter
open scoped Topology
noncomputable section

variable {m : ℕ}

private theorem bounded_solve {F : ℕ → Matrix (Fin m) (Fin m) ℂ}
    {V : Matrix (Fin m) (Fin m) ℂ} {d : ℕ → Fin m → ℂ} {v : Fin m → ℂ}
    (lim : Tendsto F atTop (𝓝 V)) (rhs : Tendsto d atTop (𝓝 v)) (nz : V.det ≠ 0) :
    ∃ (x : ℕ → Fin m → ℂ) (B : ℝ), 0 ≤ B ∧
      ∀ᶠ L in atTop, (∀ i, ‖x L i‖ ≤ B) ∧ F L *ᵥ x L = d L := by
  let x (L : ℕ) := (F L).det⁻¹ • (F L).cramer (d L)
  let y := V.det⁻¹ • V.cramer v
  have cd : Continuous (fun A : Matrix (Fin m) (Fin m) ℂ => A.det) :=
    continuous_id.matrix_det
  have cc : Continuous (fun s : Matrix (Fin m) (Fin m) ℂ × (Fin m → ℂ) =>
      s.1.cramer s.2) := continuous_fst.matrix_cramer continuous_snd
  have det : Tendsto (fun L => (F L).det) atTop (𝓝 V.det) :=
    (cd.tendsto V).comp lim
  have num := (cc.tendsto (V,v)).comp (lim.prodMk_nhds rhs)
  have sol : Tendsto x atTop (𝓝 y) := (det.inv₀ nz).smul num
  refine ⟨x, ‖y‖ + 1, by positivity, ?_⟩
  filter_upwards [det.eventually_ne nz, sol.norm.eventually_lt_const
    (show ‖y‖ < ‖y‖ + 1 by linarith)] with L ne le
  refine ⟨fun i => (norm_le_pi_norm (x L) i).trans le.le, ?_⟩
  unfold x
  rw [mulVec_smul, mulVec_cramer, inv_smul_smul₀ ne]

private theorem nodes_injective :
    Function.Injective (fun i : Fin m => -2 * ((i.val:ℂ)+1)^2) := by
  intro i j h
  have eq := mul_left_cancel₀ (by norm_num : (-2:ℂ) ≠ 0) h
  have sq : (i.val + 1)^2 = (j.val + 1)^2 := by exact_mod_cast eq
  exact Fin.ext (by nlinarith)

/-- For every sufficiently large spacing, one bounded choice of the
high amplitudes cancels every measured derivative simultaneously.
The bound may depend on the number of measured derivatives. -/
theorem cancel {b : ℝ} (hb : b ≠ 0) (c : ℂ)
    (col : ℕ → Fin m → Option (Fin m) → ℂ)
    (hi : ∀ l i, Tendsto (fun L => col L l (some i)) atTop
      (𝓝 (-Complex.I * (b:ℂ) * (-2 * ((i.val:ℂ)+1)^2)^l.val)))
    (lo : ∀ l, Tendsto (fun L => col L l none) atTop
      (𝓝 (-Complex.I * (b:ℂ) * 0^l.val))) :
    ∃ (x : ℕ → Fin m → ℂ) (B : ℝ), 0 ≤ B ∧
      ∀ᶠ L in atTop, (∀ i, ‖x L i‖ ≤ B) ∧
        ∀ l, col L l none * c + ∑ i, col L l (some i) * x L i = 0 := by
  let F (L : ℕ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of (fun l i => col L l (some i))
  let r (i : Fin m) := -2 * ((i.val:ℂ)+1)^2
  let V := (-Complex.I * (b:ℂ)) • (vandermonde r)ᵀ
  let d (L : ℕ) (l : Fin m) := -(col L l none * c)
  let v (l : Fin m) := -((-Complex.I * (b:ℂ) * 0^l.val) * c)
  have nz : V.det ≠ 0 := by
    unfold V
    rw [det_smul, det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hb))) (det_vandermonde_ne_zero_iff.mpr nodes_injective)
  have lim : Tendsto F atTop (𝓝 V) :=
    tendsto_pi_nhds.mpr fun l => tendsto_pi_nhds.mpr fun i => hi l i
  have rhs : Tendsto d atTop (𝓝 v) :=
    tendsto_pi_nhds.mpr fun l => ((lo l).mul_const c).neg
  obtain ⟨x,B,hB,h⟩ := bounded_solve lim rhs nz
  refine ⟨x,B,hB,?_⟩
  filter_upwards [h] with L hL
  refine ⟨hL.1,fun l => ?_⟩
  exact (congrArg (fun a => col L l none * c + a) (congrFun hL.2 l)).trans
    (add_neg_cancel _)

end
end APulso.Slice.Cluster
