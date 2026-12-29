import APulso.StillExample
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic

/-! A polynomial test for independent shear traces. Each row indexes
one opposite pair of frequencies. The columns are successive right
derivatives at release, evaluated at the squared frequencies. -/

namespace APulso.ShearJets
open Polynomial Matrix Set Filter Topology
noncomputable section

variable {m : ℕ}

def site (j : Fin m) : ℂ := ((j.val + 1)^2 : ℕ)

theorem distinct : Function.Injective (site (m := m)) := by
  intro i j eq
  have sq : (i.val + 1)^2 = (j.val + 1)^2 := Nat.cast_injective (R := ℂ) eq
  exact Fin.ext (Nat.add_right_cancel ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp sq))

def evaluation (P : Fin m → ℂ[X]) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j d => (P d).eval (site j)

theorem determinant (P : Fin m → ℂ[X]) (deg : ∀ d, (P d).natDegree ≤ d.val) :
    (evaluation P).det = (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (site j - site i)) *
      ∏ d, (P d).coeff d.val := by
  rw [evaluation, eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials site P deg,
    det_mul, det_vandermonde, det_of_isUpperTriangular (matrixOfPolynomials_blockTriangular P deg)]
  rfl

theorem nonsingular (P : Fin m → ℂ[X]) (deg : ∀ d, (P d).natDegree ≤ d.val)
    (top : ∀ d, (P d).coeff d.val ≠ 0) : (evaluation P).det ≠ 0 := by
  rw [determinant P deg, ← det_vandermonde]
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr distinct)
    (Finset.prod_ne_zero_iff.mpr fun d _ => top d)

theorem independent (P : Fin m → ℂ[X]) (deg : ∀ d, (P d).natDegree ≤ d.val)
    (top : ∀ d, (P d).coeff d.val ≠ 0) :
    LinearIndependent ℂ (fun j : Fin m => fun d => (P d).eval (site j)) :=
  linearIndependent_rows_of_det_ne_zero (nonsingular P deg top)

/-- The traces need only be analytic at positive dates. Use the
right derivative relations to propagate an identity to the jets
at zero, including the constant term by continuity. -/
theorem traces (P : Fin m → ℂ[X]) (deg : ∀ d, (P d).natDegree ≤ d.val)
    (top : ∀ d, (P d).coeff d.val ≠ 0) (f : Fin m → ℕ → ℝ → ℂ)
    (law : ∀ j d t, 0 ≤ t → HasDerivWithinAt (f j d) (f j (d+1) t) (Ici t) t)
    (jets : ∀ j d : Fin m, f j d.val 0 = (P d).eval (site j))
    (an : ∀ j, AnalyticOnNhd ℝ (f j 0) (Ioi 0))
    {U : Set ℝ} (op : IsOpen U) (ne : U.Nonempty) (sub : U ⊆ Ioi 0) :
    LinearIndependent ℂ (fun j => fun t : U => f j 0 t) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c vanish
  let g (d : ℕ) (t : ℝ) := ∑ j, c j * f j d t
  have rates (d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (g d) (g (d+1) t) (Ici t) t :=
    HasDerivWithinAt.fun_sum (fun j _ => (law j d t ht).const_mul (c j))
  have analytic : AnalyticOnNhd ℝ (g 0) (Ioi 0) :=
    Finset.analyticOnNhd_fun_sum Finset.univ
      (fun j _ t ht => analyticAt_const.mul (an j t ht))
  obtain ⟨s,hs⟩ := ne
  have positive : EqOn (g 0) 0 (Ioi 0) := by
    apply analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi (sub hs)
    filter_upwards [op.mem_nhds hs] with t ht
    simpa only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun vanish ⟨t,ht⟩
  have zero (d : ℕ) : ∀ t, 0 ≤ t → g d t = 0 := by
    induction d with
    | zero =>
      intro t ht
      rcases ht.eq_or_lt with rfl | pos
      · have limit := ((rates 0 0 le_rfl).continuousWithinAt.mono Ioi_subset_Ici_self).tendsto
        refine tendsto_nhds_unique limit (tendsto_const_nhds.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with t ht using (positive ht).symm
      exact positive pos
    | succ d ih =>
      intro t ht
      have deriv : HasDerivWithinAt (fun _ => (0 : ℂ)) (g (d+1) t) (Ici t) t :=
        (rates d t ht).congr_of_mem (fun x hx => (ih x (ht.trans hx)).symm) self_mem_Ici
      exact (uniqueDiffWithinAt_Ici t).eq_deriv (Ici t) deriv (hasDerivWithinAt_const _ _ _)
  have eq : c ᵥ* evaluation P = 0 := by
    funext d
    change ∑ j, c j * (P d).eval (site j) = 0
    simp_rw [← jets]
    exact zero d.val 0 le_rfl
  exact fun j => congrFun (eq_zero_of_vecMul_eq_zero (nonsingular P deg top) eq) j

open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Slice

/-- With unit frequencies in the shear and longitudinal directions
the two opposite inputs give exactly this transfer into the mean row. -/
def transfer (b : ℝ) (z : ℤ → ℝ → ℂ) (t : ℝ) :=
  factor 1 1 b t * pair z 1 t

theorem transfer_jet {b H : ℝ} {z : ℤ → ℝ → ℂ} (hz : Chain z 1 1 b H)
    (d : ℕ) {t : ℝ} (ht : t ∈ Ico 0 H) :
    jet d (transfer b z) t = jet (d+1) (z 0) t + jet d (z 0) t := by
  induction d generalizing t with
  | zero =>
    have h := (hz.law 0 t ht).derivWithin (uniqueDiffWithinAt_Ici t)
    simp only [jet, transfer, pair, h]
    simp [add_comm]
  | succ d ih =>
    have eq : jet d (transfer b z) =ᶠ[𝓝[≥] t] jet (d+1) (z 0) + jet d (z 0) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
        with x hx high using ih ⟨ht.1.trans hx, high⟩
    exact (((hz.jet_rate (d+1) 0 t ht).add (hz.jet_rate d 0 t ht)).congr_of_eventuallyEq_of_mem
      eq self_mem_Ici).derivWithin (uniqueDiffWithinAt_Ici t)

/-- Start with vertical rows at distance r+1. The transfer has first
nonzero derivative at order r and is already nonzero at every
sufficiently short positive time. -/
theorem delay (r : ℕ) {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0)
    (small : 3 * (|b| + |c|) < 1) :
    let x := start (K := 1) (N := 1) one_pos one_pos (r+1) b c
    let f := transfer b (rows 1 1 (PeriodicIVP.flow.value x))
    0 < observable x ∧ (∀ d < r, jet d f 0 = 0) ∧
      jet r f 0 = (factor 1 1 b 0)^(r+1) * ((c : ℂ)/2) ∧ jet r f 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≠ 0 := by
  intro x f
  have h : Delayed 1 1 (r+1) b c x :=
    start_delayed one_pos one_pos (Nat.succ_pos r) hb hc (by simpa using small)
  have hz : Chain (rows 1 1 (PeriodicIVP.flow.value x)) 1 1 b 1 := by
    have live := (exactWeight x).global_of_pos h.fresh 1 zero_le_one
    simpa only [Nat.cast_one] using chain 1 (N := 1) one_pos (b := b)
      (Arc.of_coast live) (by
        rw [PeriodicIVP.flow.initial]
        exact start_gap one_pos one_pos (r+1) b c)
  have atZero (d : ℕ) : jet d f 0 = jet (d+1) (meanRow 1 x) 0 + jet d (meanRow 1 x) 0 :=
    transfer_jet hz d ⟨le_rfl, one_pos⟩
  have first : jet r f 0 = jet (r+1) (meanRow 1 x) 0 := by
    rw [atZero, h.quiet r (Nat.lt_succ_self _), add_zero]
  refine ⟨h.fresh, ?_, first.trans (by simpa only [Nat.cast_one] using h.leading),
    first.symm ▸ h.nonzero, ?_⟩
  · intro d hd
    rw [atZero, h.quiet _ (by omega), h.quiet _ (by omega), zero_add]
  have near := jet_positive (f := meanRow 1 x) one_pos (fun n => hz.jet_cont n 0)
    (fun n t ht => hz.jet_rate n 0 t ht) h.quiet h.nonzero
  filter_upwards [near, Ioo_mem_nhdsGT one_pos] with t pos ht
  have eq : f t = jet 1 (meanRow 1 x) t + jet 0 (meanRow 1 x) t :=
    transfer_jet hz 0 ⟨ht.1.le, ht.2⟩
  intro zero
  have both := add_pos (pos 1 (by omega)) (pos 0 (by omega))
  rw [← Complex.add_re, ← add_div, ← eq, zero, zero_div, Complex.zero_re] at both
  exact lt_irrefl _ both

end
end APulso.ShearJets
