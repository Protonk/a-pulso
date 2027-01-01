import APulso.ModeShift
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Starting from a smooth periodic scalar field on the cover, recover an
absolutely summable Fourier series in the paper's coordinates. First compare
the two coefficient maps on monomials, then use density in the uniform norm.
This supplies the translation law needed for decay before inversion. -/

namespace APulso.PeriodicSynthesis
open Toromi Toromi.Sobolev Toromi.TorusSeries Set Topology Real UnitAddTorus
open scoped ContDiff InnerProductSpace
noncomputable section

private abbrev Torus := UnitAddTorus (Fin 3)
private abbrev Field := C(Torus, ℂ)

private def key : Lattice ≃ (Fin 3 → ℤ) where
  toFun k := ![k.1,k.2.1,k.2.2]
  invFun n := (n 0,n 1,n 2)
  left_inv _ := rfl
  right_inv n := by funext j; fin_cases j <;> rfl

private def reduce (x : Point) : Torus := fun j => (x j : UnitAddCircle)

private theorem quotient : IsQuotientMap reduce := by
  have h : IsOpenQuotientMap reduce :=
    IsOpenQuotientMap.piMap (A := fun _ : Fin 3 => ℝ) (B := fun _ => UnitAddCircle)
      (f := fun _ x => (x : UnitAddCircle)) fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact h.isQuotientMap

private def cover (x : Point) : Torus := reduce ((2*π)⁻¹ • x)

private theorem descends {F : Point → ℂ} (cf : Continuous F)
    (period : ∀ x j, F (line x j (2 * π)) = F x) :
    ∃ f : Field, ∀ x, f (cover x) = F x := by
  let G (x : Point) := F ((2*π) • x)
  have step (j : Fin 3) : Function.Periodic G (Pi.single j 1) := by
    intro x
    have eq : (2*π) • (x + Pi.single j 1) = line ((2*π) • x) j (2*π) := by
      funext i
      simp [Pi.single_apply,line,mul_add,mul_ite]
    exact (congrArg F eq).trans (period _ _)
  have lift : Function.FactorsThrough G reduce := by
    intro x y eq
    have shift (j : Fin 3) : ∃ n : ℤ, n • (1:ℝ) = x j - y j := by
      rw [← AddCircle.coe_eq_zero_iff,AddCircle.coe_sub,sub_eq_zero]
      exact congrFun eq j
    choose n hn using shift
    have rep : x-y = n 0 • (Pi.single 0 1 : Point) +
        n 1 • (Pi.single 1 1 : Point) + n 2 • (Pi.single 2 1 : Point) := by
      funext i
      fin_cases i <;> simp [← hn]
    have h := (((step 0).zsmul (n 0)).add_period ((step 1).zsmul (n 1))).add_period
      ((step 2).zsmul (n 2))
    rw [← rep] at h
    simpa using h y
  obtain ⟨f,eq⟩ := (Function.factorsThrough_iff G).mp lift
  have cg : Continuous G := cf.comp (f := fun x : Point => (2*π) • x) (by fun_prop)
  have c : Continuous f := quotient.continuous_iff.mpr (eq ▸ cg)
  refine ⟨⟨f,c⟩,fun x => ?_⟩
  change (f ∘ reduce) _ = _
  rw [← eq]
  exact congrArg F (smul_inv_smul₀ (by positivity : 2*π ≠ 0) x)

private theorem monomial (k : Lattice) (x : Point) :
    mFourier (key k) (cover x) = character k x := by
  simp only [mFourier, ContinuousMap.coe_mk, cover, reduce, Pi.smul_apply, smul_eq_mul,
    fourier_coe_apply, Fin.prod_univ_three, ← Complex.exp_add, character]
  congr 1
  simp [show key k 0 = k.1 from rfl,show key k 1 = k.2.1 from rfl,
    show key k 2 = k.2.2 from rfl,angle,vector,Fin.sum_univ_three]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp

private def cell (x : Point) : C(↥Extract.cube, Torus) :=
  ⟨fun w => cover (x+w.val), quotient.continuous.comp (by fun_prop)⟩

private def sample (x : Point) (k : Lattice) : Field →L[ℝ] ℂ :=
  (Extract.read k).comp (ContinuousMap.compCLM ℝ ℂ (cell x))

local instance : MeasureTheory.MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
open MeasureTheory
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def coefficient (k : Lattice) : Field →L[ℂ] ℂ :=
  (innerSL ℂ (mFourierLp 2 (key k))).comp (ContinuousMap.toLp 2 volume ℂ)

private theorem coefficient_apply (k : Lattice) (f : Field) :
    coefficient k f = mFourierCoeff f (key k) := by
  rw [← mFourierCoeff_toLp,← mFourierBasis_repr,HilbertBasis.repr_apply_apply,coe_mFourierBasis]
  rfl

private theorem sample_wave (x : Point) (k p : Lattice) (z : ℂ) :
    sample x k (z • mFourier (key p)) = character k x * (z * coefficient k (mFourier (key p))) := by
  let a (l : Lattice) := if l = p then z else 0
  have summ : Summable (fun l => ‖a l‖) :=
    summable_of_ne_finset_zero (s := {p}) (fun l h => by simp [a,show l ≠ p by simpa using h])
  have coeff : coefficient k (mFourier (key p)) = if k = p then 1 else 0 := by
    change inner ℂ (mFourierLp 2 (key k)) (mFourierLp 2 (key p)) = _
    simp only [orthonormal_iff_ite.mp orthonormal_mFourier,key.injective.eq_iff]
  rw [coeff,show z * (if k = p then 1 else 0) = a k by simp [a,mul_ite]]
  apply Extract.shifted summ k x ((z • mFourier (key p)).comp (cell x))
  intro w
  change z * mFourier (key p) (cover (x+w.val)) = _
  rw [monomial,series,tsum_eq_single p]
  · simp [a,mul_comm]
  intro l ne
  simp [a,ne]

private theorem translated (x : Point) (k : Lattice) (f : Field) :
    sample x k f = character k x * coefficient k f := by
  let P : Set Field := {h | sample x k h = character k x * coefficient k h}
  have closed : IsClosed P :=
    isClosed_eq (sample x k).continuous ((coefficient k).continuous.const_mul _)
  let M := Submodule.span ℂ (range (mFourier (d := Fin 3)))
  have inc : (M : Set Field) ⊆ P := by
    intro g hg
    have all : ∀ z : ℂ, sample x k (z • g) = character k x * (z * coefficient k g) := by
      change g ∈ Submodule.span ℂ _ at hg
      induction hg using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨n,rfl⟩ := hv
        obtain ⟨p,rfl⟩ := key.surjective n
        exact sample_wave x k p
      | zero => simp
      | add a b _ _ ha hb =>
        intro z
        rw [smul_add z a b,map_add,ha z,hb z,map_add,mul_add,mul_add]
      | smul c a _ ha =>
        intro z
        rw [smul_smul,ha (z*c),map_smul,smul_eq_mul,mul_assoc z]
    simpa [P] using all 1
  have dense : f ∈ closure (M : Set Field) := by
    rw [← Submodule.topologicalClosure_coe,show M.topologicalClosure = ⊤ from
      span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  exact closure_minimal inc closed dense

end
end APulso.PeriodicSynthesis

namespace APulso
open Toromi Toromi.Sobolev Toromi.TorusSeries Set Real UnitAddTorus PeriodicSynthesis
open scoped ContDiff

/-- Absolute pointwise inversion on the three-dimensional periodic cover.
No sign, reality, mean or solenoidality hypothesis enters this step. -/
theorem periodic_synthesis {F : Point → ℂ} (smooth : ContDiff ℝ ∞ F)
    (period : ∀ x j, F (line x j (2 * π)) = F x) :
    ∃ a : Lattice → ℂ, Summable (fun k => ‖a k‖) ∧ series a = F := by
  obtain ⟨f,hf⟩ := descends smooth.continuous period
  let a (k : Lattice) := mFourierCoeff f (key k)
  have rapid : Rapid (Icc 0 1) (fun _ => a) := by
    apply rapid_of_translated_read smooth
    intro x k g hg
    have eq : g = f.comp (cell x) :=
      ContinuousMap.ext fun w => (hg w).trans (hf _).symm
    rw [eq]
    change sample x k f = _
    rw [translated,coefficient_apply]
  obtain ⟨b,sb,bd⟩ := rapid.majorant 0
  have summ : Summable (fun k => ‖a k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => by
      simpa using bd 0 (left_mem_Icc.mpr zero_le_one) k) sb
  refine ⟨a,summ,?_⟩
  have all : Summable (mFourierCoeff f) := key.summable_iff.mp summ.of_norm
  funext x
  have sum := hasSum_mFourier_series_apply_of_summable all (cover x)
  rw [series,← hf x,← sum.tsum_eq,← key.tsum_eq]
  apply tsum_congr
  intro k
  simp only [monomial,smul_eq_mul,a,mul_comm]

end APulso
