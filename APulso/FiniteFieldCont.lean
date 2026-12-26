import APulso.FiniteField
import APulso.Primitive

/-! Continuity of the vector field in H⁵ along a fixed finite family.
No uniform bound on frequency across different preparations is used. -/

namespace APulso.Slice.FiniteField
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability
open scoped InnerProductSpace
noncomputable section

variable {ι : Type*} [TopologicalSpace ι]

/-- On fixed finite support, rowwise continuity gives H⁵ continuity. -/
theorem continuous5 (x : ι → State) (s : Finset Lattice)
    (off : ∀ i k, k ∉ s → (x i).val k = 0)
    (cont : ∀ k, Continuous (fun i => (x i).val k)) :
    Continuous (fun i => hilbert5 (x i)) := by
  let single (k : Lattice) := lp.singleContinuousLinearMap ℝ (fun _ : Lattice => CVec) 2 k
  let term (k : Lattice) (i : ι) := single k (length k ^ 5 • (x i).val k)
  have eq : (fun i => hilbert5 (x i)) = fun i => ∑ k ∈ s, term k i := by
    funext i
    apply lp.ext
    funext k
    change length k ^ 5 • (x i).val k = _
    simp only [term,single,lp.singleContinuousLinearMap_apply,lp.coeFn_sum,Finset.sum_apply,
      lp.single_apply,Pi.single_apply]
    by_cases h : k ∈ s
    · simp [h]
    simp [h,off i k h]
  rw [eq]
  exact continuous_finsetSum s (fun k _ =>
    (single k).continuous.comp ((cont k).const_smul (length k ^ 5)))

theorem continuous_family (x : ι → State) (s : Finset Lattice)
    (off : ∀ i k, k ∉ s → (x i).val k = 0)
    (cont : ∀ k, Continuous (fun i => (x i).val k)) :
    ∃ F : ι → State, (∀ i, (F i).val = vectorField 1 (x i).val) ∧
      Continuous (fun i => hilbert5 (F i)) := by
  choose F value _ using fun i => field (show FiniteField (x i) from ⟨s,off i⟩)
  refine ⟨F,value,continuous5 F (s ∪ (s.product s).image (fun z => z.1 + z.2)) ?_ ?_⟩
  · intro i k hk
    simp only [Finset.mem_union,not_or] at hk
    simp [value,vectorField,PeriodicStability.laplacian,off i k hk.1,
      product_off (off i) (off i) k hk.2]
  intro k
  have finite (i : ι) :
      (∑' p, advectTerm (x i).val (x i).val k p) = ∑ p ∈ s, advectTerm (x i).val (x i).val k p :=
    tsum_eq_sum (fun p hp => by simp [advectTerm,off i p hp])
  have sum : Continuous (fun i => ∑ p ∈ s, advectTerm (x i).val (x i).val k p) := by
    apply continuous_finsetSum
    intro p _
    exact ((continuous_const.inner (cont p)).const_mul (-Complex.I)).smul (cont (k-p))
  simp only [value,vectorField,one_smul,PeriodicStability.laplacian,bilinear,finite,projection]
  exact ((cont k).const_smul (-(length k)^2)).add (sum.sub
    (((continuous_const.inner sum).div_const ((length k : ℂ)^2)).smul continuous_const))

/-- The two velocity components of a cubic preparation may have
independent coefficients. -/
theorem continuous_field {x y : State} (hx : FiniteField x) (hy : FiniteField y) :
    ∃ F : ℝ × ℝ → State,
      (∀ p, (F p).val = vectorField 1 (p.1 • x.val + p.2 • y.val)) ∧
      Continuous (fun p => hilbert5 (F p)) := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨r,hr⟩ := hy
  apply continuous_family (fun p : ℝ × ℝ => addKick (rescale x p.1) (rescale y p.2)) (s ∪ r)
  · intro p k hk
    simp only [Finset.mem_union,not_or] at hk
    simp [addKick,rescale,hs k hk.1,hr k hk.2]
  intro k
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

end
end APulso.Slice.FiniteField
