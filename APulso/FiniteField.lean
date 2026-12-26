import APulso.Approximation

/-! Finite Fourier preparations. Admissibility of the vector field
comes from Toromi. Finite support puts its value back in H⁵. -/

namespace APulso.Slice
open Toromi Toromi.Sobolev Toromi.Lifetime Toromi.GlobalControl
open Toromi.SuccessorProcedure Toromi.PeriodicStability
noncomputable section

def FiniteField (x : State) : Prop :=
  ∃ s : Finset Lattice, ∀ k, k ∉ s → x.val k = 0

namespace FiniteField
variable {x y : State}

theorem add (hx : FiniteField x) (hy : FiniteField y) :
    FiniteField (addKick x y) := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨r,hr⟩ := hy
  refine ⟨s ∪ r,fun k hk => ?_⟩
  simp only [Finset.mem_union,not_or] at hk
  simp [addKick,hs k hk.1,hr k hk.2]

theorem scale (hx : FiniteField x) (r : ℝ) : FiniteField (rescale x r) := by
  obtain ⟨s,hs⟩ := hx
  exact ⟨s,fun k hk => by simp [rescale,hs k hk]⟩

private theorem lift {v : Coeffs} (legal : admissible v)
    (s : Finset Lattice) (off : ∀ k, k ∉ s → v k = 0) :
    ∃ u : State, u.val = v ∧ FiniteField u := by
  refine ⟨⟨v,legal,?_⟩,rfl,s,off⟩
  apply summable_of_ne_finset_zero (s := s)
  intro k hk
  simp [profile,off k hk]

theorem lap (hx : FiniteField x) :
    ∃ v : State, v.val = PeriodicStability.laplacian x.val ∧ FiniteField v := by
  obtain ⟨s,hs⟩ := hx
  refine lift (MildState.even_weight (fun k => -(length k)^2)
    (fun k => by rw [MildState.length_neg]) x.property.1) s (fun k hk => ?_)
  simp [PeriodicStability.laplacian,hs k hk]

theorem product_off {s r : Finset Lattice}
    (hs : ∀ k, k ∉ s → x.val k = 0) (hr : ∀ k, k ∉ r → y.val k = 0)
    (k : Lattice) (hk : k ∉ (s.product r).image (fun z => z.1 + z.2)) :
    bilinear x.val y.val k = 0 := by
  have off (p : Lattice) : advectTerm x.val y.val k p = 0 := by
    by_cases h : p ∈ s
    · have absent : k-p ∉ r := by
        intro inr
        exact hk (Finset.mem_image.mpr ⟨(p,k-p),Finset.mem_product.mpr ⟨h,inr⟩,
          add_sub_cancel _ _⟩)
      simp [advectTerm,hr _ absent]
    simp [advectTerm,hs p h]
  simp [bilinear,off,projection]

theorem product (hx : FiniteField x) (hy : FiniteField y) :
    ∃ v : State, v.val = bilinear x.val y.val ∧ FiniteField v := by
  obtain ⟨s,hs⟩ := hx
  obtain ⟨r,hr⟩ := hy
  have conv : converges x.val y.val :=
    convolution_converges (lower_order x.property.1.1 (by decide) x.property.2)
      (lower_order y.property.1.1 (by decide) y.property.2)
  exact lift (MildState.product_admissible x.property.1 y.property.1 conv)
    ((s.product r).image (fun z => z.1 + z.2)) (product_off hs hr)

/-- The unforced right velocity derivative of finite data is itself
a finite admissible velocity. -/
theorem field (hx : FiniteField x) :
    ∃ v : State, v.val = vectorField 1 x.val ∧ FiniteField v := by
  obtain ⟨a,ha,fa⟩ := hx.lap
  obtain ⟨b,hb,fb⟩ := hx.product hx
  exact ⟨addKick a b,by funext k; simp [addKick,vectorField,ha,hb],fa.add fb⟩

end FiniteField
end
end APulso.Slice
