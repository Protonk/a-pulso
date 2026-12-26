import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A finite chain of real first-order equations has only finitely
many zeros unless the top function vanishes on the entire half-line.
An integrating factor and Rolle's theorem suffice, including for
repeated rates and for zeros at the join. -/

namespace APulso
open Set MeasureTheory
noncomputable section

/-- Successively applying D − r for the listed rates annihilates f.
Derivatives are required only strictly after the starting time. -/
def RealRates (H : ℝ) : List ℝ → (ℝ → ℝ) → Prop
  | [], f => EqOn f 0 (Ici H)
  | r :: rs, f => ContinuousOn f (Ici H) ∧ ∃ g, RealRates H rs g ∧
      ∀ t, H < t → HasDerivAt f (r * f t + g t) t

namespace RealRates

variable {H : ℝ} {rs : List ℝ} {f g : ℝ → ℝ}

theorem zero (rs : List ℝ) (hf : EqOn f 0 (Ici H)) : RealRates H rs f := by
  induction rs generalizing f with
  | nil => exact hf
  | cons r l ih =>
    refine ⟨continuousOn_const.congr hf, 0, ih (fun _ _ => rfl), ?_⟩
    intro t ht
    rw [hf ht.le, Pi.zero_apply,mul_zero, zero_add]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with x hx using hf (le_of_lt hx)

theorem combine (hf : RealRates H rs f) (hg : RealRates H rs g) (a b : ℝ) :
    RealRates H rs (fun x => a*f x + b*g x) := by
  induction rs generalizing f g with
  | nil =>
    rw [RealRates] at *
    intro x hx
    simp only [hf hx,hg hx,Pi.zero_apply,mul_zero,zero_add]
  | cons r l ih =>
    obtain ⟨cf,u,hu,df⟩ := hf
    obtain ⟨cg,v,hv,dg⟩ := hg
    refine ⟨(cf.const_mul _).add (cg.const_mul _),_,ih hu hv,fun t ht => ?_⟩
    apply (((df t ht).const_mul a).add ((dg t ht).const_mul b)).congr_deriv
    ring

theorem append (hf : RealRates H rs f) (l : List ℝ) : RealRates H (rs ++ l) f := by
  induction rs generalizing f with
  | nil => exact zero _ hf
  | cons r rs ih =>
    obtain ⟨cf,u,hu,df⟩ := hf
    exact ⟨cf,u,ih hu,df⟩

theorem prepend (hf : RealRates H rs f) (r : ℝ) : RealRates H (r :: rs) f := by
  induction rs generalizing f r with
  | nil => exact zero _ hf
  | cons q l ih =>
    obtain ⟨cf,u,hu,df⟩ := hf
    have old : RealRates H (q :: l) f := ⟨cf,u,hu,df⟩
    refine ⟨cf,_,old.combine (ih hu q) (q-r) 1,fun t ht => ?_⟩
    apply (df t ht).congr_deriv
    ring

theorem prependList (hf : RealRates H rs f) (l : List ℝ) : RealRates H (l ++ rs) f := by
  induction l with
  | nil => exact hf
  | cons r l ih => exact ih.prepend r

/-- Multiplication by the remaining unit shear shifts all rates down by one. -/
theorem shift (hf : RealRates H rs f) (s : ℝ) :
    RealRates H (rs.map (fun r => r-1)) (fun t => Real.exp (-(t-s)) * f t) := by
  induction rs generalizing f with
  | nil =>
    rw [RealRates] at hf
    change EqOn _ _ _
    intro x hx
    simp only [hf hx,Pi.zero_apply,mul_zero]
  | cons r l ih =>
    obtain ⟨cf,u,hu,df⟩ := hf
    refine ⟨ContinuousOn.mul (by fun_prop) cf,_,ih hu,fun t ht => ?_⟩
    have d : HasDerivAt (fun x => Real.exp (-(x-s))) (-Real.exp (-(t-s))) t := by
      simpa using ((hasDerivAt_id' t).sub_const s).neg.exp
    apply (d.mul (df t ht)).congr_deriv
    ring

/-- Between two distinct zeros of the solution lies a zero of its input.
If the latter set is finite, the former injects into its power set by
recording which input zeros have been passed. -/
private theorem rolle {r : ℝ} (cf : ContinuousOn f (Ici H))
    (df : ∀ t, H < t → HasDerivAt f (r * f t + g t) t)
    (inf : {x | H ≤ x ∧ f x = 0}.Infinite) :
    {x | H ≤ x ∧ g x = 0}.Infinite ∧ (EqOn g 0 (Ici H) → EqOn f 0 (Ici H)) := by
  let w t := Real.exp (-r*t) * f t
  let v t := Real.exp (-r*t) * g t
  have cw : ContinuousOn w (Ici H) := ContinuousOn.mul (by fun_prop) cf
  have dw (t : ℝ) (ht : H < t) : HasDerivAt w (v t) t := by
    apply ((((hasDerivAt_id' t).const_mul (-r)).exp).mul (df t ht)).congr_deriv
    unfold v
    ring
  let Z := {x | H ≤ x ∧ g x = 0}
  constructor
  · intro finite
    let seen (x : ℝ) := Z ∩ Iio x
    have mono {x y : ℝ} (hx : H ≤ x ∧ f x = 0) (hy : H ≤ y ∧ f y = 0)
        (lt : x < y) : seen x ≠ seen y := by
      have eq : w x = w y := by simp [w,hx.2,hy.2]
      obtain ⟨u,hu,zero⟩ := exists_hasDerivAt_eq_zero (f' := v) lt
        (cw.mono (fun _ ht => hx.1.trans ht.1)) eq (fun t ht => dw t (hx.1.trans_lt ht.1))
      have hit : u ∈ Z := ⟨hx.1.trans hu.1.le,(mul_eq_zero.mp zero).resolve_left
        (Real.exp_pos _).ne'⟩
      intro same
      have e : u ∈ seen x := same.symm ▸ (show u ∈ seen y from ⟨hit,hu.2⟩)
      exact hu.1.not_ge (le_of_lt e.2)
    apply inf
    apply Set.Finite.of_injOn (f := seen) (t := 𝒫 Z)
      (fun _ _ => inter_subset_left) _ finite.powerset
    intro x hx y hy eq
    exact le_antisymm (le_of_not_gt (fun h => mono hy hx h eq.symm))
      (le_of_not_gt (fun h => mono hx hy h eq))
  · intro hg x hx
    have flat (y : ℝ) (hy : H ≤ y) : w y = w H := by
      have der (t : ℝ) (ht : t ∈ Ioo H y) : HasDerivAt w 0 t := by
        simpa [v,hg ht.1.le] using dw t ht.1
      have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy
        (cw.mono Icc_subset_Ici_self) (f' := fun _ => 0) der intervalIntegrable_const
      simpa [sub_eq_zero] using eq.symm
    obtain ⟨y,hy,hf⟩ := inf.nonempty
    have eq := (flat x hx).trans (flat y hy).symm
    simpa [w,hf,Real.exp_ne_zero] using eq

theorem zero_of_infinite (hf : RealRates H rs f)
    (inf : {x | H ≤ x ∧ f x = 0}.Infinite) : EqOn f 0 (Ici H) := by
  induction rs generalizing f with
  | nil => exact hf
  | cons r l ih =>
    obtain ⟨cf,u,hu,df⟩ := hf
    obtain ⟨many,flat⟩ := rolle cf df inf
    exact flat (ih hu many)

end RealRates
end
end APulso
