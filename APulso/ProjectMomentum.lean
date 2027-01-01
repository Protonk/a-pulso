import APulso.SmoothArrival

/-! Test physical momentum before projecting the prescribed force. The
supplied pressure can have an arbitrary spatial mean. Its Fourier
coefficients need not be those of the canonical pressure of the arc. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.TorusSeries Toromi.Lifetime.Approximation Set
open scoped ContDiff InnerProductSpace
noncomputable section

/-- Require the equation only at interior dates, in paper units. -/
def Momentum (V : ℝ → Fin 3 → Point → ℂ) (P : ℝ → Point → ℂ)
    (F : ℝ → Fin 3 → Point → ℂ) (s H : ℝ) : Prop :=
  ∀ t ∈ Ioo s H, ∀ j x, HasDerivAt (fun r => V r j x)
    ((∑ i, dx i (dx i (V t j)) x) - (∑ i, V t i x * dx i (V t j) x) -
      dx j (P t) x + F t j x) t

namespace Momentum

private def gradient (k : Lattice) (z : ℂ) : CVec := (Complex.I * z) • freq k

private theorem gradient_apply (k : Lattice) (z : ℂ) (j : Fin 3) :
    gradient k z j = symbol j k * z := by
  have h : freq k j = (vector k j : ℝ) := by fin_cases j <;> simp [freq,vector]
  change (Complex.I * z) * freq k j = _
  rw [h,symbol]
  ring

private theorem kill (k : Lattice) (z : ℂ) : projector k (gradient k z) = 0 := by
  change projection k _ = 0
  by_cases h : k = 0
  · have ez : freq 0 = 0 := by ext j; fin_cases j <;> simp [freq]
    simp [h,projection,gradient,ez]
  have pos : 0 < length k := zero_lt_one.trans_le (frequency_gap h)
  have nf : ‖freq k‖ = length k := by
    simp [length,EuclideanSpace.norm_eq,vector,freq,Fin.sum_univ_three,Complex.norm_intCast]
  have sq : inner ℂ (freq k) (freq k) = (length k : ℂ)^2 := by
    rw [inner_self_eq_norm_sq_to_K,nf]
    rfl
  have nz : (length k : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [projection,gradient,inner_smul_right,sq,mul_div_cancel_right₀ _ (pow_ne_zero _ nz),sub_self]

private theorem fixes_field (a : State) (k : Lattice) :
    projector k (vectorField 1 a.val k) = vectorField 1 a.val k := by
  have tr : inner ℂ (freq k) (vectorField 1 a.val k) = 0 := by
    rw [vectorField,one_smul,inner_add_right,bilinear,projected_transverse,add_zero,
      PeriodicStability.laplacian]
    change inner ℂ (freq k) (((-(length k)^2 : ℝ) : ℂ) • a.val k) = 0
    rw [inner_smul_right,a.property.1.2.2,mul_zero]
  change projection k _ = _
  simp [projection,tr]

private theorem read_sum {v : Coeffs} {p : Lattice → ℂ}
    (hv : ∀ j, Summable (fun k => ‖v k j‖))
    (hp : Summable (fun k => ‖p k‖))
    (hd : ∀ j, Summable (fun k => ‖symbol j k * p k‖)) (j : Fin 3) (k : Lattice) :
    Interpretation.fourierCoeff (fun x y z =>
      (velocity v j + dx j (series p)) (TorusExtraction.point x y z))
      (EndpointConversion.wave k) = (v k + gradient k (p k)) j := by
  have eq : velocity v j + dx j (series p) = series (fun l => v l j + symbol j l * p l) := by
    funext x
    rw [Pi.add_apply,derivative _ hp (hd j),TorusCalculus.series_add (hv j) (hd j)]
    rfl
  have sm : Summable (fun k => ‖v k j + symbol j k * p k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_add_le _ _) ((hv j).add (hd j))
  rw [eq,TorusExtraction.extract _ sm k]
  change _ = v k j + gradient k (p k) j
  rw [gradient_apply]

variable {s H : ℝ} {u : ℝ → State} {f : ℝ → Coeffs} {p : ℝ → Lattice → ℂ}

private theorem equation (st : s < H) (hu : Rows (Icc s H) 1 (fun r => (u r).val))
    (hf : Rows (Icc s H) 0 f) (hp : Rows (Icc s H) 0 p)
    (law : Momentum (fun t => velocity (u t).val) (fun t => series (p t))
      (fun t => velocity (f t)) s H)
    (t : ℝ) (inside : t ∈ Ioo s H) (k : Lattice) :
    HasDerivWithinAt (fun r => (u r).val k)
      (vectorField 1 (u t).val k + projection k (f t k)) (Icc s H) t := by
  have rows := hu.lower
  have ht := Ioo_subset_Icc_self inside
  obtain ⟨_,v,hv,d⟩ := hu
  let w := vectorField 1 (u t).val + f t
  let q := TorusPressure.pressure (u t).val
  have balance (j : Fin 3) :
      velocity (v t) j + dx j (series (p t)) = velocity w j + dx j (series q) := by
    funext x
    have eq := (uniqueDiffOn_Icc st t ht).eq_deriv _
      (rows.velocity_derivative hv d ht j x) (law t inside j x).hasDerivWithinAt
    dsimp only [Pi.add_apply,w,q]
    rw [eq,rows.velocity_rhs hf ht j x]
    abel
  have sm (i : ℕ) : Summable (fun k => length k ^ i * ‖p t k‖) := by
    obtain ⟨b,sb,bound⟩ := hp.rapid.majorant i
    exact Summable.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (norm_nonneg _)) (bound t ht) sb
  have hd (j : Fin 3) : Summable (fun k => ‖symbol j k * p t k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) (sm 1)
    simp only [norm_mul,symbol,Complex.norm_I,one_mul,Complex.norm_real,pow_one]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (vector l) j) (norm_nonneg _)
  have coeff : v t k + gradient k (p t k) = w k + gradient k (q k) := by
    ext j
    have hq := (u t).property
    rw [← read_sum (hv.component_sum ht) (by simpa using sm 0) hd j k, balance j,
      read_sum ((rows.field.add hf).component_sum ht) (TorusPressure.summable_pressure hq.1 hq.2)
        (TorusPressure.summable_gradient hq.1 hq.2)]
  have eq := congrArg (projector k) coeff
  simp only [map_add,kill,add_zero,w,Pi.add_apply,fixes_field] at eq
  have fixed (r : ℝ) : projector k ((u r).val k) = (u r).val k := by
    change projection k _ = _
    simp [projection,(u r).property.1.2.2]
  have der := (projector k).hasFDerivAt.comp_hasDerivWithinAt t (d t ht k)
  exact (der.congr (fun r _ => (fixed r).symm) (fixed t).symm).congr_deriv eq

/-- Recover the projected equation and strong continuity. The pressure
and the unprojected force enter the physical equation separately. -/
theorem arc (st : s < H) (hu : Rows (Icc s H) 1 (fun r => (u r).val))
    (hf : Rows (Icc s H) 0 f) (hp : Rows (Icc s H) 0 p)
    (law : Momentum (fun t => velocity (u t).val) (fun t => series (p t))
      (fun t => velocity (f t)) s H) :
    Arc u (fun t k => projection k (f t k)) s H := by
  refine ⟨hu.lower.hilbert3_continuous, fun t ht k => ?_⟩
  have e := equation st hu hf hp law
  have right := hu.lower.field.add hf.project
  obtain ⟨_,v,hv,d⟩ := hu
  have inside : EqOn (fun r => v r k)
      (fun r => vectorField 1 (u r).val k + projection k (f r k)) (Ioo s H) :=
    fun r hr => (uniqueDiffOn_Icc st r (Ioo_subset_Icc_self hr)).eq_deriv _
      (d r (Ioo_subset_Icc_self hr) k) (e r hr k)
  have onSlab := inside.of_subset_closure (hv.cont k) (right.cont k)
    Ioo_subset_Icc_self (by rw [closure_Ioo st.ne])
  have h := Ico_subset_Icc_self ht
  exact ((d t h k).congr_deriv (onSlab h)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

end Momentum
end
end APulso
