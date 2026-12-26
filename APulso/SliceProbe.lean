import APulso.AllQuiet

/-! One horizontal sine kick changes the first derivative by a single
transverse Fourier measurement. The kick itself is silent. -/

namespace APulso.Slice
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.SuccessorProcedure Toromi.Lifetime
open Set
open scoped ComplexConjugate
noncomputable section

/-- An intervention d sin y in the horizontal component. -/
def probe (d : ℝ) := Wave.sine (horizontal one_pos) d

theorem probe_cost (d : ℝ) : minusOne (probe d).val = |d| := by
  simp [probe,Wave.sine_size,horizontal_length,horizontal_norm]

theorem probe_silent (d : ℝ) (k : ℕ) : (probe d).val (k,0,0) = 0 := by
  apply Wave.rows_off
  simp [horizontal]

namespace Band
variable {f g : ℤ → ℂ} {hf : Band f} {hg : Band g} {d : ℝ}

private def tone (d : ℝ) (p : ℤ) : ℂ :=
  if p = 1 then -Complex.I * (d/2) else if p = -1 then Complex.I * (d/2) else 0

private theorem tone_band (d : ℝ) : Band (tone d) := by
  refine ⟨fun n => summable_of_ne_finset_zero (s := {1,-1}) ?_, by simp [tone], ?_⟩
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp
    simp [tone,hp.1,hp.2]
  intro p
  have eq : conj (2:ℂ) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
  by_cases e : p = 1
  · subst p; norm_num [tone,eq]
  by_cases h : p = -1
  · subst p; norm_num [tone,eq]
  simp [tone,h,e,neg_eq_iff_eq_neg]

theorem add (hf : Band f) (hg : Band g) : Band (fun p => f p + g p) := by
  refine ⟨fun n => ?_,by simp [hf.zero,hg.zero],fun p => by simp [hf.real,hg.real]⟩
  apply Summable.of_nonneg_of_le (fun p => by positivity) _ ((hf.rapid n).add (hg.rapid n))
  intro p
  simp only [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

private theorem sine_eq (d : ℝ) : shear (tone_band d) = probe d := by
  apply Subtype.ext
  funext p
  rcases p with ⟨k,j,l⟩
  by_cases h : k = 0 ∧ l = 0
  · obtain ⟨rfl,rfl⟩ := h
    ext i
    fin_cases i <;> simp [shear_row,probe,Wave.sine,Wave.harmonic,Wave.rows,horizontal,tone] <;> split_ifs <;> simp
  have off : (k,j,l) ∉ ({(horizontal one_pos).k,-(horizontal one_pos).k} : Finset Lattice) := by
    simp [horizontal]; grind
  simp [probe,Wave.sine,Wave.harmonic,Wave.rows_off _ _ off,shear,line,h]

private theorem shift (hf : Band f) (hg : Band g) (d : ℝ) :
    addKick (pair hf hg) (probe d) = pair (hf.add (tone_band d)) hg := by
  rw [← sine_eq]
  have sum : (shear (hf.add (tone_band d))).val = (shear hf).val + (shear (tone_band d)).val := by
    funext k
    ext i
    simp only [shear,line,Pi.add_apply,PiLp.add_apply]
    split_ifs <;> by_cases h : i = 0 <;> simp [h]
  apply Subtype.ext
  simp only [pair,addKick,sum]
  abel

/-- For any shear, one row of the transport equation reads a correlation. -/
theorem opening (live : 0 < observable (pair hf hg)) :
    meanRow 1 (pair hf hg) 0 = 0 ∧
    HasDerivWithinAt (meanRow 1 (pair hf hg))
      (-Complex.I * ∑' p : ℤ, f p * g (-p)) (Ici 0) 0 := by
  have e : meanRow 1 (pair hf hg) 0 = 0 := by simp [meanRow,init,hg.zero]
  refine ⟨e,?_⟩
  apply ((current live 1).law 0 0 le_rfl).congr_deriv
  simp only [init,if_true,hg.zero,mul_zero,zero_add,damp_zero,one_mul,Nat.cast_one,
    mul_one,zero_sub,← tsum_mul_left,mul_assoc]

theorem probed (sep : Apart f g) (live : 0 < observable (addKick (pair hf hg) (probe d))) :
    let y := addKick (pair hf hg) (probe d)
    meanRow 1 y 0 = 0 ∧
    HasDerivWithinAt (meanRow 1 y) (Complex.I * d * (g 1).im) (Ici 0) 0 := by
  rw [shift] at live ⊢
  have q := opening live
  refine ⟨q.1,q.2.congr_deriv ?_⟩
  have old : HasSum (fun p : ℤ => f p * g (-p)) 0 := by
    simpa using sep 0 1
  have new : HasSum (fun p : ℤ => tone d p * g (-p))
      (tone d 1 * g (-1) + tone d (-1) * g 1) := by
    have e : HasSum (fun p => tone d p * g (-p)) (∑ p ∈ ({1,-1} : Finset ℤ), tone d p * g (-p)) :=
      hasSum_sum_of_ne_finset_zero (s := ({1,-1} : Finset ℤ))
      (f := fun p => tone d p * g (-p)) (fun p hp => by
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp
        simp [tone,hp.1,hp.2])
    simpa [Finset.sum_pair (by decide : (1:ℤ) ≠ -1)] using e
  simp only [add_mul]
  rw [(old.add new).tsum_eq,zero_add,hg.real]
  norm_num [tone]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

theorem probe_live (x : State) (small : minusOne x.val ≤ 5*(1/64)) {d : ℝ}
    (hd : |d| ≤ 1/8) : 0 < observable (addKick x (probe d)) := by
  have e : minusOne (addKick x (probe d)).val ≤ minusOne x.val + |d| := by
    rw [← probe_cost]
    exact ((NegativeBound.state x).add (NegativeBound.state _)).total
  exact lt_of_lt_of_le (by linarith only [small,hd,e]) (terminal_floor _)

end Band
end
end APulso.Slice
