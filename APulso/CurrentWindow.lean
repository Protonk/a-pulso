import APulso.CurrentLinear

/-! A single sine wind couples adjacent rows. On an invariant part of the
vertical data, silence of the mean on any open interval propagates to
the entire profile. -/

namespace APulso.Slice.Current
open Set Filter Complex
open scoped ComplexConjugate
noncomputable section

variable {z : ℤ → ℝ → ℂ} {r a b t : ℝ}

/-- The transport multiplier for horizontal velocity -2r sin y. -/
def sineWind (r : ℝ) (p : ℤ) : ℂ :=
  if p = 1 then (r:ℂ) else if p = -1 then -(r:ℂ) else 0

theorem mass_sineWind (r : ℝ) : mass (sineWind r) = 2 * |r| := by
  unfold mass
  rw [tsum_eq_sum (s := {1,-1})]
  · rw [Finset.sum_pair (by decide : (1:ℤ) ≠ -1)]
    norm_num [sineWind,two_mul]
  intro j h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  simp [sineWind,h.1,h.2]

private theorem two_terms (r t : ℝ) (g : ℤ → ℂ) (j : ℤ) :
    (∑' p : ℤ, sineWind r p * (damp ((p:ℝ)^2) t * g (j-p))) =
      (r:ℂ) * damp 1 t * (g (j-1) - g (j+1)) := by
  rw [tsum_eq_sum (s := {1,-1})]
  · rw [Finset.sum_pair (by decide : (1:ℤ) ≠ -1)]
    norm_num [sineWind,sub_neg_eq_add]
    ring
  intro p h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
  simp [sineWind,h.1,h.2]

theorem sine_law (hz : Current z (sineWind r) 1) (j : ℤ) (ht : 0 ≤ t) :
    HasDerivWithinAt (z j)
      (-(1+(j:ℂ)^2) * z j t + (r:ℂ) * damp 1 t * (z (j-1) t - z (j+1) t)) (Ici t) t := by
  simpa only [ofReal_one,two_terms r t (fun k => z k t)] using hz.law j t ht

private theorem negate_conj (hz : Current z (sineWind r) 1) :
    Current (fun j t => -conj (z j t)) (sineWind r) 1 := by
  refine ⟨hz.rapid,fun j => (conjCLE.continuous.comp_continuousOn (hz.cont j)).neg,?_,?_⟩
  · intro H hH
    obtain ⟨M,m,c⟩ := hz.cap H hH
    exact ⟨M,m,fun i t ht => by simpa only [norm_neg,norm_conj] using c i t ht⟩
  intro j t ht
  have d := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (hz.sine_law j ht)
  simp only [ContinuousLinearEquiv.coe_coe,conjCLE_apply,Function.comp_def] at d
  apply d.neg.congr_deriv
  rw [two_terms r t (fun i => -conj (z i t))]
  simp only [map_add,map_neg,map_one,map_mul,map_sub,map_pow,map_intCast,ofReal_one,damp,
    conj_ofReal]
  ring

private def signAt (j : ℤ) : ℂ := if Even j then 1 else -1

private theorem flip_rows (hz : Current z (sineWind r) 1) :
    Current (fun j t => signAt j * z (-j) t) (sineWind r) 1 := by
  refine ⟨hz.rapid,fun j => (hz.cont (-j)).const_mul _,?_,?_⟩
  · intro H hH
    obtain ⟨M,m,c⟩ := hz.cap H hH
    refine ⟨M,m,fun i t ht => ?_⟩
    have norm : ‖signAt i‖ = 1 := by unfold signAt; split <;> simp
    rw [norm_mul,norm,one_mul]
    exact c _ _ ht
  intro j t ht
  apply ((hz.sine_law (-j) ht).const_mul (signAt j)).congr_deriv
  rw [two_terms r t (fun i => signAt i * z (-i) t)]
  simp only [signAt,Int.even_add_one,Int.even_sub_one,ite_not,ofReal_one,Int.cast_neg,
    neg_sq,show -j-1 = -(j+1) by omega,show -j+1 = -(j-1) by omega]
  split <;> ring

/-- A row silent on an open interval has equal neighbors throughout
that interval, since its right derivative must vanish. -/
theorem equal_neighbors (hz : Current z (sineWind r) 1) (hr : r ≠ 0) (ha : 0 ≤ a)
    {j : ℤ} (zero : ∀ t ∈ Ioo a b, z j t = 0) (t : ℝ) (ht : t ∈ Ioo a b) :
    z (j-1) t = z (j+1) t := by
  have d := hz.sine_law j (ha.trans ht.1.le)
  have flat : HasDerivWithinAt (z j) 0 (Ici t) t := by
    apply (hasDerivAt_const t (0:ℂ)).hasDerivWithinAt.congr_of_eventuallyEq _ (zero t ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with s hs
    exact zero s hs
  have eq := (d.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
    (flat.derivWithin (uniqueDiffWithinAt_Ici t))
  rw [zero t ht,mul_zero,zero_add] at eq
  have pos : (r:ℂ) * damp 1 t ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr hr) (ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left pos)

/-- The two symmetries used in the measurement propagate independently. -/
theorem reflect_at (hz : Current z (sineWind r) 1)
    (reflect : ∀ j, z (-j) 0 = (if Even j then (1:ℂ) else -1) * z j 0)
    (ht : 0 ≤ t) (j : ℤ) :
    z (-j) t = (if Even j then (1:ℂ) else -1) * z j t := by
  have h : z (-j) t = signAt (-j) * z (- -j) t := by
    apply hz.unique hz.flip_rows zero_le_one _ _ ht
    intro k
    rw [reflect]
    unfold signAt
    split <;> simp
  simpa [signAt] using h

theorem imaginary_at (hz : Current z (sineWind r) 1)
    (imag : ∀ j, (z j 0).re = 0) (ht : 0 ≤ t) (j : ℤ) : (z j t).re = 0 := by
  have e : z j t = -conj (z j t) := by
    apply hz.unique hz.negate_conj zero_le_one _ _ ht
    intro k
    apply Complex.ext <;> simp [imag]
  exact neg_eq_self.mp (by simpa using congrArg Complex.re e.symm)

/-- Imaginary initial rows with alternating reflection symmetry include
all odd sine profiles. For this class any open window of exact mean
readings detects a nonzero profile. -/
theorem window (hz : Current z (sineWind r) 1) (hr : r ≠ 0)
    (imag : ∀ j, (z j 0).re = 0)
    (reflect : ∀ j, z (-j) 0 = (if Even j then (1:ℂ) else -1) * z j 0)
    (ha : 0 ≤ a) (silent : ∀ t ∈ Ioo a b, (z 0 t).im = 0)
    (t : ℝ) (ht : t ∈ Ioo a b) (j : ℤ) : z j t = 0 := by
  have symm (i : ℤ) (s : ℝ) (hs : s ∈ Ioo a b) : z i s = signAt i * z (-i) s := by
    simpa [signAt] using hz.reflect_at reflect (ha.trans hs.1.le) (-i)
  have zero : ∀ s ∈ Ioo a b, z 0 s = 0 :=
    fun s hs => Complex.ext (hz.imaginary_at imag (ha.trans hs.1.le) 0) (silent s hs)
  have one (s : ℝ) (hs : s ∈ Ioo a b) : z 1 s = 0 := by
    have e : z (-1) s = z 1 s := by simpa using hz.equal_neighbors hr ha zero s hs
    have h : z 1 s = -z (-1) s := by simpa [signAt] using symm 1 s hs
    rw [e] at h
    exact neg_eq_self.mp h.symm
  have pos (n : ℕ) : ∀ s ∈ Ioo a b, z n s = 0 := by
    induction n using Nat.twoStepInduction with
    | zero => simpa using zero
    | one => simpa using one
    | more n prev mid =>
      intro s hs
      have e := hz.equal_neighbors hr ha mid s hs
      rw [show ((n+1:ℕ):ℤ)-1 = n by omega,
        show ((n+1:ℕ):ℤ)+1 = ((n+2:ℕ):ℤ) by omega] at e
      exact e.symm.trans (prev _ hs)
  rcases le_total 0 j with hj|hj
  · simpa only [Int.natAbs_of_nonneg hj] using pos j.natAbs t ht
  rw [symm j t ht]
  have e : z (-j) t = 0 := by
    simpa only [Int.natAbs_of_nonneg (neg_nonneg.mpr hj)] using pos (-j).natAbs t ht
  rw [e,mul_zero]

end
end APulso.Slice.Current
