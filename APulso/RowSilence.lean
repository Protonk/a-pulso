import APulso.RowLinearity
import APulso.Signal

/-! The two driven Fourier rows have identical, purely imaginary excess.
A zero of the measured signal is a genuine zero of both complex rows. -/

namespace APulso.Nine
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability Set Complex
open scoped ComplexConjugate
noncomputable section

variable {z : ℤ → ℝ → ℂ} {a : ℝ → ℝ} {ε s H : ℝ}

namespace RowSystem

private theorem reverse (hz : RowSystem z a ε s H) :
    RowSystem (fun i => z (-i)) a ε s H := by
  obtain ⟨M,cap⟩ := hz.bounded
  refine ⟨fun i => hz.cont (-i), ⟨M,fun i => cap (-i)⟩,fun i => hz.init (-i),?_⟩
  intro i t ht
  have len : length (key (-i))^2 = length (key i)^2 := by
    simp [key,length,vector,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  have dir : direction (-i) = direction i := by
    simp only [direction, show (-i = 1 ∨ -i = -1) ↔ (i = 1 ∨ i = -1) by omega]
  apply (hz.law (-i) t ht).congr_deriv
  simp only [len, dir, feed, show -i-1 = -(i+1) by omega, show -i+1 = -(i-1) by omega]
  rw [add_comm (z (-(i+1)) t)]

private theorem flip_source (i : ℤ) :
    (-1:ℂ)^i * conj (direction i) = direction i := by
  by_cases h : i = 1 ∨ i = -1
  · rcases h with rfl|rfl <;> simp [direction]
  · simp [direction, h]

private theorem flip (hz : RowSystem z a ε s H) :
    RowSystem (fun i t => (-1:ℂ)^i * conj (z i t)) a ε s H := by
  constructor
  · intro i
    exact continuousOn_const.mul (conjCLE.continuous.comp_continuousOn (hz.cont i))
  · obtain ⟨M,cap⟩ := hz.bounded
    refine ⟨M, fun i t ht => ?_⟩
    simpa only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Complex.norm_conj] using cap i t ht
  · intro i
    simp [hz.init]
  · intro i t ht
    have d := conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hz.law i t ht)
    simp only [ContinuousLinearEquiv.coe_coe, conjCLE_apply, Function.comp_def] at d
    apply (d.const_mul ((-1:ℂ)^i)).congr_deriv
    have nz : (-1:ℂ) ≠ 0 := by norm_num
    simp only [real_smul, feed, map_add, map_mul, map_neg, map_div₀,
      conj_ofReal, conj_I, map_ofNat, zpow_add₀ nz, zpow_sub₀ nz, zpow_one, div_neg, div_one]
    linear_combination (input a s t : ℂ) * flip_source i

theorem reflect (hz : RowSystem z a ε s H) (st : s ≤ H) (small : |ε| * (H-s) < 1)
    (i : ℤ) : z i H = z (-i) H := hz.unique hz.reverse st small i

/-- Even rows are real and odd rows are purely imaginary. -/
theorem parity (hz : RowSystem z a ε s H) (st : s ≤ H) (small : |ε| * (H-s) < 1)
    (i : ℤ) : z i H = (-1:ℂ)^i * conj (z i H) := hz.unique hz.flip st small i

theorem restrict (hz : RowSystem z a ε s H) {r : ℝ} (hr : r ≤ H) : RowSystem z a ε s r := by
  obtain ⟨M,cap⟩ := hz.bounded
  exact ⟨fun i => (hz.cont i).mono (Icc_subset_Icc_right hr),
    ⟨M,fun i t ht => cap i t ⟨ht.1,ht.2.trans hr⟩⟩,hz.init,
    fun i t ht => hz.law i t ⟨ht.1,ht.2.trans_le hr⟩⟩

end RowSystem

variable {u : ℝ → State}

/-- The scalar test recovers each of the two complex driven rows. -/
theorem driven_rows (hz : RowSystem (change u a ε) a ε s H) (ne : ε ≠ 0)
    (st : s ≤ H) (small : |ε| * (H-s) < 1) :
    row (u H) 1 = -I * test (u H) ∧ row (u H) (-1) = -I * test (u H) := by
  have e := hz.reflect st small 1
  simp only [change, x_row, if_neg (by decide : (1:ℤ) ≠ 0),
    if_neg (by decide : (-1:ℤ) ≠ 0), sub_zero] at e
  have eq := (div_left_inj' (show (ε:ℂ) ≠ 0 by exact_mod_cast ne)).mp e
  have h := congrArg Complex.re (hz.parity st small 1)
  simp [change,x_row] at h
  have re : (row (u H) 1).re = 0 :=
    (div_eq_zero_iff.mp (show (row (u H) 1).re / ε = 0 by linarith)).resolve_right ne
  rw [← eq, and_self]
  apply Complex.ext <;> simp [test,← eq,re]

theorem driven_zero (hz : RowSystem (change u a ε) a ε s H) (ne : ε ≠ 0)
    (st : s ≤ H) (small : |ε| * (H-s) < 1) (quiet : test (u H) = 0) :
    row (u H) 1 = 0 ∧ row (u H) (-1) = 0 := by
  simpa [quiet] using driven_rows hz ne st small

/-- If both driven rows stay zero throughout the interval, the remaining
rows form a homogeneous closed subsystem and must all vanish. -/
theorem RowSystem.undriven (hz : RowSystem z a ε s H) (st : s ≤ H)
    (small : |ε| * (H-s) < 1) (zero : ∀ i, i = 1 ∨ i = -1 → ∀ t ∈ Icc s H, z i t = 0)
    (i : ℤ) : z i H = 0 := by
  let e (j : ℤ) (t : ℝ) := if j = 1 ∨ j = -1 then 0 else feed z ε s j t
  apply RowSystem.closed_zero (e := e) st small hz.cont _ hz.bounded hz.init _ _ i
  · intro j
    by_cases h : j = 1 ∨ j = -1
    · simp only [e, if_pos h]; exact continuousOn_const
    · simpa only [e, if_neg h] using hz.feed_cont j
  · intro j t ht
    by_cases h : j = 1 ∨ j = -1
    · have val := zero j h t ⟨ht.1,ht.2.le⟩
      rw [val, smul_zero, zero_add, show e j t = 0 by simp [e,h]]
      apply (hasDerivAt_const t (0:ℂ)).hasDerivWithinAt.congr_of_eventuallyEq _ val
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
        with x hx hx' using zero j h x ⟨ht.1.trans hx,le_of_lt hx'⟩
    · simpa only [e, direction, if_neg h, smul_zero, add_zero] using hz.law j t ht
  · intro M bound j t ht
    by_cases h : j = 1 ∨ j = -1
    · have hM := (norm_nonneg _).trans (bound j t ht)
      simpa only [e, if_pos h, norm_zero] using mul_nonneg (abs_nonneg ε) hM
    · simpa only [e, if_neg h] using feed_bound (ε := ε) M bound j t ht

/-- Silence of the test at every clock rules out any surviving change
in the entire family of rows. -/
theorem quiet_zero (hz : RowSystem (change u a ε) a ε s H) (ne : ε ≠ 0)
    (st : s ≤ H) (small : |ε| * (H-s) < 1) (quiet : ∀ t ∈ Icc s H, test (u t) = 0)
    (i : ℤ) : change u a ε i H = 0 := by
  apply hz.undriven st small _ i
  intro j hj t ht
  have bound := (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s) (abs_nonneg ε)).trans_lt small
  have h := driven_zero (hz.restrict ht.2) ne ht.1 bound (quiet t ht)
  rcases hj with rfl|rfl <;> simp [change,x_row,h.1,h.2]

end
end APulso.Nine
