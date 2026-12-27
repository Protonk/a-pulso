import APulso.SignalReturn
import APulso.KickOrders

/-! Leading signed row readings of the replay when the direct response closes. -/

namespace APulso.Nine
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Set Filter DrivenRows
open scoped Topology
noncomputable section

variable {a a' : ℝ → ℝ} {v : ℝ → ℝ → State} {s H : ℝ}

private theorem scaled_limit (da : ∀ t, HasDerivAt a (a' t) t)
    (hv : ∀ᶠ ε in 𝓝[≠] (0:ℝ), Transverse a (a'+a) s H ε (v ε)) (st : s ≤ H)
    (n : ℕ) (m : ℤ) {f : ℝ → ℝ}
    (read : ∀ ε, ε ≠ 0 → RowSystem (change (v ε) a ε) a ε s H → |ε| * (H-s) < 1 →
      |ε^n * (f ε - order a s n m H)| ≤
        ‖change (v ε) a ε m H - seriesPart a ε s (n+1) m H‖) :
    Tendsto f (𝓝[≠] 0) (𝓝 (order a s n m H)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    (by simpa using (feedbackCost_tendsto a s H).const_mul ((H-s)^n))
  have ca := continuous_iff_continuousAt.mpr fun t => (da t).continuousAt
  filter_upwards [hv, small_feedback s H] with ε h he
  have sys := change_system (x_arc _ _ da s H) h.path h.jump he.1
  have est := (read ε he.1 sys he.2).trans
    (sys.order_error ca he.2 n m H ⟨st,le_rfl⟩)
  rw [abs_mul,abs_pow,mul_pow,mul_assoc] at est
  exact le_of_mul_le_mul_left est (pow_pos (abs_pos.mpr he.1) _)

theorem row_limits (da : ∀ t, HasDerivAt a (a' t) t)
    (hv : ∀ᶠ ε in 𝓝[≠] (0:ℝ), Transverse a (a'+a) s H ε (v ε))
    (st : s ≤ H) (hH : a H = 0) (zero : response 2 s H (input a s) = 0) :
    Tendsto (fun ε => -test (v ε H) / ε^3) (𝓝[≠] 0) (𝓝 (order a s 2 1 H)) ∧
    Tendsto (fun ε => -(row (v ε H) 0).re / ε^2) (𝓝[≠] 0) (𝓝 (order a s 1 0 H)) ∧
    Tendsto (fun ε => -(row (v ε H) 2).re / ε^2) (𝓝[≠] 0) (𝓝 (order a s 1 2 H)) := by
  have z : order a s 0 1 H = 0 := by norm_num [order,zero]
  refine ⟨scaled_limit da hv st 2 1 ?_, scaled_limit da hv st 1 0 ?_,
    scaled_limit da hv st 1 2 ?_⟩
  · intro ε ne sys small
    apply le_trans _ (Complex.abs_im_le_norm _)
    unfold change
    rw [(driven_rows sys ne st small).1]
    norm_num [-abs_mul,-abs_pow,x_row,seriesPart,Finset.sum_range_succ,term,Complex.real_smul,
      Complex.div_ofReal_im,z,pow_succ]
    apply le_of_eq
    congr 1
    field_simp
  all_goals
    intro ε ne sys small
    apply le_trans _ (Complex.abs_re_le_norm _)
    norm_num [-abs_mul,-abs_pow,change,x_row,hH,seriesPart,Finset.sum_range_succ,term,Complex.real_smul,
      Complex.div_ofReal_re,pow_succ]
    apply le_of_eq
    symm
    rw [← abs_neg]
    congr 1
    field_simp
    ring

end
end APulso.Nine
