import Mathlib.Analysis.SpecialFunctions.Exp

namespace APulso.Nine
open Filter
open scoped Topology

/-- The kick assigned to a strictly positive coast delay. The formula's
value at the horizon is irrelevant to the right-hand limit. -/
noncomputable def flatKick (H t : ℝ) := Real.exp (-(t-H)⁻¹)

/-- The prescribed kick becomes negligible compared with every power of
the coast delay as the clock approaches the horizon from the right. -/
theorem flatKick_small (H : ℝ) (m : ℕ) :
    Tendsto (fun t => flatKick H t / (t-H)^m) (𝓝[>] H) (𝓝 0) := by
  have shift : Tendsto (fun t => t - H) (𝓝[>] H) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_id'.mpr (nhdsWithin_le_nhds (a := H)
        (s := Set.Ioi H))).sub_const H
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show H < t from ht)
  apply ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (tendsto_inv_nhdsGT_zero.comp shift)).congr
  intro t
  simp only [Function.comp_apply, flatKick, inv_pow, div_eq_mul_inv, mul_comm]

end APulso.Nine
