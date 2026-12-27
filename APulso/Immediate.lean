import APulso.RelayReal
import APulso.RelayCone

/-! Positive work on every link through one interval. The size
of that work can tend to zero along the same chain. -/

namespace APulso.Relay
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure APulso.Slice Set Filter Topology
open scoped ComplexConjugate
noncomputable section

theorem flux_at_zero (j : ℕ) : flux wave j 0 = 0 := by
  simp [flux,opening,show (j:ℤ)+1 ≠ 0 by omega]

/-- A single time interval works for every link of the infinite row chain. -/
theorem immediate : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t ∈ Ioo 0 ε,
    wave 0 t ≠ 0 ∧ gain wave 0 t < 0 ∧ ∀ j : ℕ, 0 < flux wave j t := by
  obtain ⟨δ,⟨hd,hle⟩,pos⟩ := relay_cone b b_zero b_opening b_cont b_bound b_rate
  obtain ⟨η,hη,_,loss⟩ := simultaneous 0
  refine ⟨min δ η,lt_min hd hη,(min_le_left ..).trans hle,fun t ht => ?_⟩
  have h := loss t ⟨ht.1,ht.2.trans_le (min_le_right ..)⟩
  have p := pos t ⟨ht.1,ht.2.trans_le (min_le_left ..)⟩
  refine ⟨h.1,h.2.1,fun j => ?_⟩
  rw [flux_eq j ⟨ht.1.le,ht.2.le.trans ((min_le_left ..).trans hle)⟩]
  exact mul_pos (mul_pos (Real.exp_pos _) (p j)) (p (j+1))

/-- The upper neighbor's contribution to the donor's half-power rate. -/
theorem reverse_flux (j : ℕ) (t : ℝ) :
    (conj (wave j t) * (factor 1 1 2 t * wave (j+1:ℤ) t)).re = -flux wave j t := by
  unfold flux
  rw [← Complex.conj_re (conj (wave (j+1:ℤ) t) * _),map_mul,map_mul,starRingEnd_self_apply]
  have h : conj (factor 1 1 2 t) = -factor 1 1 2 t := by
    unfold factor
    rw [map_div₀,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,map_ofNat]
    ring
  rw [h,← Complex.neg_re]
  congr 1
  ring

/-- The common interval gives no uniform positive floor on the transfer. -/
theorem flux_decay {t : ℝ} (_ht : t ∈ Icc (0:ℝ) 1) :
    Tendsto (fun j : ℕ => flux wave j t) atTop (𝓝 0) := by
  let u := PeriodicIVP.flow.value (Phase.datum 1 0) t
  have h : Summable (fun p => ‖u.val p‖^2) := by
    simpa [regular,profile] using lower_order u.property.1.1 (by decide : 0 ≤ 5) u.property.2
  have inj : Function.Injective (fun j : ℕ => key 1 1 j) := by
    intro i j e
    simpa [key] using congrArg (fun k => k.2.1) e
  have small := (h.comp_injective inj).tendsto_atTop_zero
  have van : Tendsto (fun j : ℕ => wave j t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have s := small.sqrt
    simp only [Function.comp_apply,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at s
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j =>
      PiLp.norm_apply_le (u.val (key 1 1 j)) 2) s
  have l := Complex.continuous_re.continuousAt.tendsto.comp
    ((Complex.conjCLE.continuous.continuousAt.tendsto.comp
      (van.comp (tendsto_add_atTop_nat 1))).mul (van.const_mul (factor 1 1 2 t)))
  simpa [Function.comp_def,flux] using l

end
end APulso.Relay
