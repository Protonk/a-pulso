import APulso.Arc
import Toromi.HeatGenerator
import Toromi.MildEquation

/-! The heat evolution with a prescribed source is the free path in the
quadratic fixed-point problem. Lowering two Sobolev orders commutes with
that evolution. This separates its H³ norm bound from its H⁵ regularity. -/

namespace APulso.Forced
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.MildState Toromi.LocalH3
open Toromi.TimeDuhamel Toromi.MildRestart Toromi.MildEquation Set
noncomputable section

variable {g : ℝ → State} {T : ℝ}

private theorem heat_continuous (cg : Continuous g) :
    Continuous (Function.uncurry (fun t s : ℝ => freeState (t-s) (g s))) := by
  have c := HeatGenerator.joint.comp ((continuous_fst.sub continuous_snd).prodMk
    (continuous_subtype_val.comp (cg.comp continuous_snd)))
  exact c.subtype_mk _

/-- Heat transport of both the initial value and each infinitesimal input. -/
def linear (a : State) (cg : Continuous g) (T : ℝ) : Path State T where
  toFun t := freeState t a + ∫ s in (0:ℝ)..(t:ℝ), freeState (t-s) (g s)
  continuous_toFun := (free a T).continuous.add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := 0) (heat_continuous cg) continuous_id).comp continuous_subtype_val)

private theorem heat_bound (t : ℝ) (x : State) : ‖freeState t x‖ ≤ ‖x‖ :=
  ((heatMap t).le_of_opNorm_le (heatMap_bound _) x.val).trans_eq (one_mul _)

theorem linear_bound (a : State) (cg : Continuous g) {M : ℝ}
    (mass : ∀ s, ‖g s‖ ≤ M) (short : T ≤ 1) : ‖linear a cg T‖ ≤ ‖a‖ + M := by
  have hM := (norm_nonneg _).trans (mass 0)
  apply (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) hM)).mpr
  intro t
  refine (norm_add_le (freeState t a)
    (∫ s in (0:ℝ)..(t:ℝ), freeState (t-s) (g s))).trans (add_le_add (heat_bound _ _) ?_)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
    (fun s _ => (heat_bound _ _).trans (mass s))).trans
  rw [sub_zero, abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right hM (t.property.2.trans short)

theorem linear_mode (a : State) (cg : Continuous g) (t : Icc (0:ℝ) T) (k : Lattice) :
    evaluation k (linear a cg T t) = Real.exp (-(t:ℝ)*length k^2) • evaluation k a +
      ∫ s in (0:ℝ)..(t:ℝ), Real.exp (-((t:ℝ)-s)*length k^2) • evaluation k (g s) := by
  change evaluation k (freeState t a + ∫ s in (0:ℝ)..(t:ℝ), freeState (t-s) (g s)) = _
  rw [map_add, ← (evaluation k).intervalIntegral_comp_comm
    (((heat_continuous cg).uncurry_left (t:ℝ)).intervalIntegrable _ _)]
  have mode (r : ℝ) (hr : 0 ≤ r) (x : State) :
      evaluation k (freeState r x) = Real.exp (-r*length k^2) • evaluation k x := by
    change heatFactor r k • evaluation k x = _
    rw [heatFactor, max_eq_left hr]
  rw [mode _ t.property.1]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le t.property.1]
  exact fun s hs => mode _ (sub_nonneg.mpr hs.2) _

/-- Read an H⁵ vector as an H³ vector. Both are represented in the
same closed Hilbert subspace, with different powers of the frequency. -/
def lower : State →L[ℝ] State :=
  ((GlobalControl.lowerOperator 2).comp MildState.space.subtypeL).codRestrict
    MildState.space (fun x => even_weight (fun k => (length k^2)⁻¹)
      (fun k => by rw [MildState.length_neg]) x.property)

theorem lower_encode (a : SuccessorProcedure.State) :
    (lower (Primitive.encode a)).val = SuccessorProcedure.hilbert3 a :=
  Primitive.lower5 a

theorem raw_lower (x : State) : raw (lower x) = (Primitive.decode x).val := by
  funext k
  change (length k ^ 3)⁻¹ • (length k ^ 2)⁻¹ • (x:Hilbert) k =
    (length k ^ 5)⁻¹ • (x:Hilbert) k
  rw [smul_smul, ← mul_inv, ← pow_add]

theorem raw_lower_encode (a : SuccessorProcedure.State) :
    raw (lower (Primitive.encode a)) = a.val := by
  rw [raw_lower]
  exact funext (Primitive.read_encode a)

private theorem lower_heat (t : ℝ) (x : State) :
    lower (freeState t x) = freeState t (lower x) := by
  apply ext_modes
  intro k
  exact smul_comm (length k ^ 2)⁻¹ (heatFactor t k) ((x:Hilbert) k)

private theorem lower_linear (a : State) (cg : Continuous g) (t : Icc (0:ℝ) T) :
    lower (linear a cg T t) = linear (lower a) (lower.continuous.comp cg) T t := by
  change lower (freeState t a + ∫ s in (0:ℝ)..(t:ℝ), freeState (t-s) (g s)) = _
  rw [map_add, ← lower.intervalIntegral_comp_comm
    (((heat_continuous cg).uncurry_left (t:ℝ)).intervalIntegrable _ _)]
  simp only [lower_heat]
  rfl

theorem linear_regular (a : State) (cg : Continuous g) (T : ℝ) :
    ∃ M, ∀ t, let x := linear (lower a) (lower.continuous.comp cg) T t
              regular 5 (raw x) ∧ sizeAt 5 (raw x) ≤ M := by
  refine ⟨‖linear a cg T‖, ?_⟩
  intro t
  dsimp only
  rw [← lower_linear, raw_lower]
  refine ⟨(Primitive.decode _).property.2, ?_⟩
  have eq (x : State) : sizeAt 5 (Primitive.decode x).val = ‖x‖ := by
    rw [← weighted_norm (hilbert5 (Primitive.decode x)) (fun _ => rfl), Primitive.decode_hilbert5]
    rfl
  rw [eq]
  exact (linear a cg T).norm_coe_le_norm t

end
end APulso.Forced
