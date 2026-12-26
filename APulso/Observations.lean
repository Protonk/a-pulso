import APulso.MeshLimit
import APulso.Uniform
import APulso.Negative

/-! Observation at fixed times along a supplied regular forced path.
These estimates feed the finite-memory result. -/

namespace APulso
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter MeasureTheory
open scoped Topology
noncomputable section
variable {ι : Type*} {l : Filter ι} {size : ι → ℝ}
variable {P v g : ℝ → State} {f : ℝ → Coeffs} {H F r m : ℝ}

def arcAction (v : ℝ → State) (t : ℝ) : ℝ := ∫ s in 0..t, wiener (v s).val ^ 2

/-- A single sequence of realized histories serves all interventions.
An initial finite portion of any vanishing mesh sequence can be discarded. -/
theorem Arc.approximations (hv : Arc v f 0 H) (hH : 0 ≤ H) (data : Input f P H F) :
    ∃ (h : ℕ → ℝ), Tendsto h atTop (𝓝 0) ∧
      ∃ (p : ∀ n, Mesh (h n) H) (y : ℕ → State) (w : ∀ i, History (v 0) (y i)),
        ∀ i, (w i).events = (p i).events P := by
  obtain ⟨h,_,fine,⟨p⟩⟩ := Mesh.vanishing hH
  obtain ⟨M,_,mass⟩ := hv.mass_bound
  obtain ⟨N,small⟩ := eventually_atTop.mp
    ((meshError_tendsto H F M H fine).eventually_lt_const (arcWeight_pos v 0 H))
  have run (i : ℕ) : ∃ y, ∃ w : History (v 0) y, w.events = (p (i+N)).events P := by
    obtain ⟨y,w,eq,_⟩ := ((p (i+N)).track hv data mass le_rfl).exact_start
      (small _ (Nat.le_add_left _ _))
    exact ⟨y,w,eq⟩
  choose y w eq using run
  exact ⟨fun i => h (i+N), fine.comp (tendsto_add_atTop_nat N), fun i => p (i+N),y,w,eq⟩

/-- The original terminal velocity and the whole original accumulated
action profile, including points strictly inside cells. -/
theorem Mesh.observations (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0))
    (data : Input f P H F) (hv : Arc v f 0 H) {y : ι → State}
    (w : ∀ i, History (v 0) (y i)) (eq : ∀ i, (w i).events = (p i).events P) :
    Tendsto (fun i => minusOne ((y i).val - (v H).val)) l (𝓝 0) ∧
      ∀ t ∈ Icc 0 H, Tendsto (fun i => (w i).accrued t) l (𝓝 (arcAction v t)) := by
  obtain ⟨M,_,mass⟩ := hv.mass_bound
  have track := fun i => (p i).track hv data mass le_rfl
  have endpoint := Tracks.realized_tendsto (arcWeight_pos v 0 H) track
    (meshError_tendsto H F M H fine) w eq
  refine ⟨endpoint.1,?_⟩
  intro t ht
  have err := meshError_tendsto H F M t fine
  have discount : Tendsto (fun i => Real.exp (-(w i).accrued t)) l (𝓝 (arcWeight v 0 t)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ err
    filter_upwards [err.eventually_lt_const (arcWeight_pos v 0 t)] with i small
    rw [Real.dist_eq]
    exact (p i).accrued_gap hv data mass le_rfl (w i) (eq i) t ht small
  simpa only [arcAction,arcWeight,Real.log_exp,neg_neg] using
    (discount.log (arcWeight_pos v 0 t).ne').neg

theorem Arc.forced (hv : Arc v (fun t => (g t).val) 0 H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) :
    ForcedOn v (fun t => (g t).val) (fun t => minusOne (g t).val) H :=
  ⟨hv.regular,
    (path_masses (Primitive.continuous3 cg) (fun t _ => (g t).property.1.1)
      (fun _ _ _ => rfl)).1,
    fun _ _ => minusOne_nonneg _,hv.equation,fun t _ => NegativeBound.state (g t)⟩

/-- The same raw integrated budget that certifies each mesh gives
the required reserve at the limiting endpoint. -/
theorem Arc.reserve_of_budget (hv : Arc v (fun t => (g t).val) 0 H) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (budget : 3 * ((∫ t in (0:ℝ)..H, minusOne (g t).val) + r) ≤ observable (v 0) - m) :
    m + 3*r ≤ arcWeight v 0 H * observable (v H) := by
  let p := pathWeight (fun x => wiener (v x).val)
  have forced := hv.forced cg
  have cont := (path_masses hv.regular (fun t _ => (v t).property.1.1)
    (fun _ _ _ => rfl)).2.1
  have cost : (∫ t in 0..H, p t * minusOne (g t).val) ≤ ∫ t in 0..H, minusOne (g t).val := by
    apply intervalIntegral.integral_mono_on hH
      (((pathWeight_regular hH cont).1.mul forced.continuous_price).intervalIntegrable_of_Icc hH)
      (forced.continuous_price.intervalIntegrable_of_Icc hH)
    intro t ht
    apply mul_le_of_le_one_left (minusOne_nonneg _)
    simpa only [pathWeight_zero] using pathWeight_antitone cont (left_mem_Icc.mpr hH) ht ht.1
  have inc := forced.increment le_rfl hH le_rfl
  simp only [pathWeight_zero,one_mul] at inc
  change m + 3*r ≤ p H * observable (v H)
  linarith only [budget,cost,(abs_le.mp inc).1]

end
end APulso
