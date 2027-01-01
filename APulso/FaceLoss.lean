import APulso.FaceSlope
import APulso.CutLarge

/-! A difference between velocities on two shrinking faces gives a
lower bound on the squared slope. When the difference grows faster
than the reciprocal face width, the scaled matched rate has infinite
upper limit even after the allowed deletions. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.TorusSeries
open Toromi.TorusExtraction TerminalRows Set Filter
open scoped Topology
noncomputable section

/-- Compare the first velocity component at corresponding points
on the two faces y = 0 and y = aρ/2. -/
def FaceDifference (v : State) (a b ρ m : ℝ) : Prop :=
  ∀ x ∈ Icc (a*ρ) (3/2*a*ρ), ∀ z ∈ Icc 0 (b*ρ),
    m/ρ ≤ ‖velocity v.val 0 (point x (a*ρ/2) z) - velocity v.val 0 (point x 0 z)‖

variable {a b : ℝ}

/-- The width of the x interval equals the separation in y.
Their common factor cancels in the estimate for ρY. -/
theorem face_scaled_slope {v : State} {ρ m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < ρ) (hm : 0 ≤ m) (hx : 3/2*a*ρ ≤ 2*Real.pi) (hz : b*ρ ≤ 2*Real.pi)
    (diff : FaceDifference v a b ρ m) :
    b / (2*Real.pi)^3 * m^2 ≤ ρ * Brocot.slopeSize v := by
  have pos := mul_pos ha hp
  have bound := face_slope v (x₀ := a*ρ) (x₁ := 3/2*a*ρ) (Y := a*ρ/2)
    (Z := b*ρ) (D := m/ρ) pos.le (by linarith only [pos]) hx
    (half_pos pos) (by linarith only [pos,hx]) (mul_pos hb hp).le hz (div_nonneg hm hp.le) diff
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (half_pos ha)
  calc
    a/2 * (b*m^2) = (3/2*a*ρ-a*ρ)*(b*ρ)*(m/ρ)^2 := by field_simp; ring
    _ ≤ _ := bound
    _ = _ := by ring

variable {u g : ℝ → State} {s T r : ℝ} {M : ℝ → ℝ}

/-- Any fixed positive a and b fit inside the period cube sufficiently
late. Only then do we need the difference bound and the sign of M. -/
theorem scaled_slope_of_face (ha : 0 < a) (hb : 0 < b) (high : Tendsto M (𝓝[<] T) atTop)
    (diff : ∀ᶠ t in 𝓝[<] T, FaceDifference (u t) a b (Real.sqrt (T-t)) (M t)) :
    Tendsto (fun t => Real.sqrt (T-t) * Brocot.slopeSize (u t)) (𝓝[<] T) atTop := by
  have idt : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have fit (c : ℝ) : ∀ᶠ t in 𝓝[<] T, c * Real.sqrt (T-t) ≤ 2*Real.pi := by
    have small : Tendsto (fun t => c * Real.sqrt (T-t)) (𝓝[<] T) (𝓝 0) := by
      simpa using (idt.const_sub T).sqrt.const_mul c
    exact small.eventually (ge_mem_nhds (by positivity : (0:ℝ) < 2*Real.pi))
  have square : Tendsto (fun t => M t ^ 2) (𝓝[<] T) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp high
  refine tendsto_atTop_mono' _ ?_ (square.const_mul_atTop
    (by positivity : 0 < b / (2*Real.pi)^3))
  filter_upwards [self_mem_nhdsWithin,high.eventually_ge_atTop 0,fit (3/2*a),fit b,diff]
    with t ht hm hx hz hd
  exact face_scaled_slope ha hb (Real.sqrt_pos.mpr (sub_pos.mpr ht)) hm hx hz hd

/-- The initial date is fixed. The deleted rows may depend on the
middle date, subject to the eventual cardinality bound. -/
theorem matched_limsup_top_of_face (run : Run u g s T) (ha : 0 < a) (hb : 0 < b)
    (high : Tendsto M (𝓝[<] T) atTop)
    (diff : ∀ᶠ t in 𝓝[<] T, FaceDifference (u t) a b (Real.sqrt (T-t)) (M t))
    (hr : r ∈ Ico s T) (H : ℝ → Finset Lattice) {R : ℝ}
    (budget : ∀ᶠ t in 𝓝[<] T, (H t).card * Real.sqrt (T-t) ≤ R) :
    limsup (fun t => ((Real.sqrt (T-t) *
      (matchedRate u g r t - ∑ p ∈ H t, matched u g r t p) : ℝ) : EReal)) (𝓝[<] T) = ⊤ :=
  matched_limsup_top_after_deletions run (scaled_slope_of_face ha hb high diff) hr H budget

end
end APulso.CutFlow
