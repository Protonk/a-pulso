import APulso.Intrinsic

/-! Discounted mesh responses through an arbitrary finite continuation.
Even when there is no arc through the horizon, each attained prefix
places a ceiling on the entire response. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter
open scoped Topology
noncomputable section

namespace Tracks
variable {cs : List Instruction} {a b : State} {q E : ℝ}

/-- A single tracking estimate works for every subsequent program. -/
theorem payoff_error (h : Tracks cs a b q E) (small : E < q) (tail : List Instruction) :
    |payoff (cs ++ tail) a - q * payoff tail b| ≤ E := by
  obtain ⟨y, w, eq, err⟩ := h.exact_start small
  rw [← eq, w.payoff_events]
  have cmp := terminal_product_bound (q := w.weight) h.pos.le (payoff_nonneg tail y)
    (payoff_le_one _ _) (payoff_lipschitz tail y b)
  rw [abs_sub_comm q, mul_comm 3 q, mul_assoc] at cmp
  exact cmp.trans err

theorem payoff_le (h : Tracks cs a b q E) (small : E < q) (tail : List Instruction) :
    payoff (cs ++ tail) a ≤ q + E := by
  linarith only [(abs_le.mp (h.payoff_error small tail)).2,
    mul_le_of_le_one_right h.pos.le (payoff_le_one tail b)]

end Tracks

namespace Mesh
variable {v g P : ℝ → State} {f : ℝ → Coeffs} {s t h H F M : ℝ}

/-- Split the coast containing s. The mesh may still owe part of a
force impulse at this cut. All remaining instructions, including
that scheduled impulse, enter only through the payoff bound one. -/
theorem payoff_le_prefix (p : Mesh h t) (hv : Arc v f 0 s) (data : Input f P H F)
    (mass : ∀ x ∈ Icc 0 s, wiener (v x).val ≤ M)
    (hs : s ∈ Icc 0 t) (hi : t ≤ H) (small : meshError H F M h s < arcWeight v 0 s)
    (tail : List Instruction) :
    payoff (p.events P ++ tail) (v 0) ≤ arcWeight v 0 s + meshError H F M h s := by
  induction p generalizing tail with
  | start =>
    have eq : s = 0 := le_antisymm hs.2 hs.1
    rw [eq, arcWeight_self, meshError, mul_zero, add_zero]
    exact payoff_le_one _ _
  | @step c t p order width ih =>
    rw [events, List.append_assoc]
    by_cases early : s ≤ c
    · exact ih ⟨hs.1, early⟩ (order.trans hi) _
    have cs := (not_le.mp early).le
    have part := hv.track_segment data mass p.nonneg le_rfl p.nonneg cs le_rfl
      (hs.2.trans hi) ((sub_le_sub_right hs.2 c).trans width)
    rw [offset_left] at part
    have pre := (p.track_to hv data mass cs (order.trans hi)).append part
    rw [hv.weight_mul le_rfl p.nonneg cs le_rfl, meshError_join] at pre
    have cap := pre.payoff_le small
      (.coast (t-c-(s-c)) :: .kick (stateDifference (P t) (P c)) :: tail)
    rw [List.append_assoc, List.singleton_append] at cap
    apply le_trans _ cap
    apply le_of_eq
    apply History.payoff_congr
    intro y
    simpa only [List.cons_append, List.nil_append, add_sub_cancel] using
      payoff_split_coast (.kick (stateDifference (P t) (P c)) :: tail) y
        (sub_nonneg.mpr cs) (sub_nonneg.mpr (sub_le_sub_right hs.2 c))

variable {ι : Type*} {l : Filter ι} {size : ι → ℝ}

/-- On an actual arc the weighted endpoint reading converges with
any common continuation. -/
theorem payoff_tendsto (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0))
    (hH : 0 ≤ H) (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (hv : Arc v (fun x => (g x).val) 0 H) (tail : List Instruction) :
    Tendsto (fun i => payoff ((p i).events (Primitive.path g hH) ++ tail) (v 0)) l
      (𝓝 (arcWeight v 0 H * payoff tail (v H))) := by
  obtain ⟨F, data⟩ := Primitive.has_input g hH cg
  obtain ⟨M, _, mass⟩ := hv.mass_bound
  have err := meshError_tendsto H F M H fine
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ err
  filter_upwards [err.eventually_lt_const (arcWeight_pos v 0 H)] with i small
  rw [Real.dist_eq]
  exact ((p i).track hv data mass le_rfl).payoff_error small tail

/-- Failure to attain H forces arbitrarily small discounts on actual
prefixes, and hence arbitrarily small mesh responses uniformly in the
choice of the continuation. -/
theorem payoff_eventually_small (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0))
    (hH : 0 ≤ H) (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (a : State) (failed : ¬ ∃ v : ℝ → State, v 0 = a ∧ Arc v (fun x => (g x).val) 0 H)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ tail, payoff ((p i).events (Primitive.path g hH) ++ tail) a < ε := by
  have low : ∃ s ∈ Icc 0 H, ∃ v : ℝ → State,
      v 0 = a ∧ Arc v (fun x => (g x).val) 0 s ∧ arcWeight v 0 s < ε/2 := by
    by_contra! floor
    exact failed (forced_of_discount (left_mem_Icc.mpr hH) cg a (half_pos he) floor)
  obtain ⟨s, hs, v, init, hv, small⟩ := low
  obtain ⟨F, data⟩ := Primitive.has_input g hH cg
  obtain ⟨M, _, mass⟩ := hv.mass_bound
  have err := meshError_tendsto H F M s fine
  filter_upwards [err.eventually_lt_const (arcWeight_pos v 0 s)] with i near
  intro tail
  rw [← init]
  exact ((p i).payoff_le_prefix hv data mass hs le_rfl near tail).trans_lt
    (by linarith only [near, small])

theorem payoff_tendsto_zero (p : ∀ i, Mesh (size i) H) (fine : Tendsto size l (𝓝 0))
    (hH : 0 ≤ H) (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (a : State) (failed : ¬ ∃ v : ℝ → State, v 0 = a ∧ Arc v (fun x => (g x).val) 0 H)
    (tail : List Instruction) :
    Tendsto (fun i => payoff ((p i).events (Primitive.path g hH) ++ tail) a) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [payoff_eventually_small p fine hH cg a failed he] with i bound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (payoff_nonneg _ _)]
  exact bound tail

end Mesh
end
end APulso
