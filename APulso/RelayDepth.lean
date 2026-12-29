import APulso.RelayCritical
import APulso.RelayDiagonal
import APulso.RelaySourceCost

/-! The induction in §§1.33.5–7 on attained forced arcs. The same
constant must cover every prefix before it can be used as an input
at the next depth. No common terminal rank is needed. -/

namespace APulso.RelayDepth
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime MeasureTheory Set Filter
open scoped Classical
noncomputable section

open RelayMarks RelayOmitted RelayClip RelayArray RelayLate
open RelayFirst (Zout Zout_nn Zout_sum)
open SupplyBound (missing)
open SupplyConvolution (rest)

variable {a : State} {g u : ℝ → State} {s t H b θ η M : ℝ} {d : ℕ}

/-- All three costs of the omitted rows in (48). -/
def Bounded (a : State) (g : ℝ → State) (s H θ η M : ℝ) (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t u, Prefix a g s H t u →
    (∀ v ∈ Icc s t, (∑' k, length k * missing (u v) (marked u s θ η M d v) k ^ 2) ≤ C) ∧
    (∫ v in s..t, Zout (u v) (marked u s θ η M d v)) ≤ C ∧
    (∫ v in s..t, rest (u v) (marked u s θ η M d v) ^ 2) ≤ C

theorem Bounded.omitted (h : Bounded a g s H θ η M d) :
    RelayCritical.Omitted a g s H θ η M d := by
  obtain ⟨C,_,le⟩ := h
  exact ⟨C,fun t u p => (le t u p).2⟩

theorem zero (a : State) (g : ℝ → State) (s H θ η M : ℝ) : Bounded a g s H θ η M 0 := by
  refine ⟨0,le_rfl,fun t u _ => ?_⟩
  have eq (v : ℝ) (k : Lattice) : missing (u v) (marked u s θ η M 0 v) k = 0 := by
    unfold missing
    split
    · rfl
    · exact le_antisymm (le_of_not_gt (fun h => ‹k ∉ marked u s θ η M 0 v› h)) (norm_nonneg _)
  simp [Zout,rest,eq]

/-- The first comparison starts from the whole velocity. Its mass with
the intermediate weak weight is bounded by the ordinary squared norm. -/
theorem field_cost (p : Prefix a g s H t u)
    (cg : ContinuousOn (fun r => hilbert3 (g r)) (Icc s H)) :
    (∫ v in s..t, mass (mid weak) (field u) v ^ 2) ≤ (H-s) * reserve a g s H ^ 2 := by
  have h := controlled_field p.arc
  have point (v) (hv : v ∈ Icc s t) : mass (mid weak) (field u) v ≤ energy (u v) := by
    have e : HasSum (fun k => ‖(u v).val k‖^2) (energy (u v)) := by
      simpa [profile, Brocot.energy_eq] using Brocot.squares (u v) 0 (by decide)
    refine hasSum_le ?_ (h.sum weak_weight.half hv) e
    intro k
    apply mul_le_of_le_one_left (sq_nonneg _)
    by_cases hk : k = 0
    · rw [mid,hk,weak_weight.zero,zero_mul]; exact zero_le_one
    rw [mid,weak,← div_eq_inv_mul,div_le_one (sq_pos_of_pos (zero_lt_one.trans_le (frequency_gap hk)))]
    exact le_self_pow₀ (frequency_gap hk) (by decide)
  have le := intervalIntegral.integral_mono_on p.date.1
    (h.square p.arc p.date.1 weak_weight.half)
    (intervalIntegrable_const (c := reserve a g s H ^ 2))
    (fun v hv => pow_le_pow_left₀ (mass_nn weak_weight.half _ _)
      ((point v hv).trans ((p.restrict hv).energy_le cg)) 2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at le
  exact le.trans (mul_le_mul_of_nonneg_right (sub_le_sub p.date.2 le_rfl) (sq_nonneg _))

/-- The first comparison uses the weak weight. Its conclusion uses
the strong weight, because each row asks for its own last iterate. -/
theorem diagonal (a : State) (cg : ContinuousOn (fun v => hilbert3 (g v)) (Icc s H))
    (hθ : θ < 1) (hm : 0 ≤ M) (hη : 0 < η) (d : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t u, Prefix a g s H t u →
      (∫ v in s..t, rest (u v) (marked u s θ η M d v) ^ 2) ≤ R →
      (∀ v ∈ Icc s t, mass length (r u s θ η M d) v ≤ C) ∧
      (∫ v in s..t, mass (top length) (r u s θ η M d) v) ≤ C ∧
      (∫ v in s..t, mass (mid length) (r u s θ η M d) v ^ 2) ≤ C^2 := by
  obtain ⟨C,hc,le⟩ := RelaySourceCost.uniform a cg hθ hm hη d R ((H-s) * reserve a g s H ^ 2)
  refine ⟨C,hc,fun t u p pay => ?_⟩
  have cv := cont_V p.arc hθ hm hη d
  have cr := cont_r p.arc hθ hm hη d
  apply RelayDiagonal.bound p.arc p.date.1 cr cv
    (fun v _ k m hk => r_le u s θ η M d v k hk) hc
  intro m
  refine le t u p weak (Or.inl rfl) _ _ (controlled_field p.arc) (cv m) pay (field_cost p cg) ?_
  intro v hv k
  exact (V_le p.arc hv hθ hm hη d m k).trans
    (le_add_of_nonneg_left (free_nn u g hv hθ hm k))

/-- Recombine using the pointwise inequality in (55). The output
weight may be either of the two powers in (48). -/
theorem recombine {q : Lattice → ℝ} (w : Size q)
    (cp : Controlled u s b (P u s θ η M d)) (cr : Controlled u s b (r u s θ η M d))
    (ht : t ∈ Icc s b) :
    (∑' k, q k * missing (u t) (marked u s θ η M (d+1) t) k ^ 2) ≤
      2 * (mass q (P u s θ η M d) t + mass q (r u s θ η M d) t) := by
  have right := ((cp.sum w ht).add (cr.sum w ht)).mul_left 2
  have le (k : Lattice) :
      q k * missing (u t) (marked u s θ η M (d+1) t) k ^ 2 ≤
        2 * (q k * P u s θ η M d t k ^ 2 + q k * r u s θ η M d t k ^ 2) := by
    have nn : 0 ≤ missing (u t) (marked u s θ η M (d+1) t) k := by
      unfold missing; split <;> simp
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn
      (omitted_le u s θ η M d t k) 2) (w.nn k)).trans ?_
    linarith only [mul_nonneg (w.nn k) (sq_nonneg (P u s θ η M d t k - r u s θ η M d t k))]
  exact hasSum_le le
    (Summable.of_nonneg_of_le (fun k => mul_nonneg (w.nn k) (sq_nonneg _))
      le right.summable).hasSum right

/-- Two uniform bounds close the induction. First pay for r, then
use it as the known input in the comparison for P. -/
theorem step (cg : ContinuousOn (fun v => hilbert3 (g v)) (Icc s H))
    (hθ : θ < 1) (hm : 0 ≤ M) (hη : 0 < η) (prev : Bounded a g s H θ η M d) :
    Bounded a g s H θ η M (d+1) := by
  obtain ⟨R,_,cap⟩ := prev
  obtain ⟨C,hc,diag⟩ := diagonal a cg hθ hm hη d R
  obtain ⟨D,hd,again⟩ := RelaySourceCost.uniform a cg hθ hm hη d R (C^2)
  let T := 2 * (D + C)
  have ht : 0 ≤ T := by unfold T; positivity
  refine ⟨T+T^2,by positivity,fun t u p => ?_⟩
  have st := p.date.1
  have last := (cap t u p).2.2
  obtain ⟨sr,tr,fr⟩ := diag t u p last
  have cp := cont_P p.arc hθ hm hη d
  have cr := cont_r p.arc hθ hm hη d
  have paid := again t u p length (Or.inr rfl) _ _ cr cp last fr
  have cg' := cg.mono (Icc_subset_Icc_right p.date.2)
  have pass (v) (hv : v ∈ Icc s t) (k) :
      P u s θ η M d v k ≤ free u g s θ M v k +
        32 * K u s θ η M d (r u s θ η M d + P u s θ η M d) v k := by
    rw [add_comm (r u s θ η M d)]
    refine (P_le p.arc cg' hv hθ hm hη d k).trans (add_le_add le_rfl ?_)
    exact le_mul_of_one_le_left (K_nn hv hθ hη (cp.add cr) M d k) (by norm_num)
  obtain ⟨sp,tp⟩ := paid pass
  have small (v) (hv : v ∈ Icc s t) :
      (∑' k, length k * missing (u v) (marked u s θ η M (d+1) v) k ^ 2) ≤ T :=
    (recombine strong_weight.base cp cr hv).trans
      (mul_le_mul_of_nonneg_left (add_le_add (sp v hv) (sr v hv)) zero_le_two)
  have iz := RelayCost.Zout_integrable p.arc st hm θ η (d+1)
  have ip := cp.integrable p.arc st strong_weight.full
  have ir := cr.integrable p.arc st strong_weight.full
  have total : (∫ v in s..t, Zout (u v) (marked u s θ η M (d+1) v)) ≤ T := by
    have cmp := intervalIntegral.integral_mono_on st iz ((ip.add ir).const_mul 2)
      (fun v hv => by
        have h := recombine strong_weight.full cp cr hv
        simpa only [Zout, top, show ∀ k, length k * length k ^ 2 = length k ^ 3 from
          fun k => by ring] using h)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ip ir] at cmp
    exact cmp.trans (mul_le_mul_of_nonneg_left (add_le_add tp tr) zero_le_two)
  have inc := le_add_of_nonneg_right (sq_nonneg T) (a := T)
  refine ⟨fun v hv => (small v hv).trans inc,total.trans inc,?_⟩
  have iy := RelayCost.rest_integrable p.arc st hm θ η (d+1)
  have le := intervalIntegral.integral_mono_on st iy (iz.const_mul T) (fun v hv =>
    RelayFirst.interpolate _ _ (fun S =>
      (Summable.sum_le_tsum S (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
        (by
          refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
            ?_ (RelayRoots.X_sum (u v)).summable
          intro k
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          unfold missing; split <;> simp)).trans (small v hv)))
  rw [intervalIntegral.integral_const_mul] at le
  exact le.trans ((mul_le_mul_of_nonneg_left total ht).trans (by nlinarith))

theorem uniform (a : State) (cg : ContinuousOn (fun v => hilbert3 (g v)) (Icc s H))
    (hθ : θ < 1) (hm : 0 ≤ M) (hη : 0 < η) (d : ℕ) : Bounded a g s H θ η M d := by
  induction d with
  | zero => exact zero ..
  | succ d ih => exact step cg hθ hm hη ih

end
end APulso.RelayDepth
