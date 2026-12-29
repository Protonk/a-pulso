import APulso.QuarterSegment
import APulso.Release

/-! Positive finite tests are discounts of actual arcs. For a test
extending through switch-off, use one arc on the elapsed clock.
Equality of the forces at the switch is unnecessary. -/

namespace APulso.QuarterFlow
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter
open scoped Topology
noncomputable section

variable {s t H : ℝ} {g : ℝ → State} {a : State}

/-- A zero test value requires no arc or endpoint. -/
def Reads (φ : State → ℝ) (f : ℝ → Coeffs) (s H : ℝ) : Prop :=
  ∀ a, 0 < φ a → ∃ u : ℝ → State, u s = a ∧ Arc u f s H ∧ arcWeight u s H = φ a

theorem arrival (g : ℝ → State) (st : s ≤ H) :
    Reads (forcedValue g s H (fun _ => 1)) (fun t => (g t).val) s H := by
  intro a pos
  obtain ⟨u,init,arc⟩ := (forcedValue_pos_iff st).mp pos
  exact ⟨u,init,arc,by rw [arc.value st init, mul_one]⟩

private theorem attained (pos : 0 < coastValue t (fun _ => 1) a) :
    t ∈ (flowPrefix a).attained := by
  by_contra no
  rw [coastValue_of_dead _ no] at pos
  exact lt_irrefl _ pos

theorem coast (t : ℝ) : Reads (coastValue t (fun _ => 1)) (fun _ => 0) 0 t := by
  intro a pos
  have live := attained pos
  refine ⟨PeriodicIVP.flow.value a, PeriodicIVP.flow.initial _, Arc.of_coast live, ?_⟩
  rw [coastValue_of_live _ live, mul_one]
  rfl

private theorem weight_congr {u v : ℝ → State} (st : s ≤ H) (same : EqOn u v (Icc s H)) :
    arcWeight u s H = arcWeight v s H := by
  unfold arcWeight
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le st]
  exact fun _ hx => congrArg (fun a : State => wiener a.val ^ 2) (same hx)

/-- The prescribed part and the following free part share one force
for every initial state, including when the force jumps at the join. -/
theorem release (g : ℝ → State) (st : s ≤ H) (ht : 0 ≤ t) :
    Reads (forcedValue g s H (coastValue t (fun _ => 1)))
      (fun x => (Slice.release (H-s) (fun r => g (s+r)) (fun _ => Modes.still) x).val)
      0 (H-s+t) := by
  intro a pos
  obtain ⟨u,init,arc,paid⟩ := (forcedValue_test_pos_iff st _).mp pos
  have live := attained paid
  let T := H-s
  let v (r : ℝ) := u (s+r)
  let w := PeriodicIVP.flow.value (u H)
  let z := Slice.release T v w
  have start := sub_nonneg.mpr st
  have finish : T ≤ T+t := le_add_of_nonneg_right ht
  have meet : v T = w 0 := by simp [v,w,T,PeriodicIVP.flow.initial]
  have full : Arc z (fun x =>
      (Slice.release T (fun r => g (s+r)) (fun _ => Modes.still) x).val) 0 (T+t) := by
    apply Slice.attach (g := fun r => g (s+r)) arc.shift _ meet start finish
    simp only [T,add_sub_cancel_left, Modes.still_val]
    exact Arc.of_coast live
  have pre : arcWeight z 0 T = arcWeight u s H :=
    (weight_congr start (fun _ hx => Slice.release_left meet hx.2)).trans
      (Arc.shift_weight u s H)
  have post : arcWeight z T (T+t) = Real.exp (-flowAction (u H) t) := by
    rw [weight_congr (v := fun x => w (x-T)) finish
      (fun _ hx => Slice.release_right _ _ hx.1)]
    unfold arcWeight
    rw [intervalIntegral.integral_comp_sub_right (fun x => wiener (w x).val ^ 2),
      sub_self, add_sub_cancel_left]
    rfl
  refine ⟨z, ?_, full, ?_⟩
  · rw [show z 0 = v 0 from Slice.release_left meet start]
    simpa [v] using init
  · rw [← full.weight_mul le_rfl start finish le_rfl, pre, post, arc.value st init,
      coastValue_of_live _ live, mul_one]

/-- Lower envelope with arbitrarily close finite readings. -/
structure Envelope (φ : State → ℝ) (Q : ℝ → State → ℝ) : Prop where
  lower : ∀ (a : State) (t : ℝ), 0 ≤ t → φ a ≤ Q t a
  close : ∀ (a : State) (ε : ℝ), 0 < ε → ∃ t, 0 ≤ t ∧ Q t a < φ a + ε

theorem unforced : Envelope observable (fun t => coastValue t (fun _ => 1)) := by
  constructor
  · intro a t ht
    by_cases live : t ∈ (flowPrefix a).attained
    · rw [coastValue_of_live _ live, mul_one]
      exact G_le_prefix _ live
    rw [coastValue_of_dead _ live]
    exact le_of_not_gt fun h => live ((exactWeight a).global_of_pos h t ht)
  · intro a ε hε
    obtain ⟨t,ht,live,cheap⟩ := (exactWeight a).approximate ε hε
    refine ⟨t,ht,?_⟩
    rw [coastValue_of_live _ live, mul_one]
    exact cheap

variable {φ : State → ℝ} {Q : ℝ → State → ℝ}

theorem Envelope.force (env : Envelope φ Q) (g : ℝ → State) (st : s ≤ H) :
    Envelope (forcedValue g s H φ) (fun t => forcedValue g s H (Q t)) := by
  constructor
  · intro a t ht
    by_cases live : ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s H
    · obtain ⟨u,init,arc⟩ := live
      rw [arc.value st init, arc.value st init]
      exact mul_le_mul_of_nonneg_left (env.lower _ _ ht) (arcWeight_pos _ _ _).le
    rw [forcedValue_of_failure _ live, forcedValue_of_failure _ live]
  · intro a ε hε
    by_cases live : ∃ u : ℝ → State, u s = a ∧ Arc u (fun x => (g x).val) s H
    · obtain ⟨u,init,arc⟩ := live
      obtain ⟨t,ht,cheap⟩ := env.close (u H) ε hε
      refine ⟨t,ht,?_⟩
      rw [arc.value st init, arc.value st init]
      apply (mul_lt_mul_of_pos_left cheap (arcWeight_pos _ _ _)).trans_le
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_of_le_one_left hε.le (arcWeight_le_one _ st))
    refine ⟨0,le_rfl,?_⟩
    rwa [forcedValue_of_failure _ live, forcedValue_of_failure _ live, zero_add]

private theorem Envelope.one_sided (env : Envelope φ Q) (hφ : ∀ a, 0 ≤ φ a)
    (bound : ∀ t, 0 ≤ t → ∀ a b : State,
      |(Q t a)^((1:ℝ)/4) - (Q t b)^((1:ℝ)/4)| ≤ 2 * minusOne (a.val - b.val))
    (a b : State) :
    (φ a)^((1:ℝ)/4) - (φ b)^((1:ℝ)/4) ≤ 2 * minusOne (a.val - b.val) := by
  let D := 2 * minusOne (a.val - b.val)
  have c : ContinuousAt (fun ε => (φ b + ε)^((1:ℝ)/4) + D) 0 :=
    ((continuousAt_const.add continuousAt_id).rpow_const (Or.inr (by norm_num))).add
      continuousAt_const
  by_contra! bad
  have gap : (φ b + 0)^((1:ℝ)/4) + D < (φ a)^((1:ℝ)/4) := by
    rw [add_zero, add_comm]
    exact lt_sub_iff_add_lt.mp bad
  have near : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      0 < ε ∧ (φ b + ε)^((1:ℝ)/4) + D < (φ a)^((1:ℝ)/4) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (c.eventually_lt continuousAt_const gap)] with ε he h
    exact ⟨he,h⟩
  obtain ⟨ε,he,room⟩ := near.exists
  obtain ⟨t,ht,small⟩ := env.close b ε he
  have low := Real.rpow_le_rpow (hφ a) (env.lower a t ht) (by norm_num : 0 ≤ (1:ℝ)/4)
  have hi := Real.rpow_le_rpow ((hφ b).trans (env.lower b t ht)) small.le
    (by norm_num : 0 ≤ (1:ℝ)/4)
  have cmp := (abs_sub_le_iff.mp (bound t ht a b)).1
  unfold D at room
  linarith only [low,hi,room,cmp]

theorem Envelope.bound (env : Envelope φ Q) (hφ : ∀ a, 0 ≤ φ a)
    (bound : ∀ t, 0 ≤ t → ∀ a b : State,
      |(Q t a)^((1:ℝ)/4) - (Q t b)^((1:ℝ)/4)| ≤ 2 * minusOne (a.val - b.val))
    (a b : State) :
    |(φ a)^((1:ℝ)/4) - (φ b)^((1:ℝ)/4)| ≤ 2 * minusOne (a.val - b.val) := by
  refine abs_sub_le_iff.mpr ⟨env.one_sided hφ bound a b,?_⟩
  rw [minusOne_sub_rev]
  exact env.one_sided hφ bound b a

end
end APulso.QuarterFlow
