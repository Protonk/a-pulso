import APulso.MeshHistory
import APulso.Physical
import APulso.Primitive

/-! A strict integrated force budget makes every mesh attainable,
regardless of the cell widths. Each scheduled kick spends at most the
negative Wiener mass of the force over that cell. -/

namespace APulso.Mesh
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl Set
noncomputable section

/-- At each node the mass spent so far certifies a global unforced
future from that node. This supplies the next coast. -/
theorem realize_mass {h H : ℝ} (p : Mesh h H) (g : ℝ → State) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H)) (a : State)
    (small : 3 * (∫ x in (0 : ℝ)..H, minusOne (g x).val) < observable a) :
    ∃ b, ∃ w : History a b, w.events = p.events (Primitive.path g hH) ∧
      w.kickMass ≤ ∫ x in (0 : ℝ)..H, minusOne (g x).val := by
  let P := Primitive.path g hH
  let f (x : ℝ) := minusOne (g x).val
  have cont : ContinuousOn f (Icc 0 H) :=
    (path_masses (Primitive.continuous3 cg) (fun t _ => (g t).property.1.1) (fun _ _ _ => rfl)).1
  suffices run : ∀ {t : ℝ} (q : Mesh h t), t ≤ H →
      ∃ b, ∃ w : History a b, w.events = q.events P ∧ w.kickMass ≤ ∫ x in (0 : ℝ)..t, f x from
    run p le_rfl
  intro t q
  induction q with
  | start =>
    exact fun _ => ⟨a, .start, rfl, by rw [History.kickMass, intervalIntegral.integral_same]⟩
  | @step s t q le _ ih =>
    intro ht
    have hs := le.trans ht
    obtain ⟨b, w, eventsEq, spent⟩ := ih hs
    have sub : (∫ x in (0 : ℝ)..s, f x) ≤ ∫ x in (0 : ℝ)..H, f x :=
      intervalIntegral.integral_mono_interval le_rfl q.nonneg hs
        (Filter.Eventually.of_forall (fun x => minusOne_nonneg (g x).val))
        (cont.intervalIntegrable_of_Icc hH)
    have affordable : w.cost < observable a :=
      w.cost_le_kickMass.trans_lt ((mul_le_mul_of_nonneg_left (spent.trans sub)
        (by norm_num : (0 : ℝ) ≤ 3)).trans_lt small)
    have live : t - s ∈ (flowPrefix b).attained :=
      ⟨sub_nonneg.mpr le, by simp [before, (w.switchOff affordable).1]⟩
    refine ⟨_, (w.coast (t - s) live).kick (stateDifference (P t) (P s)), ?_, ?_⟩
    · simp only [History.events, events, eventsEq, List.append_assoc, List.singleton_append]
    · rw [History.kickMass, History.kickMass,
        ← intervalIntegral.integral_add_adjacent_intervals (f := f)
          ((cont.mono (Icc_subset_Icc_right hs)).intervalIntegrable_of_Icc q.nonneg)
          ((cont.mono (Icc_subset_Icc q.nonneg ht)).intervalIntegrable_of_Icc le)]
      exact add_le_add spent (Primitive.increment_bounds hH cg q.nonneg le ht).1

/-- The allowance r for a later insertion survives every partition. -/
theorem realize_budget {h H m r : ℝ} (p : Mesh h H) (g : ℝ → State) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (a : State) (hm : 0 < m) (hr : 0 ≤ r)
    (budget : 3 * ((∫ x in (0 : ℝ)..H, minusOne (g x).val) + r) ≤ observable a - m) :
    ∃ b, ∃ w : History a b, w.events = p.events (Primitive.path g hH) ∧ m + 3*r ≤ w.reading := by
  obtain ⟨b, w, eq, spent⟩ := p.realize_mass g hH cg a (by linarith only [hm, hr, budget])
  refine ⟨b, w, eq, ?_⟩
  unfold History.reading
  linarith only [(abs_le.mp w.bound).1, w.cost_le_kickMass, spent, budget]

/-- Every prescribed intervention in the budget has an actual finite
replay with a positive discounted reading, even on a coarse partition. -/
theorem replay_budget {h H m τ : ℝ} (p : Mesh h H) (g : ℝ → State) (hH : 0 ≤ H)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (a d : State) (hm : 0 < m) (ht : τ ∈ Icc 0 H)
    (budget : 3 * ((∫ x in (0 : ℝ)..H, minusOne (g x).val) + minusOne d.val) ≤
      observable a - m) :
    ∃ y, ∃ v : History a y, v.events = p.edited (Primitive.path g hH) d τ ∧ m ≤ v.reading := by
  obtain ⟨b,w,eq,room⟩ := p.realize_budget g hH cg a hm (minusOne_nonneg _) budget
  obtain ⟨time,edit⟩ := p.realized _ w eq
  have admissible : w.room d m := room
  have floor := (admissible.attainedAt hm (t := τ) (by rwa [time])).1
  rw [edit] at floor
  obtain ⟨y,v,ev⟩ := history_of_payoff_pos (hm.trans_le floor)
  exact ⟨y,v,ev,by rw [← ev,v.original] at floor; exact floor⟩

end
end APulso.Mesh
