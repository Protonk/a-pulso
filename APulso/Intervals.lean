import APulso.Restart
import APulso.Insertion

/-! Accumulated action at physical times. The endpoint of a comparison
window may fall strictly inside an original coast. No upper bound on
individual coast durations or lower bound on kick gaps is assumed. -/

namespace APulso.History
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Set
noncomputable section
variable {a b : State}

/-- Accumulated action, continued constantly outside the recorded interval. -/
def accrued : {b : State} → History a b → ℝ → ℝ
  | _, .start, _ => 0
  | _, .kick w _, t => w.accrued t
  | _, @History.coast _ c w h _, t =>
    if t ≤ w.elapsed then w.accrued t
    else w.action + flowAction c (min (t - w.elapsed) h)

theorem accrued_end (w : History a b) {t : ℝ} (ht : w.elapsed ≤ t) : w.accrued t = w.action := by
  induction w with
  | start => rfl
  | kick w _ ih => exact ih ht
  | @coast c w h live ih =>
    rw [elapsed] at ht
    rw [accrued, action]
    split
    next e =>
      have z : h = 0 := by linarith [live.1]
      rw [ih (by linarith [live.1]), z, show flowAction c 0 = 0 from (flowPrefix c).action_zero,
        add_zero]
    next => rw [min_eq_right (by linarith : h ≤ t - w.elapsed)]

theorem accrued_zero (w : History a b) : w.accrued 0 = 0 := by
  induction w with
  | start => rfl
  | kick _ _ ih => exact ih
  | coast w _ _ ih => rw [accrued, if_pos w.elapsed_nonneg, ih]

/-- Every interval of length at most Δ spends at most η in the original run. -/
def Window (w : History a b) (Δ η : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ w.elapsed → v-u ≤ Δ → w.accrued v - w.accrued u ≤ η

/-- All intervals have the same prescribed action modulus. -/
def Controlled (w : History a b) (ω : ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ w.elapsed → w.accrued v - w.accrued u ≤ ω (v-u)

/-- Factor a history at a numbered mark. Physical clocks and cumulative
actions in the suffix start again at zero. -/
theorem factor (w : History a b) (i : ℕ) :
    ∃ (c : State) (p : History a c) (q : History c b),
      p.events = w.events.take i ∧ q.events = w.events.drop i ∧
      w.stamp i = (p.elapsed,p.action) ∧ w.elapsed = p.elapsed + q.elapsed ∧
      ∀ t, 0 ≤ t → w.accrued (p.elapsed+t) = p.action + q.accrued t := by
  induction w with
  | start => exact ⟨_,start,start,by simp [events],by simp [events],rfl,by simp [elapsed],
      fun _ _ => by simp [accrued,action]⟩
  | @kick b w d ih =>
    by_cases h : i ≤ w.events.length
    · obtain ⟨c,p,q,pe,qe,st,tm,ac⟩ := ih
      refine ⟨c,p,q.kick d,?_,?_,?_,tm,ac⟩
      · rw [events, List.take_append_of_le_length h, pe]
      · rw [events, events, List.drop_append_of_le_length h, qe]
      · rw [stamp, prefixAt, if_pos h]; exact st
    · have l : (w.kick d).events.length ≤ i := by simp [events]; omega
      exact ⟨_,w.kick d,start,(List.take_of_length_le l).symm,
        (List.drop_of_length_le l).symm, stamp_last _ l, (add_zero _).symm, fun _ ht => by
          rw [accrued_end _ (le_add_of_nonneg_right ht), accrued, add_zero]⟩
  | @coast b w h live ih =>
    by_cases l : i ≤ w.events.length
    · obtain ⟨c,p,q,pe,qe,st,tm,ac⟩ := ih
      refine ⟨c,p,q.coast h live,?_,?_,?_,?_,?_⟩
      · rw [events, List.take_append_of_le_length l, pe]
      · rw [events, events, List.drop_append_of_le_length l, qe]
      · rw [stamp, prefixAt, if_pos l]; exact st
      · rw [elapsed, elapsed, tm, add_assoc]
      · have act := ac q.elapsed q.elapsed_nonneg
        rw [← tm, accrued_end _ le_rfl, accrued_end _ le_rfl] at act
        intro t ht
        rw [accrued, accrued, tm]
        simp only [add_le_add_iff_left]
        split
        · exact ac t ht
        · rw [act, add_assoc, add_sub_add_left_eq_sub]
    · have n : (w.coast h live).events.length ≤ i := by simp [events]; omega
      exact ⟨_,w.coast h live,start,(List.take_of_length_le n).symm,
        (List.drop_of_length_le n).symm, stamp_last _ n, (add_zero _).symm, fun _ ht => by
          rw [accrued_end _ (le_add_of_nonneg_right ht), accrued, add_zero]⟩

private theorem payoff_congr (pre l r : List Instruction)
    (eq : ∀ y, payoff l y = payoff r y) (x : State) :
    payoff (pre ++ l) x = payoff (pre ++ r) x := by
  induction pre generalizing x with
  | nil => exact eq _
  | cons c cs ih =>
    rw [List.cons_append, List.cons_append]
    cases c with
    | kick d => rw [payoff_kick, payoff_kick, ih]
    | coast t =>
      by_cases live : t ∈ (flowPrefix x).attained
      · rw [payoff_coast_of_live _ _ live, payoff_coast_of_live _ _ live, ih]
      · rw [payoff_coast_of_dead _ _ live, payoff_coast_of_dead _ _ live]

/-- The prefix of a prescribed physical duration can cut an old coast.
The factorization is valid for every edited starting state and suffix. -/
theorem split_time (w : History a b) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ w.elapsed) :
    ∃ (c : State) (u : History a c) (tail : List Instruction),
      u.elapsed = s ∧ u.action = w.accrued s ∧
      ∀ (x : State) (cs : List Instruction),
        payoff (w.events ++ cs) x = payoff (u.events ++ (tail ++ cs)) x := by
  induction w with
  | start =>
    refine ⟨_,start,[],le_antisymm hs ht, rfl,?_⟩
    simp
  | kick w d ih =>
    obtain ⟨c,u,k,t,e,f⟩ := ih ht
    refine ⟨c,u,k ++ [.kick d],t,e,?_⟩
    intro x cs
    rw [events, List.append_assoc, f, List.append_assoc]
  | @coast c w t live ih =>
    by_cases early : s ≤ w.elapsed
    · obtain ⟨b,u,k,l,e,f⟩ := ih early
      refine ⟨b,u,k ++ [.coast t],l,?_,?_⟩
      · rw [accrued, if_pos early, e]
      · intro x cs
        rw [events, List.append_assoc, f, List.append_assoc]
    · rw [elapsed] at ht
      have lo : 0 ≤ s - w.elapsed := by linarith
      have hi : s - w.elapsed ≤ t := by linarith
      have h : s - w.elapsed ∈ (flowPrefix c).attained :=
        (exactWeight c).live_prefix lo hi live
      refine ⟨_,w.coast _ h,[.coast (t - (s-w.elapsed))],?_,?_,?_⟩
      · rw [elapsed]; ring
      · rw [accrued, if_neg early, min_eq_left hi, action]
      · intro x cs
        simp only [events, List.append_assoc, List.singleton_append]
        apply payoff_congr
        intro y
        simpa only [add_sub_cancel] using payoff_split_coast cs y lo (sub_nonneg.mpr hi)

end
end APulso.History
