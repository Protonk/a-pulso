import APulso.CutThreshold
import APulso.ForcedValue

/-! Return from the matched rate to the tests at the original starting
state. The run fixes the force and all closed prefixes through dates
strictly before T. Its assigned value at T never enters the tests. -/

namespace Connections.Return
open Toromi Toromi.SuccessorProcedure Toromi.GlobalControl Toromi.Lifetime
open APulso APulso.TerminalJoin APulso.TerminalRows APulso.CutFlow Set Filter
open scoped Topology

variable {u v g : ℝ → State} {a : State} {s T r : ℝ}

private theorem agreement (run : Run u g s T) (init : u s = a)
    (start : v s = a) (full : Arc v (fun x => (g x).val) s T) :
    EqOn v u (Ico s T) := by
  intro t ht
  exact ((full.restrict le_rfl ht.2.le).unique (run.arc t ht)
    (start.trans init.symm)) ⟨ht.1,le_rfl⟩

theorem join_full (run : Run u g s T) (init : u s = a) :
    Joins u g s T ↔ ∃ v, v s = a ∧ Arc v (fun x => (g x).val) s T := by
  constructor
  · rintro ⟨v,agree,full⟩
    exact ⟨v,(agree (left_mem_Ico.mpr run.lt)).trans init,full⟩
  · rintro ⟨v,start,full⟩
    exact ⟨v,agreement run init start full,full⟩

theorem join_endpoint (run : Run u g s T) (init : u s = a) :
    Joins u g s T ↔ (forcedEndpoint g s T a).isSome := by
  rw [forcedEndpoint_isSome_iff run.lt.le, forcedValue_pos_iff run.lt.le]
  exact join_full run init

/-- §1.39.4. The row test names the state. The recurring bound supplies
the join needed to read those rows as an attained endpoint. -/
theorem named_endpoint (run : Run u g s T) (init : u s = a) (b : State) :
    (∃ p, forcedEndpoint g s T a = some (p,b)) ↔
      TerminalRows.trace u T = b.val ∧ Cofinal u s T := by
  rw [← join_at run b]
  constructor
  · rintro ⟨p,ep⟩
    obtain ⟨v,agree,full⟩ := (join_endpoint run init).mpr (by simp [ep])
    rw [full.endpoint run.lt.le ((agree (left_mem_Ico.mpr run.lt)).trans init)] at ep
    exact ⟨v,agree,full,(Prod.mk.inj (Option.some.inj ep)).2⟩
  · rintro ⟨v,agree,full,rfl⟩
    exact ⟨_,full.endpoint run.lt.le ((agree (left_mem_Ico.mpr run.lt)).trans init)⟩

/-- Keep the earlier date r fixed while t approaches T from below. -/
def Below (u g : ℝ → State) (r T : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[<] T, Real.sqrt (T-t) * matchedRate u g r t < 1 / 262144000

theorem matched_endpoint (run : Run u g s T) (init : u s = a) (hr : r ∈ Ico s T) :
    Below u g r T ↔ (forcedEndpoint g s T a).isSome := by
  rw [Below, ← matchedThreshold_eq, ← matched_threshold_criterion run hr]
  exact join_endpoint run init

theorem endpoint_test (run : Run u g s T) (init : u s = a) (hr : r ∈ Ico s T) :
    Below u g r T ↔ 0 < forcedValue g s T (fun _ => 1) a :=
  (matched_endpoint run init hr).trans (forcedEndpoint_isSome_iff run.lt.le)

/-- §1.42.17. The maximum exists even on a miss, when it is zero. -/
theorem matched_peak (run : Run u g s T) (init : u s = a) (hr : r ∈ Ico s T) :
    Below u g r T ↔ ∃ m : ℝ, 0 < m ∧
      IsGreatest (range fun d => forcedValue g s T (payoff [.kick d]) a) m := by
  have peak := forcedValue_peak g run.lt.le a
  rw [endpoint_test run init hr]
  exact ⟨fun pos => ⟨_,pos,peak⟩,fun ⟨_,pos,top⟩ => pos.trans_le (peak.2 top.1)⟩

/-- §1.3.18. Switching off asks for a global unforced future as well. -/
theorem switch_off (run : Run u g s T) (init : u s = a) (hr : r ∈ Ico s T) :
    0 < forcedValue g s T observable a ↔ Below u g r T ∧
      ∃ b : State, TerminalRows.trace u T = b.val ∧ PeriodicIVP.flow.limit b = none := by
  rw [forcedSwitchOff_pos_iff run.lt.le, matched_endpoint run init hr, ← join_endpoint run init]
  constructor
  · rintro ⟨v,start,full,global⟩
    have agree := agreement run init start full
    exact ⟨⟨v,agree,full⟩,v T,run.trace_eq agree full,global⟩
  · rintro ⟨⟨v,agree,full⟩,b,row,global⟩
    have eq : v T = b := Subtype.ext ((run.trace_eq agree full).symm.trans row)
    exact ⟨v,(agree (left_mem_Ico.mpr run.lt)).trans init,full,eq.symm ▸ global⟩

end Connections.Return
