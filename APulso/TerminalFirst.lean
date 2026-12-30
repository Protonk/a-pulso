import APulso.TerminalJoin
import APulso.ForcedValue

/-! A failed horizon determines a first missed date. Each shorter
attained arc contributes its actual endpoint to one common motion. -/

namespace APulso.TerminalFirst
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Set Filter
open TerminalRows TerminalJoin
noncomputable section

variable {a : State} {g u v : ℝ → State} {t H : ℝ}

/-- Realize all attained prefixes on one function. Values outside
these prefixes are arbitrary and never used for an endpoint. -/
private theorem common (g : ℝ → State) (a : State) :
    ∃ u : ℝ → State, ∀ t : ℝ, ∀ v : ℝ → State, v 0 = a →
      Arc v (fun r => (g r).val) 0 t → EqOn u v (Icc 0 t) := by
  refine ⟨fun r => ((forcedEndpoint g 0 r a).getD (1,a)).2, ?_⟩
  intro t v init arc r hr
  change ((forcedEndpoint g 0 r a).getD (1,a)).2 = v r
  rw [(arc.restrict le_rfl hr.2).endpoint hr.1 init]
  rfl

private theorem agree (arc : Arc v (fun r => (g r).val) 0 t) (eq : EqOn u v (Icc 0 t)) :
    Arc u (fun r => (g r).val) 0 t := by
  refine ⟨arc.regular.congr (fun x hx => congrArg hilbert3 (eq hx)), ?_⟩
  intro x hx k
  have here := Ico_subset_Icc_self hx
  rw [eq here]
  apply (arc.equation x hx k).congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)]
    with y hy le
  rw [eq (show y ∈ Icc 0 t from ⟨hx.1.trans hy,le.le⟩)]

/-- Every date below T is attained and every later one fails. -/
theorem cutoff (hH : 0 ≤ H) (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (miss : forcedEndpoint g 0 H a = none) :
    ∃ T ∈ Ioc 0 H, (∀ t ∈ Ico 0 T, ∃ v, v 0 = a ∧ Arc v (fun r => (g r).val) 0 t) ∧
      ∀ t ≥ T, forcedEndpoint g 0 t a = none := by
  let A := {t : ℝ | t ∈ Icc 0 H ∧ ∃ v, v 0 = a ∧ Arc v (fun r => (g r).val) 0 t}
  have zero : (0:ℝ) ∈ A := ⟨⟨le_rfl,hH⟩,fun _ => a,rfl,continuousOn_const,by simp⟩
  have up : BddAbove A := ⟨H,fun _ h => h.1.2⟩
  let T := sSup A
  have lo : 0 ≤ T := le_csSup up zero
  have hi : T ≤ H := csSup_le ⟨_,zero⟩ (fun _ h => h.1.2)
  have out : T ∉ A := by
    rintro ⟨_,v,init,arc⟩
    have strict : T < H := hi.lt_of_ne (fun eq =>
      (forcedEndpoint_eq_none_iff hH).mp miss ⟨v,init,eq ▸ arc⟩)
    obtain ⟨δ,pos,loc⟩ := forced_local hH cg ‖hilbert3 (v T)‖
    obtain ⟨w,start,step⟩ := loc T ⟨lo,hi⟩ (v T) le_rfl
    have more : T < min (T+δ) H := lt_min (lt_add_of_pos_right T pos) strict
    obtain ⟨u,eq,full⟩ := arc.glue step lo more.le start.symm
    exact more.not_ge (le_csSup up (show min (T+δ) H ∈ A from
      ⟨⟨lo.trans more.le,min_le_right ..⟩,u,eq.trans init,full⟩))
  refine ⟨T,⟨lo.lt_of_ne (fun eq => out (eq ▸ zero)),hi⟩,?_,?_⟩
  · intro t ht
    obtain ⟨r,⟨_,v,init,arc⟩,later⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨_,zero⟩) ht.2
    exact ⟨v,init,arc.restrict le_rfl later.le⟩
  intro t ht
  apply (forcedEndpoint_eq_none_iff (lo.trans ht)).mpr
  rintro ⟨v,init,arc⟩
  exact out ⟨⟨lo,hi⟩,v,init,arc.restrict le_rfl ht⟩

/-- A missed request at H supplies one motion on [0,T) for some
positive T ≤ H. No extension agrees with that motion through T. -/
theorem first (hH : 0 ≤ H) (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 H))
    (miss : forcedEndpoint g 0 H a = none) :
    ∃ T ∈ Ioc 0 H, forcedEndpoint g 0 T a = none ∧
      ∃ u : ℝ → State, u 0 = a ∧ Run u g 0 T ∧ ¬ Joins u g 0 T := by
  obtain ⟨T,hT,before,after⟩ := cutoff hH cg miss
  obtain ⟨u,all⟩ := common g a
  have init : u 0 = a := by
    obtain ⟨v,eq,arc⟩ := before 0 ⟨le_rfl,hT.1⟩
    exact (all 0 v eq arc ⟨le_rfl,le_rfl⟩).trans eq
  refine ⟨T,hT,after T le_rfl,u,init,⟨hT.1,cg.mono (Icc_subset_Icc_right hT.2),?_⟩,?_⟩
  · intro t ht
    obtain ⟨v,eq,arc⟩ := before t ht
    exact agree arc (all t v eq arc)
  rintro ⟨v,eq,arc⟩
  exact (forcedEndpoint_eq_none_iff hT.1.le).mp (after T le_rfl)
    ⟨v,(eq (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,hT.1⟩)).trans init,arc⟩

end
end APulso.TerminalFirst
