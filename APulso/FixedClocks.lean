import APulso.FixedHorizon
import APulso.Physical

/-! Fix both the edit date and the horizon. The two coasts carrying
the hidden direction now straddle the edit. The edited solution may
need to coast for nearly the entire remaining time. -/

namespace APulso.Modes
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Real
noncomputable section
variable {s τ H r : ℝ}

private def duration : Instruction → ℝ
  | .coast t => t
  | .kick _ => 0

private theorem clock {a b : State} (w : History a b) :
    w.elapsed = (w.events.map duration).sum := by
  induction w with
  | start => rfl
  | coast _ _ _ ih | kick _ _ ih => simp [History.elapsed,History.events,duration,ih]

/-- The times of the three kicks are τ−h, τ, τ+h. Cut four occurs at τ. -/
def Around (τ H : ℝ) := {w : History still still //
  w.elapsed = H ∧ w.kickMass ≤ 1/4 ∧ w.impulse = 0 ∧
  ∃ (h : ℝ) (x y z : State), 0 < h ∧ h ≤ τ ∧ h ≤ H-τ ∧
    w.events = [.coast (τ-h),.kick x,.coast h,.kick y,.coast h,.kick z,.coast (H-τ-h)]}

theorem Around.edit_date (w : Around τ H) : (w.val.stamp 4).1 = τ := by
  obtain ⟨h,x,y,z,_,_,_,ev⟩ := w.property.2.2.2
  change (w.val.prefixAt 4).2.elapsed = τ
  rw [clock,w.val.prefixAt_events,ev]
  change ([Instruction.coast (τ-h),.kick x,.coast h,.kick y].map duration).sum = τ
  simp [duration]

theorem Around.fresh_at (w : Around τ H) (small : r ≤ 1/24) (d : Ball r) :
    APulso.fresh (w.val.editedAt d.val τ) still = APulso.fresh (w.val.edited d.val 4) still := by
  have room : w.val.room d.val (1/8) := by
    apply w.val.room_of_budget
    rw [still_G]
    linarith only [w.property.2.1, d.property,small]
  have eq := room.fresh_at_stamp (by norm_num) 4
  rw [w.edit_date] at eq
  exact eq

private def waitEnd (w : History still still) (hs : 0 ≤ s) :=
  relabel (w.coast s (still_coast hs).1) (still_coast hs).2.1

private theorem wait_record {w v : History still still} (hs : 0 ≤ s)
    (same : publicRecord w = publicRecord v) :
    publicRecord (waitEnd w hs) = publicRecord (waitEnd v hs) := by
  have read {b : State} (x : History still b) :
      ((marks x).getLast?.map Mark.cost).getD 0 = x.cost := by
    cases x <;> simp [marks,mark,History.cost,History.kickSum]
  have ms : marks w = marks v := congrArg Prod.fst same
  have cost : w.cost = v.cost := by rw [← read w,← read v,ms]
  have stamp := congrArg readStamp ms
  rw [readStamp_marks,readStamp_marks] at stamp
  obtain ⟨time,act⟩ := Prod.mk.inj stamp
  have impulse : w.impulse = v.impulse := congrArg (fun z => z.2.1) same
  have coast (u : History still still) :
      (u.coast s (still_coast hs).1).cost = u.cost := rfl
  unfold publicRecord
  refine Prod.ext ?_ (Prod.ext ?_ ((History.future_eq_iff _ _).mpr ⟨rfl,?_⟩))
  all_goals simp [waitEnd,relabel_data,marks,mark,ms,History.elapsed,time,History.action,
    act,coast,cost,History.impulse,impulse]

/-- The loss in guaranteed resolution depends only on the time left
after the edit. Both clocks are fixed before the proposed bit width. -/
theorem no_fresh_memory_between (ht : 0 < τ) (lt : τ < H)
    (hr : 0 < r) (small : r ≤ 1/24) (b : ℕ) :
    ¬ ApproxWithBits (fun w : Around τ H => publicRecord w.val)
      (fun w (d : Ball r) => APulso.fresh (w.val.editedAt d.val τ) still)
      ((exp (-2*(H-τ))*r)^2/100000) b := by
  intro scheme
  let ε := (exp (-2*(H-τ))*r)^2/100000
  let η := (1 - matched r (H-τ) - 2*ε)/2
  have gap : 2*ε < 1 - matched r (H-τ) := wait_resolution hr small (sub_nonneg.mpr lt.le)
  have pos : 0 < η := by unfold η; linarith
  obtain ⟨w,d,same,table⟩ := terminal_table (lt_min ht (sub_pos.mpr lt)) hr small pos (2^b+1)
  let h := (w 0).val.elapsed/2
  have len (i) : (w i).val.elapsed = 2*h := by
    rw [(visible (same i 0)).2.1]
    unfold h
    ring
  have pattern (i) : ∃ x y z, 0 < h ∧ (w i).val.events =
      [.kick x,.coast h,.kick y,.coast h,.kick z] := by
    obtain ⟨x,y,z,t,tp,e⟩ := (w i).property.2.2.2
    have l := len i
    rw [clock,e] at l
    simp [duration] at l
    rw [show h = t by linarith]
    exact ⟨x,y,z,tp,e⟩
  obtain ⟨_,_,_,hp,_⟩ := pattern 0
  have dur := (len 0).symm.trans_le (w 0).property.1
  have left : h ≤ τ := by linarith only [hp,(le_min_iff.mp dur).1]
  have right : h ≤ H-τ := by linarith only [hp,(le_min_iff.mp dur).2]
  have hs := sub_nonneg.mpr right
  choose v pre using fun i => after_rest (sub_nonneg.mpr left) (w i).val
  let u (i) := waitEnd (v i) hs
  have events (i) : (u i).events = .coast (τ-h) :: ((w i).val.events ++ [.coast (H-τ-h)]) := by
    simp [u,waitEnd,relabel_data,History.events,(pre i).events]
  have valid (i) : ∃ z : Around τ H, z.val = u i := by
    refine ⟨⟨u i,?_,?_,?_,?_⟩,rfl⟩
    · simp only [u,waitEnd,relabel_data,History.elapsed,(pre i).elapsed,len]; ring
    · simpa only [u,waitEnd,relabel_data,History.kickMass,(pre i).mass] using (w i).property.2.1
    · simp only [u,waitEnd,relabel_data,History.impulse,(pre i).impulse,(w i).property.2.2.1]
    obtain ⟨x,y,z,_,e⟩ := pattern i
    exact ⟨h,x,y,z,hp,left,right,by rw [events,e]; rfl⟩
  choose run eq using valid
  have equal (i j) : publicRecord (run i).val = publicRecord (run j).val := by
    rw [eq,eq]
    exact wait_record hs ((pre i).record (pre j) (same i j))
  have answer (i j) : APulso.fresh ((run i).val.editedAt (d j).val τ) still =
      terminal (H-τ-h) (w i) (d j) := by
    obtain ⟨x,y,z,_,e⟩ := pattern i
    have coast := still_coast (sub_nonneg.mpr left)
    rw [(run i).fresh_at small (d j),eq,History.edited,events,terminal,History.edited,e]
    exact (fresh_coast_of_live _ still coast.1).trans (by rw [coast.2.1]; rfl)
  have bound : matched r (H-τ-h) ≤ matched r (H-τ) := by
    unfold matched
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply neg_le_neg
    apply pow_le_pow_left₀ (by positivity) _ 2
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact exp_le_exp.mpr (by linarith only [hp])
  have width := scheme.diagonal_le run equal d (by
    intro i j ne
    have hit := table i i _ hs
    have miss := table j i _ hs
    rw [if_pos rfl,abs_lt] at hit
    rw [if_neg ne.symm,abs_lt] at miss
    rw [answer,answer]
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    change 2*ε < _
    unfold η at hit miss
    linarith only [hit.2,miss.1,bound])
  exact (Nat.lt_succ_self _).not_ge width

end
end APulso.Modes
