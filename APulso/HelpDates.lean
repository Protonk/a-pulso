import APulso.HelpTurn
import APulso.HelpLoss

/-! The dates, the recipient's whole coast and all initial magnitudes
can be fixed before asking for any finite list of strict signs. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open APulso.Brocot Set Filter Topology
open scoped InnerProductSpace
noncomputable section

variable {ref p : Profile} {T : ℝ} {m n : ℕ}

/-- Add an earlier date, common to all the choices already made and
both choices of the new sign. -/
theorem Ready.dates {η δ : ℝ} (h : ref.Ready (m+n)) (hm : 2 ≤ m) (pos : 0 < T) (hT : T ≤ 1)
    (near : 0 < η) (short : 0 < δ)
    (grow : ∀ t ∈ Ioc 0 T, 0 < gain (ref.coast t) (V 0)) (work : ref.Margins T) :
    ∃ d : Fin n → ℝ, StrictMono d ∧ (∀ i, d i ∈ Ioo 0 (min δ T)) ∧
      ∀ b : Fin n → Bool, ∃ p, p.Ready m ∧ ref.Close p η ∧ Record ref p T d b := by
  induction n generalizing m with
  | zero =>
    exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
      fun _ => ⟨ref,h,by intro j; simpa using near,
        fun _ _ => rfl,fun _ => rfl,grow,work,fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨d,strict,dates,fit⟩ := ih (m := m+1) (by rwa [show m+1+n=m+(n+1) by omega])
      (by omega)
    have each (b : Fin (n+1) → Bool) :
        ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ q, q.Ready m ∧ ref.Close q η ∧ Record ref q T (Fin.cons t d) b := by
      obtain ⟨p,r,close,rec⟩ := fit (fun i => b i.succ)
      obtain ⟨q,a,hq,nearby,early⟩ := r.turn_one hm hT (fun i => (dates i).1) rec close (b 0)
      filter_upwards [early] with t e
      refine ⟨q,a,nearby,hq.film,hq.norm,hq.growing,hq.giving,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => simpa using e
      | succ j => simpa using hq.seen j
    have before : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t < d i :=
      eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (dates i).1)
    have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 (min δ T) :=
      Ioo_mem_nhdsGT (lt_min short pos)
    obtain ⟨t,ht,lt,all⟩ := (small.and (before.and (eventually_all.mpr each))).exists
    refine ⟨Fin.cons t d,Fin.strictMono_cons.mpr ⟨lt,strict⟩,?_,all⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using ht
    | succ j => simpa using dates j

theorem initial_window (h : p.Agrees 1) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ T < ε ∧ T ≤ 1 ∧ p.Margins T ∧
      ∀ t ∈ Ioc 0 T, 0 < gain (p.coast t) (V 0) := by
  have left : rowWork p.state (V (-1)) < -2 := by rw [h.work.1]; norm_num
  have right : 11 < rowWork p.state (V 1) := by rw [h.work.2]; norm_num
  have gap : 6 < erasureGap p.state (V (-1)) (V 0) := by rw [h.gap]; norm_num
  have start := ((opening_work _ _).eventually_lt_const left).and
    (((opening_work _ _).eventually_const_lt right).and (p.gap_opening.eventually_const_lt gap))
  obtain ⟨δ,pos,good⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((h.opening one_pos).and start)
  obtain ⟨T,ht,lt⟩ := exists_between (show 0 < min δ (min ε 1) from lt_min pos (lt_min he one_pos))
  rw [lt_min_iff,lt_min_iff] at lt
  have inRange (t : ℝ) (hx : t ∈ Ioc 0 T) := good (show t ∈ Ioo 0 δ from
    ⟨hx.1,hx.2.trans_lt lt.1⟩)
  refine ⟨T,ht,lt.2.1,lt.2.2.le,?_,fun t hh => (inRange t hh).1.1⟩
  intro t hx
  rcases hx.1.eq_or_lt with e|pos
  · subst t
    rw [coast,PeriodicIVP.flow.initial]
    exact ⟨left,right,gap⟩
  exact (inRange t ⟨pos,hx.2⟩).2

theorem Record.answer {d : Fin n → ℝ} {b : Fin n → Bool}
    (r : Record ref p T d b) (dates : ∀ i, d i ∈ Ioo 0 T) (i : Fin n) :
    let u := p.coast (d i)
    (p.HasDonor (d i) ↔ b i = true) ∧
      (if b i then 0 < effect u (V (-1)) u.val (V 0)
        else effect u (V (-1)) u.val (V 0) < 0) := by
  obtain ⟨lt,gt,_⟩ := r.giving _ (Ioo_subset_Icc_self (dates i))
  have wind := p.wind (dates i).1.le
  change (p.HasDonor _ ↔ _) ∧ _
  simp only [HasDonor,wind.only_left (lt.trans (by norm_num)) (le_trans (by norm_num) gt.le),wind.left]
  have h := r.seen i
  unfold Sees at h
  cases e : b i <;> simp [e] at h ⊢
  · exact ⟨h.le,h⟩
  · exact h

/-- A positive date strictly between two disagreeing answers.
The donor still gives and erasing it still reduces the input.
No donor raises the gain at this recipient at the crossing. -/
theorem Record.between {d : Fin n → ℝ} {b : Fin n → Bool}
    (r : Record ref p T d b) (dates : ∀ i, d i ∈ Ioo 0 T) {i j : Fin n}
    (lt : d i < d j) (flip : b i ≠ b j) :
    ∃ t ∈ Ioo (d i) (d j), let u := p.coast t
      u.val (V 0) ≠ 0 ∧ 0 < gain u (V 0) ∧ rowWork u (V (-1)) < -2 ∧
      6 < erasureGap u (V (-1)) (V 0) ∧
      effect u (V (-1)) u.val (V 0) = 0 ∧ ¬p.HasDonor t ∧
      (b i = true → (inner ℂ (u.val (V 0)) (removedRate u (V (-1)) (V 0))).re < -3) := by
  let f := fun t => effect (p.coast t) (V (-1)) (p.coast t).val (V 0)
  have cc : ContinuousOn f (Icc (d i) (d j)) :=
    (help_cont (p.live ((dates i).1.trans (dates i).2).le)
      (k := V (-1)) (q := V 0) (by simp [Rows.pair,V])).mono
        (Icc_subset_Icc (dates i).1.le (dates j).2.le)
  have x : if b i then 0 < f (d i) else f (d i) < 0 := (r.answer dates i).2
  have y : if b j then 0 < f (d j) else f (d j) < 0 := (r.answer dates j).2
  have cross : ∃ t ∈ Ioo (d i) (d j), f t = 0 ∧
      (b i = true → (inner ℂ ((p.coast t).val (V 0))
        (removedRate (p.coast t) (V (-1)) (V 0))).re < -3) := by
    cases l : b i <;> cases u : b j <;> simp [l,u] at x y flip
    · obtain ⟨t,ht,zero⟩ := intermediate_value_Ioo lt.le cc
        (show 0 ∈ Ioo (f (d i)) (f (d j)) from ⟨x,y⟩)
      exact ⟨t,ht,zero,by simp⟩
    obtain ⟨t,ht,zero,cost⟩ := loss_of_help (p.live (dates j).1.le)
      (dates i).1.le lt (k := V (-1)) (q := V 0) (by simp [Rows.pair,V]) x y
    have mem := Ioo_subset_Ioo (dates i).1.le (dates j).2.le ht
    have gap := (r.giving t (Ioo_subset_Icc_self mem)).2.2
    refine ⟨t,ht,zero,fun _ => ?_⟩
    unfold coast at gap ⊢
    linarith only [gap,cost,sq_nonneg ‖removedInput (p.coast t) (V (-1)) (V 0)‖]
  obtain ⟨t,ht,zero,cost⟩ := cross
  have inT := Ioo_subset_Ioo (dates i).1.le (dates j).2.le ht
  have wind := p.wind inT.1.le
  obtain ⟨l,u,gap⟩ := r.giving t (Ioo_subset_Icc_self inT)
  have g := r.growing t ⟨inT.1,inT.2.le⟩
  refine ⟨t,ht,?_,g,l,gap,zero,?_,cost⟩
  · intro e
    simp [gain,rowWork,e] at g
  · rw [HasDonor,wind.only_left (l.trans (by norm_num)) (le_trans (by norm_num) u.le),
      ← wind.left,show effect _ _ _ _ = 0 from zero]
    exact lt_irrefl _

/-- Freeze the spectrum and growth interval first. Name how early
the observations must be and how little any coefficient may move.
The dates precede the choice of the list of answers. -/
theorem common_dates (n : ℕ) :
    ∃ (ref : Profile) (T : ℝ), ref.width ≤ 2+n ∧ 0 < T ∧
      (∀ t, 0 ≤ t → (ref.coast t).val (V 0) = ((core 1).coast t).val (V 0)) ∧
      ∀ η δ : ℝ, 0 < η → 0 < δ →
      ∃ d : Fin n → ℝ, StrictMono d ∧ (∀ i, d i ∈ Ioo 0 (min δ T)) ∧
      ∀ b : Fin n → Bool, ∃ p, p.Agrees 1 ∧ ref.Close p η ∧ Record ref p T d b ∧
        ∀ i, p.HasDonor (d i) ↔ b i = true := by
  obtain ⟨ref,width,h,film⟩ := prepare (show 2 ≤ 2+n by omega)
  obtain ⟨T,pos,_,one,work,grow⟩ := initial_window h.core one_pos
  refine ⟨ref,T,width,pos,film,?_⟩
  intro η δ near short
  obtain ⟨d,strict,dates,fit⟩ := h.dates le_rfl pos one near short grow work
  refine ⟨d,strict,dates,?_⟩
  intro b
  obtain ⟨p,hp,c,r⟩ := fit b
  have inT (i) : d i ∈ Ioo 0 T :=
    ⟨(dates i).1,(dates i).2.trans_le (min_le_right ..)⟩
  exact ⟨p,hp.core,c,r,fun i => (r.answer inT i).1⟩

end
end APulso.Interference.Cosine.Profile
