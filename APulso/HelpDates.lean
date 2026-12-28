import APulso.HelpTurn

/-! The dates, the recipient's whole coast and all initial magnitudes
can be fixed before asking for any finite list of strict signs. -/

namespace APulso.Interference.Cosine.Profile
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open APulso.Brocot Set Filter Topology
noncomputable section

variable {ref p : Profile} {T : ℝ} {m n : ℕ}

/-- Add an earlier date, common to all the choices already made and
both choices of the new sign. -/
theorem Ready.dates {η δ : ℝ} (h : ref.Ready (m+n)) (hm : 2 ≤ m) (pos : 0 < T) (hT : T ≤ 1)
    (near : 0 < η) (short : 0 < δ)
    (grow : ∀ t ∈ Ioc 0 T, 0 < gain (ref.coast t) (V 0)) (work : ref.Opposite T) :
    ∃ d : Fin n → ℝ, StrictMono d ∧ (∀ i, d i ∈ Ioo 0 (min δ T)) ∧
      ∀ b : Fin n → Bool, ∃ p, p.Ready m ∧ ref.Close p η ∧ Record ref p T d b := by
  induction n generalizing m with
  | zero =>
    exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
      fun _ => ⟨ref,h,by intro j; simpa using near,fun _ _ => rfl,fun _ => rfl,grow,work,fun i => i.elim0⟩⟩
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
    ∃ T : ℝ, 0 < T ∧ T < ε ∧ T ≤ 1 ∧ p.Opposite T ∧
      ∀ t ∈ Ioc 0 T, 0 < gain (p.coast t) (V 0) := by
  obtain ⟨δ,pos,good⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.opening one_pos)
  obtain ⟨T,ht,lt⟩ := exists_between (show 0 < min δ (min ε 1) from lt_min pos (lt_min he one_pos))
  rw [lt_min_iff,lt_min_iff] at lt
  have inRange (t : ℝ) (hx : t ∈ Ioc 0 T) := good (show t ∈ Ioo 0 δ from
    ⟨hx.1,hx.2.trans_lt lt.1⟩)
  refine ⟨T,ht,lt.2.1,lt.2.2.le,?_,fun t hh => (inRange t hh).1⟩
  intro t hx
  rcases hx.1.eq_or_lt with e|pos
  · subst t
    rw [coast,PeriodicIVP.flow.initial,h.work.1,h.work.2]
    norm_num
  exact ⟨(inRange t ⟨pos,hx.2⟩).2.1,(inRange t ⟨pos,hx.2⟩).2.2.1⟩

theorem Record.answer {d : Fin n → ℝ} {b : Fin n → Bool}
    (r : Record ref p T d b) (dates : ∀ i, d i ∈ Ioo 0 T) (i : Fin n) :
    let u := p.coast (d i)
    (p.HasDonor (d i) ↔ b i = true) ∧
      (if b i then 0 < effect u (V (-1)) u.val (V 0)
        else effect u (V (-1)) u.val (V 0) < 0) := by
  obtain ⟨lt,gt⟩ := r.giving _ (Ioo_subset_Icc_self (dates i))
  have wind := p.wind (dates i).1.le
  change (p.HasDonor _ ↔ _) ∧ _
  simp only [HasDonor,wind.only_left lt gt.le,wind.left]
  have h := r.seen i
  unfold Sees at h
  cases e : b i <;> simp [e] at h ⊢
  · exact ⟨h.le,h⟩
  · exact h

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
