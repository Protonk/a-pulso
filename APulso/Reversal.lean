import APulso.CarryZero
import APulso.TransportLoop
import APulso.EraseMeeting

/-! The feedback that merges opposite unedited shears cannot do so
on this transverse experiment. At the common amplitude zero the
receiving row both records the past and forces the subsequent reversal. -/

namespace APulso.Feedback
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Nine Set Filter
open scoped Topology
noncomputable section

variable {s H M ε c d B : ℝ} {u v : ℝ → State}

/-- A single attained kicked path with no joint zero has a unique past
under this law, even among competing paths with arbitrary initial data.
Agreement at any date also forces agreement at later dates. -/
theorem Evolves.determined (hu : Evolves u s H)
    (jump : u s = addKick (Wave.cosine xMode c) (kick ε)) (ne : ε ≠ 0)
    (seen : ∀ x ∈ Ioc s H, amplitude (u x) = 0 → test (u x) ≠ 0)
    (hv : Evolves v s H) {t : ℝ} (ht : t ∈ Icc s H) (eq : u t = v t) :
    EqOn u v (Icc s H) := by
  apply hu.unique hv
  by_contra apart
  obtain ⟨x,hx,_,zero,silent⟩ := Evolves.merger_requires_silence
    (Arc.restrict hu le_rfl ht.2) (Arc.restrict hv le_rfl ht.2) ht.1 apart eq jump ne
  exact seen x ⟨hx.1,hx.2.trans ht.2⟩ zero silent

theorem Evolves.below_carrier (hu : Evolves u s H)
    (jump : u s = addKick (Wave.cosine xMode c) (kick ε))
    {t : ℝ} (ht : t ∈ Icc s H) (hit : test (u t) ≠ 0) :
    observable (u t) < observable (carrier ε s t) := by
  have gap := vertical_replay (a := fun _ => c)
    (g := fun x => controller (amplitude (u x))) hu jump t ht
  apply observable_lt_of_planar (by rw [kick_G]; exact Real.exp_pos _)
    (kick_plane _) (kick_flat _) gap
  intro eq
  exact hit (by rw [eq,test_kick])

/-- Information available on the two *attained* experiments. -/
structure Reversal (s M H ε : ℝ) (u v : ℝ → State) : Prop where
  nonzero : ε ≠ 0
  plus : Evolves u s H
  minus : Evolves v s H
  left : u s = addKick (ux (branch M) s) (kick ε)
  right : v s = addKick (ux (-branch M) s) (kick ε)
  signal : ∀ t ∈ Ioc s H, 0 < test (u t) / ε ∧ test (v t) / ε < 0
  crossing : ∃ τ ∈ Ioo s M, ZeroCrossing u v s H τ
  readings : ∀ t ∈ Icc s H, arcWeight u s t = arcWeight v s t ∧
    observable (u t) = observable (v t) ∧ 0 < observable (u t)

/-- At the common amplitude zero the fields persist, and the signed
vertical excess still strictly lowers both fresh readings. -/
theorem Reversal.visible (h : Reversal s M H ε u v) (t : ℝ) (ht : t ∈ Ioc s H) :
    u t ≠ v t ∧ observable (u t) < observable (carrier ε s t) ∧
    observable (v t) < observable (carrier ε s t) := by
  obtain ⟨pos,neg⟩ := h.signal t ht
  have time : t ∈ Icc s H := ⟨ht.1.le,ht.2⟩
  have low := h.plus.below_carrier h.left time (div_ne_zero_iff.mp pos.ne').1
  refine ⟨?_,low,lt_of_eq_of_lt (h.readings t time).2.1.symm low⟩
  exact fun eq => pos.not_ge (by rw [eq]; exact neg.le)

/-- Each terminal velocity identifies its regular trajectory under
the live law. The competitor need not come from a shear. -/
theorem Reversal.recovers (h : Reversal s M H ε u v) {w : ℝ → State} (hw : Evolves w s H)
    (t : ℝ) (ht : t ∈ Icc s H) :
    (u t = w t → EqOn u w (Icc s H)) ∧ (v t = w t → EqOn v w (Icc s H)) :=
  ⟨h.plus.determined h.left h.nonzero
    (fun x hx _ => (div_ne_zero_iff.mp (h.signal x hx).1.ne').1) hw ht,
   h.minus.determined h.right h.nonzero
    (fun x hx _ => (div_ne_zero_iff.mp (h.signal x hx).2.ne).1) hw ht⟩

/-- Explicit hypotheses for constructing the two trials. No solution
of the coupled equations is assumed. -/
theorem reversal_of_reserve (hs : 0 ≤ s) (sm : s < M) (mh : M ≤ H) (ne : ε ≠ 0)
    (hr : Reserve (branch M s) s H ε d B)
    (small : |2*ε| * (H-s) < Real.exp (2*(s-H))/2) :
    ∃ u v, Reversal s M H ε u v := by
  have hr' : Reserve ((-branch M) s) s H ε d B :=
    ⟨hr.radius,by simpa only [Pi.neg_apply,abs_neg] using hr.size,hr.short,hr.fits,hr.price⟩
  have st := sm.trans_le mh
  obtain ⟨u,hu,ju,pos⟩ := hr.evolve hs st.le ne
  obtain ⟨v,hv,jv,_⟩ := hr'.evolve hs st.le ne
  refine ⟨u,v,ne,hu,hv,ju,jv,carry_sign sm st ne small u v hu hv ju jv,
    carry_zero sm mh ne small hu hv ju jv,?_⟩
  intro t ht
  obtain ⟨weight,reading⟩ := carry_symmetry (a := branch M) hu hv ju jv t ht
  exact ⟨weight,reading,pos t ht⟩

/-- A kick of either sign and sufficiently small nonzero magnitude
turns extinction into reversal through any prescribed finite horizon. -/
theorem reversal (hs : 0 ≤ s) (sm : s < M) (mh : M ≤ H) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), ∃ u v, Reversal s M H ε u v := by
  have cont : Continuous (fun ε : ℝ => |2*ε| * (H-s)) := by fun_prop
  have small : ∀ᶠ ε in 𝓝[≠] (0:ℝ), |2*ε| * (H-s) < Real.exp (2*(s-H))/2 :=
    (cont.continuousWithinAt (x := 0)).tendsto.eventually_lt_const (by simp; positivity)
  filter_upwards [small_reserve (branch M s) s H zero_lt_one, self_mem_nhdsWithin, small]
    with ε hr ne short using reversal_of_reserve hs sm mh ne hr short

end
end APulso.Feedback
