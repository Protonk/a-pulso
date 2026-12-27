import APulso.ReturnLimit

/-! A single switch at a prescribed physical time. Permit a jump of
the force there while keeping the velocity continuous. The product of
the two suffix discounts pays for one kick across both pieces. -/

namespace APulso
open Toromi Toromi.Sobolev Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter
open scoped Topology
noncomputable section

variable {s H J : ℝ} {u g k : ℝ → State} {f f' : ℝ → Coeffs}

/-- Arc equations read the force only on the half-open interval. -/
theorem Arc.changeForce (hu : Arc u f s H) (eq : EqOn f f' (Ico s H)) : Arc u f' s H := by
  refine ⟨hu.regular, fun t ht i => ?_⟩
  rw [← eq ht]
  exact hu.equation t ht i

/-- A quiet interval of a forced arc is an attained part of the actual
unforced flow, with elapsed time measured from the interval's start. -/
theorem Arc.identify_coast (hu : Arc u f s H) (st : s ≤ H)
    (off : ∀ x ∈ Ico s H, f x = 0) :
    H - s ∈ (flowPrefix (u s)).attained ∧ PeriodicIVP.flow.value (u s) (H - s) = u H := by
  have unforced : Arc u (fun _ => 0) s H := hu.changeForce (fun _ hx => off _ hx)
  have h := unforced.shift
  have arc : ForcedOn (fun x => u (s+x)) (fun _ _ => 0) (fun _ => 0) (H - s) :=
    ⟨h.regular,continuousOn_const,fun _ _ => le_rfl,h.equation,fun _ _ _ => by simp [negativeRow]⟩
  have e := arc.identify (sub_nonneg.mpr st)
  simpa using And.intro e.1 e.2.1

/-- Replay across a force change. At the switch the derivative comes
from the new piece, so the two force values need not match. -/
theorem Arc.nearby_split (hu : Arc u f s J) (hs : 0 ≤ s) (st : s ≤ H) (hj : H ≤ J)
    (left : EqOn f (fun t => (g t).val) (Ico s H))
    (right : EqOn f (fun t => (k t).val) (Ico H J))
    (cg : ContinuousOn (fun x => hilbert5 (g x)) (Icc 0 H))
    (ck : ContinuousOn (fun x => hilbert5 (k x)) (Icc 0 J))
    (a : State) (small : 3 * minusOne (a.val - (u s).val) < arcWeight u s J) :
    ∃ v : ℝ → State, v s = a ∧ Arc v f s J := by
  have pre := (hu.restrict le_rfl hj).changeForce left
  have post := (hu.restrict st le_rfl).changeForce right
  have price := small.trans_le (hu.weight_prefix ⟨st,hj⟩)
  obtain ⟨v,jump,hv⟩ := pre.nearby cg ⟨hs,st⟩ a price
  rw [← jump] at price small
  have bound := pre.compare hv st price
  have next : 3 * minusOne ((v H).val - (u H).val) < arcWeight u H J := by
    apply lt_of_mul_lt_mul_left _ (arcWeight_pos u s H).le
    rw [hu.weight_mul le_rfl st hj le_rfl, mul_left_comm, ← mul_assoc]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans_lt (bound.trans_lt small)
  obtain ⟨w,meet,hw⟩ := post.nearby ck ⟨hs.trans st,hj⟩ _ next
  obtain ⟨z,start,hz⟩ := (hv.changeForce left.symm).glue (hw.changeForce right.symm)
    st hj meet.symm
  exact ⟨z,start.trans jump,hz⟩

namespace Nine

/-- Continue the original vertical mode by its own heat decay. -/
def afterOff (a : ℝ → ℝ) (H t : ℝ) := if t ≤ H then a t else speed (a H) H t

/-- Cut the original force at H, including its value at H. -/
def switchOff (g : ℝ → ℝ) (H t : ℝ) := if t < H then g t else 0

variable {a a' : ℝ → ℝ}

theorem afterOff_left (a : ℝ → ℝ) {t : ℝ} (ht : t ≤ H) : afterOff a H t = a t :=
  if_pos ht

theorem afterOff_right (a : ℝ → ℝ) {t : ℝ} (ht : H ≤ t) :
    afterOff a H t = speed (a H) H t := by
  rcases ht.eq_or_lt with rfl|lt
  · simp [afterOff,speed]
  exact if_neg lt.not_ge

theorem continuous_afterOff (ca : Continuous a) (H : ℝ) : Continuous (afterOff a H) := by
  unfold afterOff
  apply continuous_if_le continuous_id continuous_const ca.continuousOn
    (show Continuous (speed (a H) H) by unfold speed; fun_prop).continuousOn
  intro x hx
  change x = H at hx
  simp [hx,speed]

theorem afterOff_arc (da : ∀ t, HasDerivAt a (a' t) t) (st : s ≤ H) (hj : H ≤ J) :
    Arc (ux (afterOff a H)) (fun x => (ux (switchOff (a'+a) H) x).val) s J := by
  have pre := x_arc _ _ da s H
  have d (t : ℝ) : HasDerivAt (speed (a H) H) ((-speed (a H) H) t) t := by
    unfold speed
    simpa using (((hasDerivAt_id' t).sub_const H).neg.exp.const_mul (a H))
  have post := x_arc _ _ d H J
  constructor
  · rw [← Icc_union_Icc_eq_Icc st hj]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · exact pre.regular.congr (fun t ht => by simp only [ux, afterOff_left a ht.2])
    · exact post.regular.congr (fun t ht => by simp only [ux, afterOff_right a ht.1])
  intro t ht i
  by_cases h : t < H
  · simp only [ux, afterOff_left a h.le, switchOff, if_pos h]
    apply (pre.equation t ⟨ht.1,h⟩ i).congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with x hx
    simp only [ux, afterOff_left a (le_of_lt hx)]
  · have h' := le_of_not_gt h
    have eq := post.equation t ⟨h',ht.2⟩ i
    simp only [ux, Pi.add_apply, Pi.neg_apply, neg_add_cancel] at eq
    simp only [ux, afterOff_right a h', switchOff, if_neg h]
    apply eq.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [afterOff_right a (h'.trans hx)]

/-- A single family of actual replays suffices for every read time
through the chosen later horizon J. -/
theorem small_afterOff (da : ∀ t, HasDerivAt a (a' t) t) (ca' : Continuous a')
    (hs : 0 ≤ s) (st : s ≤ H) (hj : H ≤ J) :
    ∃ v : ℝ → ℝ → State, ∀ᶠ ε in 𝓝[≠] (0:ℝ),
      Transverse (afterOff a H) (switchOff (a'+a) H) s J ε (v ε) := by
  have hu := afterOff_arc da st hj
  have ex (ε : ℝ) : ∃ u, 3 * |ε| < arcWeight (ux (afterOff a H)) s J →
      Transverse (afterOff a H) (switchOff (a'+a) H) s J ε u := by
    by_cases price : 3 * |ε| < arcWeight (ux (afterOff a H)) s J
    · obtain ⟨u,jump,arc⟩ := hu.nearby_split hs st hj
        (g := ux (a'+a)) (k := ux 0)
        (fun t ht => by simp only [ux, switchOff, if_pos ht.2])
        (fun t ht => by simp only [ux, switchOff, if_neg ht.1.not_gt, Pi.zero_apply])
        (x_force a a' da ca').continuousOn (by unfold ux; simp only [Pi.zero_apply]; fun_prop)
        (addKick (ux (afterOff a H) s) (kick ε))
        (by simpa only [addKick,add_sub_cancel_left,kick_size] using price)
      exact ⟨u,fun _ => ⟨arc,jump⟩⟩
    exact ⟨ux a,fun h => (price h).elim⟩
  choose v hv using ex
  exact ⟨v,(small_discount _ _ _).mono hv⟩

variable {v : ℝ → State} {ε : ℝ}

theorem Transverse.beforeOff
    (hv : Transverse (afterOff a H) (switchOff (a'+a) H) s J ε v)
    (st : s ≤ H) (hj : H ≤ J) : Transverse a (a'+a) s H ε v :=
  ⟨(hv.path.restrict le_rfl hj).changeForce
    (fun t ht => by simp only [ux, switchOff, if_pos ht.2]),
    by simpa only [ux, afterOff_left a st] using hv.jump⟩

theorem Transverse.unforced {g : ℝ → ℝ}
    (hv : Transverse a (switchOff g H) s J ε v) (st : s ≤ H) :
    Arc v 0 H J := by
  apply (hv.path.restrict st le_rfl).changeForce
  intro t ht
  exact (rest (a := switchOff g H) (t := t) (if_neg ht.1.not_gt)).1

end Nine
end
end APulso
