import APulso.HalfLife
import APulso.VerticalReading

/-! Attach a free continuation to a regular forced path. At the
switch the force has reached zero and the right derivative is
provided by the unforced solution. -/

namespace APulso.Slice
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter
noncomputable section

/-- The continuation uses elapsed time measured from T. -/
def release (T : ℝ) (u v : ℝ → State) (t : ℝ) : State :=
  if t < T then u t else v (t-T)

variable {u v g : ℝ → State} {T t H : ℝ}

theorem release_left (meet : u T = v 0) (ht : t ≤ T) : release T u v t = u t := by
  rcases ht.eq_or_lt with rfl | h
  · simp [release,meet]
  · exact if_pos h

theorem release_right (u v : ℝ → State) (ht : T ≤ t) :
    release T u v t = v (t-T) := if_neg ht.not_gt

theorem attach {f : ℝ → State} (hu : Arc u (fun t => (g t).val) 0 T)
    (hv : Arc v (fun t => (f t).val) 0 (H-T))
    (meet : u T = v 0) (start : 0 ≤ T) (finish : T ≤ H) :
    Arc (release T u v) (fun t => (release T g f t).val) 0 H := by
  constructor
  · have shift : MapsTo (fun t => t-T) (Icc T H) (Icc 0 (H-T)) :=
      fun _ ht => ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 T⟩
    rw [← Icc_union_Icc_eq_Icc start finish]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · exact hu.regular.congr fun _ ht => congrArg hilbert3 (release_left meet ht.2)
    · exact (hv.regular.comp (by fun_prop) shift).congr fun _ ht =>
        congrArg hilbert3 (release_right _ _ ht.1)
  intro t ht k
  by_cases h : t < T
  · rw [release_left meet h.le, show release T g f t = g t from if_pos h]
    apply (hu.equation t ⟨ht.1,h⟩ k).congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs
    rw [release_left meet (le_of_lt hs)]
  · have tt := le_of_not_gt h
    rw [release_right u v tt, release_right g _ tt]
    have d := hv.equation (t-T) ⟨sub_nonneg.mpr tt, sub_lt_sub_right ht.2 T⟩ k
    have clock : HasDerivWithinAt (fun s => s-T) 1 (Ici t) t :=
      ((hasDerivAt_id' t).sub_const T).hasDerivWithinAt
    have shifted := d.scomp t clock (fun s hs => sub_le_sub_right hs T)
    rw [one_smul] at shifted
    apply shifted.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [release_right u v (tt.trans hs)]
    rfl

/-- The given force reaches zero at the switch. A positive fresh
reading there yields one continuous force and one regular path
through every later clock. -/
theorem release_arc (hu : Arc u (fun t => (g t).val) 0 T) (off : g T = Modes.still)
    (cg : ContinuousOn (fun t => hilbert5 (g t)) (Icc 0 T)) (pos : 0 < T)
    (live : 0 < observable (u T)) :
    let v := PeriodicIVP.flow.value (u T)
    let f := release T g (fun _ => Modes.still)
    ContinuousOn (fun t => hilbert5 (f t)) (Ici 0) ∧
      ∀ H, T ≤ H → Arc (release T u v) (fun t => (f t).val) 0 H := by
  intro v f
  constructor
  · rw [← Icc_union_Ici_eq_Ici pos.le]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Ici
    · exact cg.congr fun _ ht =>
        congrArg hilbert5 (release_left (v := fun _ => Modes.still) off ht.2)
    · exact (continuousOn_const (c := hilbert5 Modes.still)).congr fun _ ht =>
        congrArg hilbert5 (release_right _ _ ht)
  intro H hH
  have attained : H-T ∈ (flowPrefix (u T)).attained :=
    ⟨sub_nonneg.mpr hH, by simp [before, global_of_pos _ live]⟩
  exact attach (f := fun _ => Modes.still) hu (by
    simp only [Modes.still_val]
    exact Arc.of_coast attained) (PeriodicIVP.flow.initial _).symm pos.le hH

end
end APulso.Slice
