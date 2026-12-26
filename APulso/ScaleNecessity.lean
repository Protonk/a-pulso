import APulso.ExactDates
import APulso.ScaleBounds
import APulso.ReleaseEnergy

/-! When one positive scale works for every target on a family of
schedules, the dates cannot escape to infinity. A bound on initial
energy also separates them from release and from one another. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Set Filter Real
noncomputable section

variable {m : ℕ} {B c K r : ℝ} {D : Set (Fin m → ℝ)}

private theorem change_bound {x : State} {s t : ℝ} (live : SlowMode.Global x)
    (bound : energy x ≤ K) (hs : 0 ≤ s) (st : s ≤ t) :
    |sineMode.center x t - sineMode.center x s| ≤ K * (t-s) := by
  have cap : SlowMode.radius x s ≤ K :=
    (SlowMode.radius_bound (live s hs)).trans
      ((mul_le_of_le_one_left (energy_nn x)
        (exp_le_one_iff.mpr (neg_nonpos.mpr hs))).trans bound)
  exact (sineMode.center_step (live t (hs.trans st)) hs st).trans
    ((mul_le_mul_of_nonneg_left (show 1 - exp (s-t) ≤ t-s by
      linarith only [add_one_le_exp (s-t)]) (SlowMode.radius_nn x s)).trans
      (mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr st)))

/-- The constant target tests the distance from both ends of the coast.
Opposite targets test the spacing of any two dates. All three bounds
pass to limits without requiring the fitted releases to converge. -/
theorem schedule_margins (budget : 0 < B) (hc : 0 < c)
    (ord : ∀ d ∈ D, StrictMono d) (pos : ∀ d ∈ D, ∀ i, 0 < d i)
    (fit : ∀ d ∈ D, ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ 1) →
      ∃ x : State, FixedRecord B c d y x ∧ energy x ≤ K) :
    ∃ T : ℝ, ∀ d ∈ closure D, (∀ i, c ≤ K * d i ∧ d i ≤ T) ∧
      ∀ i j, i < j → 2*c ≤ K * (d j - d i) := by
  obtain ⟨T,late⟩ := eventually_atTop.mp (SlowMode.uniform_late_zero budget.le hc)
  refine ⟨T,fun d hd => ⟨fun i => ?_,fun i j ij => ?_⟩⟩
  · have closed : IsClosed {e : Fin m → ℝ | c ≤ K * e i ∧ e i ≤ T} :=
      (isClosed_le continuous_const (continuous_const.mul (continuous_apply i))).inter
        (isClosed_le (continuous_apply i) continuous_const)
    refine closure_minimal ?_ closed hd
    intro e he
    obtain ⟨x,w,cap⟩ := fit e he (fun _ => 1) (by simp)
    have val : sineMode.center x (e i) = c := by simpa using w.values i
    constructor
    · have h := change_bound (SlowMode.global_of_floor w.floor.le) cap le_rfl (pos e he i).le
      have start : sineMode.center x 0 = 0 := by simp [SlowMode.center,w.start]
      rwa [val,start,sub_zero,abs_of_pos hc,sub_zero] at h
    by_contra! bad
    have h := late (e i) bad.le x sineMode w.floor.le w.zero
    rw [val,abs_of_pos hc] at h
    exact lt_irrefl _ h
  have closed : IsClosed {e : Fin m → ℝ | 2*c ≤ K * (e j - e i)} :=
    isClosed_le continuous_const (continuous_const.mul ((continuous_apply j).sub (continuous_apply i)))
  refine closure_minimal ?_ closed hd
  intro e he
  obtain ⟨x,w,cap⟩ := fit e he (fun k => if k = i then -1 else 1)
    (by intro k; split <;> simp)
  have h := change_bound (SlowMode.global_of_floor w.floor.le) cap (pos e he i).le (ord e he ij).le
  have first : sineMode.center x (e i) = -c := by simpa using w.values i
  have second : sineMode.center x (e j) = c := by simpa [ij.ne'] using w.values j
  rw [first,second,sub_neg_eq_add,← two_mul,abs_of_pos (by positivity : 0 < 2*c)] at h
  exact h

private theorem compact_of_margins (hc : 0 < c) (kn : 0 ≤ K)
    (margins : ∃ T : ℝ, ∀ d ∈ closure D, (∀ i, c ≤ K * d i ∧ d i ≤ T) ∧
      ∀ i j, i < j → 2*c ≤ K * (d j - d i)) :
    IsCompact (closure D) ∧ ∀ d ∈ closure D, StrictMono d ∧ ∀ i, 0 < d i := by
  obtain ⟨T,h⟩ := margins
  have pos (d) (hd : d ∈ closure D) (i) : 0 < d i :=
    pos_of_mul_pos_right (hc.trans_le ((h d hd).1 i).1) kn
  constructor
  · apply (isCompact_Icc (a := fun _ : Fin m => (0:ℝ)) (b := fun _ => T)).of_isClosed_subset
      isClosed_closure
    exact fun d hd => ⟨fun i => (pos d hd i).le,fun i => ((h d hd).1 i).2⟩
  intro d hd
  refine ⟨fun i j ij => sub_pos.mp ?_,pos d hd⟩
  exact pos_of_mul_pos_right ((show 0 < 2*c by positivity).trans_le ((h d hd).2 i j ij)) kn

/-- For the first m+1 odd sine inputs, one common scale on a family
of schedules forces compact closure inside the strictly ordered,
positive schedules. No smallness assumption on the wind is needed. -/
theorem scale_necessary (budget : 0 < B) (hc : 0 < c)
    (ord : ∀ d ∈ D, StrictMono d) (pos : ∀ d ∈ D, ∀ i, 0 < d i)
    (fit : ∀ d ∈ D, ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ 1) →
      ∃ b : Fin (m+1) → ℝ, FixedRecord B c d y (release r b)) :
    IsCompact (closure D) ∧ ∀ d ∈ closure D, StrictMono d ∧ ∀ i, 0 < d i := by
  let K := (1+(2*((m+1:ℕ):ℝ)+1)^2) * B^2
  apply compact_of_margins hc (show 0 ≤ K by unfold K; positivity)
  apply schedule_margins budget hc ord pos
  intro d hd y hy
  obtain ⟨b,w⟩ := fit d hd y hy
  exact ⟨release r b,w,release_energy w.price⟩

end
end APulso.Slice.Late
