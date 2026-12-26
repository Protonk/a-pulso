import APulso.CoastOrders
import APulso.OneClock

/-! Distinguish a whole small-amplitude experiment from a reading at a
single kick. Equality at accumulating nonzero amplitudes is sufficient,
and each clock may have its own set of amplitudes. -/

namespace APulso.Nine
open Toromi.SuccessorProcedure Set Filter
open scoped Topology
noncomputable section

variable {s H J : ℝ} {a a' b b' : ℝ → ℝ} {u v : ℝ → ℝ → State}

/-- An observation window of any positive length recovers the earlier
profile. The input to the two experiments can keep changing on the window. -/
theorem later_record (ca : Continuous a) (cb : Continuous b) (st : s < H) (hj : H < J)
    (hu : ∀ᶠ ε in 𝓝[≠] (0:ℝ), RowSystem (change (u ε) a ε) a ε s J)
    (hv : ∀ᶠ ε in 𝓝[≠] (0:ℝ), RowSystem (change (v ε) b ε) b ε s J)
    (quiet : ∀ t ∈ Icc H J, ∃ᶠ ε in 𝓝[≠] (0:ℝ), test (u ε t) = test (v ε t)) :
    EqOn a b (Icc s H) := by
  have eq : EqOn (a-b) 0 (Icc s H) := by
    apply profile_of_later_orders (ca.sub cb) st hj
    intro n t ht
    exact (one_clock_iff (u := u) (v := v) ca cb (st.le.trans ht.1)
      (hu.mono (fun _ h => h.restrict ht.2))
      (hv.mono (fun _ h => h.restrict ht.2))).mp (quiet t ht) n
  intro t ht
  exact sub_eq_zero.mp (eq ht)

/-- The same background and kick time are used for the whole family.
All replays are required only on a punctured neighborhood of zero. -/
def OffFamily (a a' : ℝ → ℝ) (s H J : ℝ) (v : ℝ → ℝ → State) :=
  ∀ᶠ ε in 𝓝[≠] (0:ℝ), Transverse (afterOff a H) (switchOff (a'+a) H) s J ε (v ε)

theorem OffFamily.rows (hu : OffFamily a a' s H J u)
    (da : ∀ t, HasDerivAt a (a' t) t) (st : s ≤ H) (hj : H ≤ J) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), RowSystem (change (u ε) (afterOff a H) ε) (afterOff a H) ε s J := by
  filter_upwards [hu,small_feedback s J] with ε h he
  exact change_system (afterOff_arc da st hj) h.path h.jump he.1

/-- For a fixed pair of distinct histories the full set of clocks
where all arbitrarily small probes can agree is finite. -/
theorem finite_coast_exceptions
    (da : ∀ t, HasDerivAt a (a' t) t) (db : ∀ t, HasDerivAt b (b' t) t)
    (st : s < H) (hj : H ≤ J) (hu : OffFamily a a' s H J u) (hv : OffFamily b b' s H J v)
    (different : ¬ EqOn a b (Icc s H)) :
    {t | t ∈ Icc H J ∧ ∃ᶠ ε in 𝓝[≠] (0:ℝ), test (u ε t) = test (v ε t)}.Finite := by
  have ca := continuous_iff_continuousAt.mpr fun t => (da t).continuousAt
  have cb := continuous_iff_continuousAt.mpr fun t => (db t).continuousAt
  obtain ⟨j,hj'⟩ := separating_order ca cb st different
  apply hj'.subset
  rintro t ⟨ht,freq⟩
  refine ⟨ht.1,?_⟩
  exact (one_clock_iff (u := u) (v := v) (continuous_afterOff ca H) (continuous_afterOff cb H)
    (st.le.trans ht.1) ((hu.rows da st.le hj).mono (fun _ h => h.restrict ht.2))
    ((hv.rows db st.le hj).mono (fun _ h => h.restrict ht.2))).mp freq j

/-- Every sufficiently short positive delay works. The neighborhood of
kick amplitudes is chosen *after* fixing the delay. -/
theorem immediately_after_off
    (da : ∀ t, HasDerivAt a (a' t) t) (db : ∀ t, HasDerivAt b (b' t) t)
    (st : s < H) (hj : H < J) (hu : OffFamily a a' s H J u) (hv : OffFamily b b' s H J v)
    (different : ¬ EqOn a b (Icc s H)) :
    ∀ᶠ t in 𝓝[>] H, ∀ᶠ ε in 𝓝[≠] (0:ℝ), test (u ε t) ≠ test (v ε t) := by
  have finite := finite_coast_exceptions da db st hj.le hu hv different
  have closed := (finite.inter_of_left (Ioi H)).isClosed
  have away := closed.isOpen_compl.mem_nhds (x := H) (fun h => lt_irrefl H h.2)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds away,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hj)] with t ht no lt
  exact not_frequently.mp fun eq => no ⟨⟨⟨le_of_lt ht,le_of_lt lt⟩,eq⟩,ht⟩

/-- If even a sequence of final velocities agrees, a common unforced
coast cannot separate the measured rows of those runs. -/
theorem terminal_state_separates
    (da : ∀ t, HasDerivAt a (a' t) t) (db : ∀ t, HasDerivAt b (b' t) t)
    (st : s < H) (hj : H < J) (hu : OffFamily a a' s H J u) (hv : OffFamily b b' s H J v)
    (different : ¬ EqOn a b (Icc s H)) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), u ε H ≠ v ε H := by
  have early : ∀ᶠ t in 𝓝[>] H, H < t ∧ t < J := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hj)]
      with t ht ht' using ⟨ht,ht'⟩
  obtain ⟨t,⟨h₁,h₂⟩,h₃⟩ := (early.and (immediately_after_off da db st hj hu hv different)).exists
  filter_upwards [hu,hv,h₃] with ε h k ne
  intro eq
  have same := (h.unforced st.le).unique (k.unforced st.le) eq
  exact ne (congrArg test (same (show t ∈ Icc H J from ⟨le_of_lt h₁,h₂.le⟩)))

/-- Histories may differ before the intervention. Agreement through
the experiment determines the velocity at the end of the replay. -/
theorem Transverse.same_terminal {ε : ℝ} {x y : ℝ → State}
    (hx : Transverse a (a'+a) s H ε x) (hy : Transverse b (b'+b) s H ε y)
    (da : ∀ t, HasDerivAt a (a' t) t) (db : ∀ t, HasDerivAt b (b' t) t)
    (st : s ≤ H) (same : EqOn a b (Icc s H)) : x H = y H := by
  have force : EqOn (fun t => (ux (a'+a) t).val)
      (fun t => (ux (b'+b) t).val) (Ico s H) := by
    intro t ht
    have right : a =ᶠ[nhdsWithin t (Ici t)] b := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with x hx hx'
      exact same ⟨ht.1.trans hx,le_of_lt hx'⟩
    have eq := ((db t).hasDerivWithinAt.congr_of_eventuallyEq right (same ⟨ht.1,ht.2.le⟩))
    have slope := (uniqueDiffWithinAt_Ici t).eq_deriv (Ici t) (da t).hasDerivWithinAt eq
    simp only [ux, Pi.add_apply,slope, same (show t ∈ Icc s H from ⟨ht.1,ht.2.le⟩)]
  apply (hx.path.changeForce force).unique hy.path _ (right_mem_Icc.mpr st)
  rw [hx.jump,hy.jump]
  simp only [ux, same (left_mem_Icc.mpr st)]

/-- One clock suffices when it reports the full terminal state as a
function of kick amplitude. No observation after H is required as input. -/
theorem terminal_state_iff
    (da : ∀ t, HasDerivAt a (a' t) t) (db : ∀ t, HasDerivAt b (b' t) t)
    (ca' : Continuous a') (cb' : Continuous b') (hs : 0 ≤ s) (st : s < H)
    (hu : ∀ᶠ ε in 𝓝[≠] (0:ℝ), Transverse a (a'+a) s H ε (u ε))
    (hv : ∀ᶠ ε in 𝓝[≠] (0:ℝ), Transverse b (b'+b) s H ε (v ε)) :
    (∃ᶠ ε in 𝓝[≠] (0:ℝ), u ε H = v ε H) ↔ EqOn a b (Icc s H) := by
  constructor
  · intro freq
    by_contra different
    obtain ⟨w,hw⟩ := small_afterOff da ca' hs st.le (lt_add_one H).le
    obtain ⟨z,hz⟩ := small_afterOff db cb' hs st.le (lt_add_one H).le
    have sep := terminal_state_separates da db st (lt_add_one H) hw hz different
    obtain ⟨ε,eq,x,y,r,q,ne⟩ := (freq.and_eventually
      (hu.and (hv.and (hw.and (hz.and sep))))).exists
    have left := r.beforeOff st.le (lt_add_one H).le
    have right := q.beforeOff st.le (lt_add_one H).le
    have wv := left.path.unique x.path (left.jump.trans x.jump.symm)
    have zu := right.path.unique y.path (right.jump.trans y.jump.symm)
    exact ne ((wv (right_mem_Icc.mpr st.le)).trans
      (eq.trans (zu (right_mem_Icc.mpr st.le)).symm))
  · intro same
    apply Eventually.frequently
    filter_upwards [hu,hv] with ε x y
    exact x.same_terminal y da db st.le same

end
end APulso.Nine
