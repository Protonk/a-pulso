import APulso.RowSilence

/-! For this pair of waves, keeping the entire signed test history
determines the original vertical amplitude on the replay interval. -/

namespace APulso.Nine
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Set Filter
noncomputable section

variable {a b a' : ℝ → ℝ} {z : ℤ → ℝ → ℂ} {u v : ℝ → State} {s H ε : ℝ}

private theorem right_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (zero : ∀ t ∈ Icc s H, f t = 0) {x : ℝ} (hx : x ∈ Ico s H) :
    HasDerivWithinAt f 0 (Ici x) x := by
  apply (hasDerivAt_const x (0:E)).hasDerivWithinAt.congr_of_eventuallyEq _
    (zero x ⟨hx.1,hx.2.le⟩)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx.2)]
    with t ht ht' using zero t ⟨hx.1.trans ht,le_of_lt ht'⟩

private theorem short_prefix (small : |ε| * (H-s) < 1) {t : ℝ} (ht : t ≤ H) :
    |ε| * (t-s) < 1 :=
  (mul_le_mul_of_nonneg_left (sub_le_sub_right ht s) (abs_nonneg ε)).trans_lt small

/-- If the driven rows vanish over an interval, the other rows vanish
at each clock, and their equation forces the source to vanish as well. -/
theorem RowSystem.source_zero (hz : RowSystem z a ε s H)
    (st : s < H) (small : |ε| * (H-s) < 1) (ca : Continuous a)
    (zero : ∀ i, i = 1 ∨ i = -1 → ∀ t ∈ Icc s H, z i t = 0) : EqOn a 0 (Icc s H) := by
  have all (i) (t) (ht : t ∈ Icc s H) : z i t = 0 :=
    (hz.restrict ht.2).undriven ht.1 (short_prefix small ht.2)
      (fun j hj x hx => zero j hj x ⟨hx.1,hx.2.trans ht.2⟩) i
  have eq : EqOn a 0 (Ico s H) := by
    intro x hx
    have val (i) := all i x ⟨hx.1,hx.2.le⟩
    have force := (uniqueDiffWithinAt_Ici x).eq_deriv (Ici x) (hz.law 1 x hx)
      (right_zero (all 1) hx)
    simpa [val,feed,input,direction,Complex.real_smul,Real.exp_ne_zero] using force
  rw [← closure_Ico st.ne]
  exact eq.closure ca continuous_const

/-- For two actual replays with the same kick, equality of the entire
scalar trace recovers the original amplitude, clock by clock. -/
theorem test_history_iff (hu : RowSystem (change u a ε) a ε s H)
    (hv : RowSystem (change v b ε) b ε s H) (ne : ε ≠ 0)
    (st : s < H) (small : |ε| * (H-s) < 1) (ca : Continuous a) (cb : Continuous b) :
    EqOn (fun x => test (u x)) (fun x => test (v x)) (Icc s H) ↔ EqOn a b (Icc s H) := by
  constructor
  · intro same
    have zero : EqOn (mix 1 (-1) a b) 0 (Icc s H) := by
      apply (hu.combine hv 1 (-1)).source_zero st small (by unfold mix; fun_prop)
      intro i hi t ht
      have U := driven_rows (hu.restrict ht.2) ne ht.1 (short_prefix small ht.2)
      have V := driven_rows (hv.restrict ht.2) ne ht.1 (short_prefix small ht.2)
      have eq : test (u t) = test (v t) := same ht
      rcases hi with rfl|rfl <;> simp [change,x_row,U.1,U.2,V.1,V.2,eq]
    intro t ht
    simpa [mix,← sub_eq_add_neg, sub_eq_zero] using zero ht
  · intro same
    have h : RowSystem (change u a ε) b ε s H := by
      refine ⟨hu.cont,hu.bounded,hu.init,?_⟩
      intro i x hx
      simpa only [input,same (show x ∈ Icc s H from ⟨hx.1,hx.2.le⟩)] using hu.law i x hx
    intro t ht
    have eq := (h.restrict ht.2).unique (hv.restrict ht.2) ht.1 (short_prefix small ht.2) 1
    have U := driven_rows (hu.restrict ht.2) ne ht.1 (short_prefix small ht.2)
    have V := driven_rows (hv.restrict ht.2) ne ht.1 (short_prefix small ht.2)
    have nz : (ε:ℂ) ≠ 0 := by exact_mod_cast ne
    simpa [change,x_row,U.1,V.1,div_left_inj' nz] using eq

/-- A silent history rules out any interaction at all on the interval.
The common horizontal kick still follows its own heat decay. -/
theorem quiet_iff_carrier (da : ∀ t, HasDerivAt a (a' t) t)
    (hu : Arc u (fun t => (ux (a'+a) t).val) s H)
    (jump : u s = addKick (ux a s) (kick ε)) (ne : ε ≠ 0)
    (st : s < H) (small : |ε| * (H-s) < 1) :
    (∀ t ∈ Icc s H, test (u t) = 0) ↔ EqOn u (carrier ε s) (Icc s H) := by
  constructor
  · intro quiet
    have sys := change_system (x_arc a a' da s H) hu jump ne
    have ca := continuous_iff_continuousAt.mpr fun t => (da t).continuousAt
    have zero : EqOn a 0 (Icc s H) := by
      apply sys.source_zero st small ca
      intro i _ t ht
      exact quiet_zero (sys.restrict ht.2) ne ht.1 (short_prefix small ht.2)
        (fun x hx => quiet x ⟨hx.1,hx.2.trans ht.2⟩) i
    have free : Arc u (fun _ => 0) s H := by
      refine ⟨hu.regular,?_⟩
      intro t ht k
      have dz : a' t = 0 := (uniqueDiffWithinAt_Ici t).eq_deriv (Ici t)
        (da t).hasDerivWithinAt (right_zero (fun _ h => zero h) ht)
      have g : (a'+a) t = 0 := by rw [Pi.add_apply,dz,zero_add]; exact zero ⟨ht.1,ht.2.le⟩
      simpa only [ux,g,Wave.cosine_scaled xMode 0,zero_smul] using hu.equation t ht k
    apply free.unique (carrier_arc ε s H)
    rw [jump,carrier_start]
    apply Subtype.ext
    have start : a s = 0 := zero (left_mem_Icc.mpr st.le)
    simp only [addKick,ux,start,Wave.cosine_scaled xMode 0,zero_smul,zero_add]
  · intro same t ht
    rw [same ht,carrier,test_kick]

end
end APulso.Nine
