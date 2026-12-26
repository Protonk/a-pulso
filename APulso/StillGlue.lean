import APulso.StillJet
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! From a silent preparation to genuine two-sided derivatives at
the release. The coast supplies right derivatives. Their continuity
lets us recover ordinary derivatives inside the coast by integration. -/

namespace APulso.Slice
open Set Filter
open scoped Topology
noncomputable section

variable {f g : ℝ → ℂ} {m : ℕ} {T : ℝ}

private theorem interior_deriv {v w : ℝ → ℂ} (cv : ContinuousOn v (Ico 0 1))
    (cw : ContinuousOn w (Ico 0 1))
    (law : ∀ t, 0 ≤ t → HasDerivWithinAt v (w t) (Ici t) t)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt v (w t) t := by
  have sub {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : Icc 0 x ⊆ Ico 0 1 :=
    fun _ h => ⟨h.1,h.2.trans_lt hx.2⟩
  have eq (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : (∫ u in 0..x, w u) = v x - v 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1.le
      (cv.mono (sub hx)) (fun u hu => (law u hu.1.le).Ioi_of_Ici)
      ((cw.mono (sub hx)).intervalIntegrable_of_Icc hx.1.le)
  have inner := cw.mono Ioo_subset_Ico_self
  have deriv := intervalIntegral.integral_hasDerivAt_right
    ((cw.mono (sub ht)).intervalIntegrable_of_Icc ht.1.le)
    (inner.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (inner.continuousAt (isOpen_Ioo.mem_nhds ht))
  apply (deriv.add_const (v 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using by rw [eq x hx,sub_add_cancel]

/-- The ordinary derivatives throughout a neighborhood of release,
including the joining clock. -/
theorem glue_rates
    (rates : ∀ n t, 0 ≤ t → HasDerivWithinAt (jet n f) (jet (n+1) f t) (Ici t) t)
    (cont : ∀ n, ContinuousOn (jet n f) (Ico 0 1))
    (quiet : ∀ n ≤ m, jet n f 0 = 0)
    (past : ∀ t ∈ Icc (-T) 0, g t = 0) (future : ∀ t, 0 ≤ t → g t = f t) :
    ∀ n < m, ∀ t ∈ Ioo (-T) 1, HasDerivAt (iteratedDeriv n g)
      (if t < 0 then 0 else jet (n+1) f t) t := by
  let w (n : ℕ) (t : ℝ) := if t < 0 then 0 else jet n f t
  have step (n : ℕ) (hn : n < m) (t : ℝ) (ht : t ∈ Ioo (-T) 1) :
      HasDerivAt (w n) (w (n+1) t) t := by
    rcases lt_trichotomy t 0 with neg|rfl|pos
    · rw [show w (n+1) t = 0 by simp [w,neg]]
      apply (hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds neg] with x hx using if_pos hx
    · rw [show w (n+1) 0 = 0 by simp [w,quiet _ hn], ← hasDerivWithinAt_univ,
        ← Iic_union_Ici (a := (0:ℝ))]
      apply HasDerivWithinAt.union
      · apply (hasDerivAt_const (0:ℝ) (0:ℂ)).hasDerivWithinAt.congr_of_mem _ self_mem_Iic
        intro x hx
        rcases (show x ≤ 0 from hx).eq_or_lt with rfl|lt
        · simp [w,quiet _ hn.le]
        exact if_pos lt
      rw [← quiet (n+1) hn]
      apply (rates n 0 le_rfl).congr_of_mem _ self_mem_Ici
      exact fun _ hx => if_neg (not_lt.mpr hx)
    rw [show w (n+1) t = jet (n+1) f t from if_neg pos.not_gt]
    apply (interior_deriv (cont n) (cont _) (rates n) ⟨pos,ht.2⟩).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds pos] with x hx using if_neg (not_lt.mpr (le_of_lt hx))
  intro n hn
  induction n with
  | zero =>
    intro t ht
    apply (step 0 hn t ht).congr_of_eventuallyEq
    rw [iteratedDeriv_zero]
    filter_upwards [lt_mem_nhds ht.1] with x hx
    rcases lt_or_ge x 0 with neg|pos
    · simp [w,neg,past x ⟨le_of_lt hx,neg.le⟩]
    simp [w,pos.not_gt,jet,future x pos]
  | succ n ih =>
    intro t ht
    apply (step (n+1) hn t ht).congr_of_eventuallyEq
    rw [iteratedDeriv_succ]
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using (ih (by omega) x hx).deriv


/-- The silent past and the new coast have the same genuine
derivatives through order m at the interior observation clock. -/
theorem glue (pos : 0 < T)
    (rates : ∀ n t, 0 ≤ t → HasDerivWithinAt (jet n f) (jet (n+1) f t) (Ici t) t)
    (cont : ∀ n, ContinuousOn (jet n f) (Ico 0 1))
    (quiet : ∀ n ≤ m, jet n f 0 = 0)
    (past : ∀ t ∈ Icc (-T) 0, g t = 0) (future : ∀ t, 0 ≤ t → g t = f t) :
    (∀ n ≤ m, iteratedDeriv n g 0 = 0) ∧ ∀ n < m, HasDerivAt (iteratedDeriv n g) 0 0 := by
  have deriv (n : ℕ) (hn : n < m) : HasDerivAt (iteratedDeriv n g) 0 0 := by
    simpa [quiet (n+1) hn] using
      glue_rates rates cont quiet past future n hn 0 ⟨neg_lt_zero.mpr pos,one_pos⟩
  refine ⟨?_,deriv⟩
  intro n hn
  cases n with
  | zero => rw [iteratedDeriv_zero]; exact past 0 ⟨(neg_lt_zero.mpr pos).le,le_rfl⟩
  | succ n => rw [iteratedDeriv_succ]; exact (deriv n hn).deriv

end
end APulso.Slice
