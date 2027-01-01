import APulso.TallyStripHit

/-! One ordered family of earlier dates for every partition of a
later bill. The earlier rate can change sign arbitrarily often.
Last visits give a single choice without any continuity assertion
on the map sending a later date to an earlier one. -/

namespace APulso.CutFlow
open MeasureTheory Set
noncomputable section

/-- The two unused ends of the earlier interval retain more than
the specified reserve together. The last visit test also controls
every unfinished prefix starting at a selected earlier date. -/
def PriorCover (R D : ℝ → ℝ) (x c z reserve : ℝ) : Prop :=
  ∃ f : Icc c z → ℝ, StrictMono f ∧ (∀ a, f a ∈ Ioo x c) ∧
    (∀ a b, a ≤ b → (∫ t in (f a)..(f b), R t) = ∫ t in a.val..b.val, D t) ∧
    (∀ a, ∀ r ∈ Ioc (f a) c, 0 < ∫ t in (f a)..r, R t) ∧
    (∀ a, reserve/2 + (∫ t in c..a.val, D t) < ∫ t in x..(f a), R t) ∧
    (∀ a, reserve/2 + (∫ t in a.val..z, D t) < ∫ t in (f a)..c, R t)

variable {x c z reserve : ℝ} {R D : ℝ → ℝ}

/-- To pay the later bill it suffices to have a surplus in signed
units. The same dates can then be used after any subdivision. -/
theorem prior_cover (xc : x < c) (cz : c < z)
    (rc : ContinuousOn R (Icc x c)) (dc : ContinuousOn D (Icc c z))
    (pos : ∀ t ∈ Icc c z, 0 < D t) (nn : 0 ≤ reserve)
    (surplus : reserve + (∫ t in c..z, D t) < ∫ t in x..c, R t) :
    PriorCover R D x c z reserve := by
  let H := fun v => ∫ t in x..v, R t
  let G := fun v => ∫ t in c..v, D t
  let m := (H c - G z)/2
  have margin : reserve/2 < m := by
    unfold m H G
    linarith only [surplus]
  have mp := (div_nonneg nn zero_le_two).trans_lt margin
  have hc : ContinuousOn H (Icc x c) := by
    have cont := intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn R (uIcc x c) volume by rw [uIcc_of_le xc.le]; exact rc.integrableOn_Icc)
    rw [uIcc_of_le xc.le] at cont
    exact cont
  have difference {a b : ℝ} (ca : c ≤ a) (ab : a ≤ b) (bz : b ≤ z) :
      G a + (∫ t in a..b, D t) = G b :=
    intervalIntegral.integral_add_adjacent_intervals
      ((dc.mono (Icc_subset_Icc_right (ab.trans bz))).intervalIntegrable_of_Icc ca)
      ((dc.mono (Icc_subset_Icc ca bz)).intervalIntegrable_of_Icc ab)
  have earlier_add {a b : ℝ} (xa : x ≤ a) (ab : a ≤ b) (bc : b ≤ c) :
      H a + (∫ t in a..b, R t) = H b :=
    intervalIntegral.integral_add_adjacent_intervals
      ((rc.mono (Icc_subset_Icc_right (ab.trans bc))).intervalIntegrable_of_Icc xa)
      ((rc.mono (Icc_subset_Icc xa bc)).intervalIntegrable_of_Icc ab)
  have increase : StrictMonoOn G (Icc c z) := by
    intro a ha b hb ab
    have subset := Icc_subset_Icc ha.1 hb.2
    have h : 0 < ∫ t in a..b, D t := intervalIntegral.integral_pos ab (dc.mono subset)
      (fun t ht => (pos t (subset (Ioc_subset_Icc_self ht))).le) ⟨a,⟨le_rfl,ab.le⟩,pos a ha⟩
    exact (lt_add_of_pos_right _ h).trans_eq (difference ha.1 ab.le hb.2)
  have pick (a : Icc c z) : ∃ v ∈ Ioo x c, H v = m + G a.val ∧
      ∀ r ∈ Ioc v c, m + G a.val < H r := by
    have lo := increase.monotoneOn (left_mem_Icc.mpr cz.le) a.property a.property.1
    have hi := increase.monotoneOn a.property (right_mem_Icc.mpr cz.le) a.property.2
    have start : H x < m + G a.val := by
      rw [show H x = 0 by simp [H]]
      rw [show G c = 0 by simp [G]] at lo
      exact add_pos_of_pos_of_nonneg mp lo
    have finish : m + G a.val < H c := by
      unfold m at mp ⊢
      linarith only [hi,mp]
    obtain ⟨v,xv,vc,eq,last⟩ := strip_last xc.le hc start.le finish
    refine ⟨v,⟨xv.lt_of_ne (fun h => start.ne (h.symm ▸ eq)),vc⟩,eq,?_⟩
    intro r hr
    rcases hr.2.eq_or_lt with rfl|lt
    · exact finish
    exact last r ⟨hr.1,lt⟩
  choose f hf eq late using pick
  have order : StrictMono f := by
    intro a b ab
    have rise : H (f a) < H (f b) := by
      rw [eq a,eq b]
      exact add_lt_add_right (increase a.property b.property ab) _
    rcases lt_trichotomy (f a) (f b) with h|h|h
    · exact h
    · exact False.elim (rise.ne (congrArg H h))
    · exact False.elim (rise.not_ge ((eq b).trans_lt (late b _ ⟨h,(hf a).2.le⟩)).le)
  refine ⟨f,order,hf,?_,?_,?_,?_⟩
  · intro a b ab
    have earlier := earlier_add (hf a).1.le (order.monotone ab) (hf b).2.le
    have later := difference a.property.1 ab b.property.2
    linarith only [eq a,eq b,earlier,later]
  · intro a r hr
    have pay := earlier_add (hf a).1.le hr.1.le hr.2
    linarith only [late a r hr,eq a,pay]
  · intro a
    change reserve/2 + G a.val < H (f a)
    rw [eq a]
    exact add_lt_add_left margin _
  · intro a
    have earlier := earlier_add (hf a).1.le (hf a).2.le le_rfl
    have later := difference a.property.1 a.property.2 le_rfl
    have split : 2*m = H c - G z := by unfold m; ring
    linarith only [earlier,later,eq a,margin,split]

end
end APulso.CutFlow
