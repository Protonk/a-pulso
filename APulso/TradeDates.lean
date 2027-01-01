import APulso.TallyStripHit

/-! Match two families of dates by cumulative quantity. The later
rate can reverse sign. Last visits to successive levels keep the
dates strictly ordered even through those reversals. -/

namespace APulso.CutFlow
open MeasureTheory Set
noncomputable section

/-- The same open interval of quantities indexes both families.
Every increment is realized on both sides, with the first date
strictly earlier at each level. -/
def OrderedMatch (R E : ℝ → ℝ) (b₀ a b m : ℝ) : Prop :=
  ∃ f g : Ioo (0:ℝ) m → ℝ, StrictMono f ∧ StrictMono g ∧
    (∀ x, f x ∈ Ioo b₀ (g x) ∧ g x ∈ Ioo a b) ∧
    ∀ x y, x ≤ y → (∫ t in (f x)..(f y), R t) = y.val-x.val ∧
      (∫ t in (g x)..(g y), E t) = y.val-x.val

/-- An interval of levels strictly between the initial and final
readings has a strictly increasing choice of dates. -/
private theorem level_dates {a b m h : ℝ} {E : ℝ → ℝ}
    (ab : a < b) (ec : ContinuousOn E (Icc a b))
    (levels : ∀ x : Ioo (0:ℝ) m, h + x.val ∈ Ioo 0 (∫ t in a..b, E t)) :
    ∃ g : Ioo (0:ℝ) m → ℝ, StrictMono g ∧ (∀ x, g x ∈ Ioo a b) ∧
      (∀ x, (∫ t in a..(g x), E t) = h + x.val) ∧
      ∀ x y, x ≤ y → (∫ t in (g x)..(g y), E t) = y.val-x.val := by
  let H (t : ℝ) := ∫ q in a..t, E q
  have hc : ContinuousOn H (Icc a b) := by
    have cont := intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn E (uIcc a b) volume by rw [uIcc_of_le ab.le]; exact ec.integrableOn_Icc)
    rw [uIcc_of_le ab.le] at cont
    exact cont
  have visit (x : Ioo (0:ℝ) m) : ∃ t ∈ Ioo a b, H t = h + x.val ∧
      ∀ q ∈ Ioo t b, h + x.val < H q := by
    have start : H a < h + x.val := by
      simpa only [H,intervalIntegral.integral_same] using (levels x).1
    obtain ⟨t,at',tb,eq,last⟩ := strip_last ab.le hc start.le (levels x).2
    exact ⟨t,⟨at'.lt_of_ne (fun hit => start.ne ((congrArg H hit).trans eq)),tb⟩,eq,last⟩
  choose g bound value last using visit
  have strict : StrictMono g := by
    intro x y xy
    have rise : H (g x) < H (g y) := by
      rw [value x,value y]
      exact add_lt_add_right (show x.val < y.val from xy) _
    rcases lt_trichotomy (g x) (g y) with lt|eq|gt
    · exact lt
    · exact False.elim (rise.ne (congrArg H eq))
    · exact False.elim (rise.not_ge ((value y).trans_lt (last y _ ⟨gt,(bound x).2⟩)).le)
  refine ⟨g,strict,bound,value,?_⟩
  intro x y xy
  have first := (bound x).1.le
  have second := (bound y).2.le
  have add : H (g x) + (∫ t in (g x)..(g y), E t) = H (g y) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((ec.mono (Icc_subset_Icc_right (bound x).2.le)).intervalIntegrable_of_Icc first)
      ((ec.mono (Icc_subset_Icc first second)).intervalIntegrable_of_Icc (strict.monotone xy))
  linarith only [add,value x,value y]

/-- Match the first m units of R with the final m units of E.
At each interior level x the prefix test leaves a strict margin
of at least (P−1)(m−x) before the second date. -/
theorem ordered_match {b₀ a b m P D : ℝ} {R E : ℝ → ℝ}
    (ba : b₀ < a) (ab : a < b) (rc : ContinuousOn R (Icc b₀ b)) (ec : ContinuousOn E (Icc a b))
    (rn : ∀ t ∈ Icc b₀ b, 0 ≤ R t) (pp : 1 < P) (dn : 0 ≤ D)
    (room : P * m + D ≤ ∫ t in a..b, E t)
    («prefix» : ∀ t ∈ Icc a b, (∫ q in a..t, E q) ≤ P * (∫ q in b₀..t, R q) + D) :
    OrderedMatch R E b₀ a b m := by
  have p := zero_lt_one.trans pp
  have total : m ≤ ∫ q in b₀..b, R q :=
    le_of_mul_le_mul_left (le_of_add_le_add_right
      (room.trans («prefix» b (right_mem_Icc.mpr ab.le)))) p
  let h := (∫ t in a..b, E t) - m
  have slack (x : Ioo (0:ℝ) m) : P * x.val + D < h + x.val := by
    unfold h
    linarith only [room,mul_pos (sub_pos.mpr pp) (sub_pos.mpr x.property.2)]
  have levels (x : Ioo (0:ℝ) m) : h + x.val ∈ Ioo 0 (∫ t in a..b, E t) := by
    refine ⟨(add_nonneg (mul_pos p x.property.1).le dn).trans_lt (slack x),?_⟩
    unfold h
    linarith only [x.property.2]
  obtain ⟨g,gm,gb,gv,ge⟩ := level_dates ab ec levels
  obtain ⟨f,fm,fb,fv,fe⟩ := level_dates (m := m) (h := 0) (ba.trans ab) rc (fun x => by
    rw [zero_add]
    exact ⟨x.property.1,x.property.2.trans_le total⟩)
  refine ⟨f,g,fm,gm,fun x => ⟨⟨(fb x).1,?_⟩,gb x⟩,fun x y xy => ⟨fe x y xy,ge x y xy⟩⟩
  have high := (slack x).trans_le ((gv x).ge.trans
    («prefix» (g x) (Ioo_subset_Icc_self (gb x))))
  have above := lt_of_mul_lt_mul_left (lt_of_add_lt_add_right high) p.le
  apply lt_of_not_ge
  intro rev
  have start := (ba.trans (gb x).1).le
  have inside := Icc_subset_Icc start (fb x).2.le
  have nonneg : 0 ≤ ∫ q in (g x)..(f x), R q :=
    intervalIntegral.integral_nonneg rev fun q hq => rn q (inside hq)
  have add := intervalIntegral.integral_add_adjacent_intervals
    ((rc.mono (Icc_subset_Icc_right (gb x).2.le)).intervalIntegrable_of_Icc
      (μ := volume) start)
    ((rc.mono inside).intervalIntegrable_of_Icc rev)
  linarith only [nonneg,add,above,fv x]

end
end APulso.CutFlow
