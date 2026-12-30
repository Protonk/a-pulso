import APulso.CutSplit

/-! A scalar bound for the weighted sum. The comparison ends one
positive step short of the proposed terminal date. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl TerminalRows Filter Set MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

variable {u g : ℝ → State} {s T r t b : ℝ}

private theorem primitive (C T t : ℝ) (ht : t < T) :
    HasDerivAt (fun y => 2*C / Real.sqrt (T-y))
      (C / ((T-t) * Real.sqrt (T-t))) t := by
  have pos := sub_pos.mpr ht
  have rt := Real.sqrt_pos.mpr pos
  have f := ((hasDerivAt_id' t).const_sub T).sqrt pos.ne'
  refine ((hasDerivAt_const t (2*C)).div f rt.ne').congr_deriv ?_
  rw [Real.sq_sqrt pos.le]
  field_simp
  ring

theorem clock_interval {Q : ℝ → ℝ} {C B a b T : ℝ}
    (ab : a ≤ b) (bt : b < T) (cont : ContinuousOn Q (Icc a b))
    (rate : ∀ y ∈ Ico a b, ∃ v, HasDerivWithinAt Q v (Ici y) y ∧
      v ≤ C / ((T-y) * Real.sqrt (T-y)) - B) :
    Q b ≤ Q a + (2*C / Real.sqrt (T-b) - 2*C / Real.sqrt (T-a)) - B*(b-a) := by
  let f (y : ℝ) := Q a + (2*C / Real.sqrt (T-y) - 2*C / Real.sqrt (T-a)) - B*(y-a)
  have c : ContinuousOn f (Icc a b) := by
    have aux : ContinuousOn (fun y => 2*C / Real.sqrt (T-y)) (Icc a b) :=
      fun y hy => (primitive C T y (hy.2.trans_lt bt)).continuousAt.continuousWithinAt
    exact (continuousOn_const.add (aux.sub continuousOn_const)).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have df (y) (hy : y ∈ Ico a b) :
      HasDerivWithinAt f (C / ((T-y) * Real.sqrt (T-y)) - B) (Ici y) y := by
    have d := ((primitive C T y (hy.2.trans bt)).sub_const
      (2*C / Real.sqrt (T-a))).const_add (Q a)
    exact (d.sub (((hasDerivAt_id' y).sub_const a).const_mul B)).hasDerivWithinAt.congr_deriv
      (by rw [mul_one])
  choose! v dv bound using rate
  exact image_le_of_deriv_right_le_deriv_boundary cont dv
    (show Q a ≤ f a by simp [f]) c df bound (right_mem_Icc.mpr ab)

/-- An allowance of order ε√h on both ends cannot pay a fall of
order c√h between T-2h and T-h. The same primitive spans both intervals. -/
theorem clock_impossible {Q : ℝ → ℝ} {c ε h : ℝ}
    (hc : 0 < c) (hh : 0 < h) (he : ε = c/1000)
    (hr : r ≤ T-2*h) (cont : ContinuousOn Q (Icc r (T-h)))
    (start : Q r ≤ ε * Real.sqrt h) (stop : -(ε * Real.sqrt h) ≤ Q (T-h))
    (rate : ∀ y ∈ Ico r (T-h), ∃ v, HasDerivWithinAt Q v (Ici y) y ∧
      v ≤ 3*ε*h / ((T-y) * Real.sqrt (T-y)) -
        (if T-y ≤ 2*h then c / (48 * Real.sqrt h) else 0)) : False := by
  have h₁ : T-2*h ≤ T-h := by linarith
  have left := clock_interval (C := 3*ε*h) (B := 0) hr (by linarith : T-2*h < T)
    (cont.mono (Icc_subset_Icc_right h₁)) (fun y hy => by
      have v := rate y ⟨hy.1, hy.2.trans_le h₁⟩
      rw [if_neg (by linarith only [hy.2] : ¬ T-y ≤ 2*h)] at v
      exact v)
  have right := clock_interval (C := 3*ε*h) (B := c / (48 * Real.sqrt h)) h₁
    (by linarith : T-h < T) (cont.mono (Icc_subset_Icc_left hr)) (fun y hy => by
      have v := rate y ⟨hr.trans hy.1,hy.2⟩
      rw [if_pos (by linarith only [hy.1] : T-y ≤ 2*h)] at v
      exact v)
  have rt := Real.sqrt_pos.mpr hh
  have hε : 0 < ε := by rw [he]; positivity
  have nn : 0 ≤ 2 * (3*ε*h) / Real.sqrt (T-r) := by positivity
  have big : 2 * (3*ε*h) / Real.sqrt h = 6 * ε * Real.sqrt h := by
    rw [div_eq_iff rt.ne']
    nlinarith only [congrArg (fun z : ℝ => ε*z) (Real.sq_sqrt hh.le)]
  have fall : c / (48 * Real.sqrt h) * h = c * Real.sqrt h / 48 := by
    field_simp
    nlinarith only [Real.sq_sqrt hh.le]
  rw [sub_sub_cancel, show T-h-(T-2*h) = h by ring, big, fall] at right
  have gap := congrArg (fun z : ℝ => z * Real.sqrt h) he
  linarith only [start, stop, left, right, nn, gap, mul_pos hc rt]

end
end APulso.CutFlow
