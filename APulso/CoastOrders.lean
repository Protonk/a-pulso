import APulso.RealRates
import APulso.CoastReplay
import APulso.CoastMoments
import APulso.OddMoments

/-! Recover a past transverse profile from the measured transfer
orders on later clocks. On an unforced suffix a separating order
can fail at only finitely many clocks. -/

namespace APulso.Nine
open Set DrivenRows
noncomputable section

variable {s H J : ℝ} {h a b : ℝ → ℝ}

/-- Full terminal row data at all transfer orders separate the sources
on the interval after the kick. -/
theorem profile_of_terminal_orders (ch : Continuous h) (st : s < H)
    (zero : ∀ k m, order h s k m H = 0) : EqOn h 0 (Icc s H) :=
  zero_of_odd_moments st ch (fun n => odd_moment_of_orders ch n (fun k _ m => zero k m))

/-- A positive interval of readings of one row suffices even when the
original force continues to act in that interval. -/
theorem profile_of_later_orders (ch : Continuous h) (st : s < H) (hj : H < J)
    (quiet : ∀ n : ℕ, ∀ t ∈ Icc H J, order h s (2*n) 1 t = 0) : EqOn h 0 (Icc s H) :=
  zero_of_odd_moments st ch (coast_moments ch hj quiet)

theorem afterOff_rates (ca : Continuous a) (H : ℝ) :
    RealRates H [-1] (afterOff a H) := by
  refine ⟨(continuous_afterOff ca H).continuousOn,0,RealRates.zero _ (fun _ _ => rfl),?_⟩
  intro t ht
  have d : HasDerivAt (speed (a H) H) (-speed (a H) H t) t := by
    unfold speed
    simpa using (((hasDerivAt_id' t).sub_const H).neg.exp.const_mul (a H))
  rw [afterOff_right a ht.le,Pi.zero_apply,add_zero, neg_one_mul]
  apply d.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with x hx using afterOff_right a (le_of_lt hx)

theorem afterOff_sub_rates (ca : Continuous a) (cb : Continuous b) (H : ℝ) :
    RealRates H [-1] (afterOff a H - afterOff b H) := by
  have eq : afterOff a H - afterOff b H = fun x => 1 * afterOff a H x + -1 * afterOff b H x := by
    funext x; simp [sub_eq_add_neg]
  rw [eq]
  exact (afterOff_rates ca H).combine (afterOff_rates cb H) 1 (-1)

/-- Each transfer has a real first-order equation. The finite list
tracks its dependencies, with no restriction on the row index. -/
theorem order_rates (ch : Continuous h) {l : List ℝ} (hh : RealRates H l h) (s : ℝ)
    (k : ℕ) (m : ℤ) : ∃ rs, RealRates H rs (order h s k m) := by
  induction k generalizing m with
  | zero =>
    by_cases p : m = 1 ∨ m = -1
    · have hi : RealRates H (l.map (fun r => r-1)) (input h s) := by
        have eq : input h s = fun t =>
            1/4 * (Real.exp (-(t-s)) * h t) + 0 * (Real.exp (-(t-s)) * h t) := by
          funext x
          unfold input
          ring
        rw [eq]
        exact (hh.shift s).combine (hh.shift s) _ _
      refine ⟨-(1+(m:ℝ)^2) :: _,(order_cont ch s 0 m).continuousOn,_,hi,?_⟩
      intro t _
      rw [show order h s 0 m = fun t => response (1+(m:ℝ)^2) s t (input h s) by
        funext; rw [order,if_pos p]]
      exact response_deriv _ _ (by unfold input; fun_prop) t
    exact ⟨[], RealRates.zero _ (fun t _ => by simp [order,p])⟩
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih (m-1)
    obtain ⟨q,hq⟩ := ih (m+1)
    have feed := ((hr.append q).combine (hq.prependList r) (1/2) (1/2)).shift s
    have id : transfer s (order h s k) m = fun t => Real.exp (-(t-s)) *
        (1/2 * order h s k (m-1) t + 1/2 * order h s k (m+1) t) := by
      funext x
      unfold transfer
      ring
    refine ⟨-(1+(m:ℝ)^2) :: (r ++ q).map (fun r => r-1),
      (order_cont ch s (k+1) m).continuousOn,transfer s (order h s k) m,?_,?_⟩
    · rwa [id]
    intro t _
    exact response_deriv _ _ (transfer_cont (order_cont ch s k) m) t

/-- Any nonzero moment gives an upper bound on the order needed.
For this one order the exceptional reading times form a finite set. -/
theorem finite_zeros_of_moment (ch : Continuous h) {l : List ℝ} (hh : RealRates H l h)
    (n : ℕ) (nonzero : (∫ t in s..H,
      Real.exp (-(2*(n:ℝ)+1)*(t-s)) * h t) ≠ 0) :
    ∃ j ≤ n+1, {t | H ≤ t ∧ order h s (2*j) 1 t = 0}.Finite := by
  by_contra! bad
  apply nonzero
  apply coast_moment_of_finite_trace ch (lt_add_one H)
  intro j hj t ht
  obtain ⟨_,rates⟩ := order_rates ch hh s (2*j) 1
  exact rates.zero_of_infinite (bad j hj) ht.1

/-- A single fixed coefficient separates two distinct backgrounds
at all but finitely many post-switch clocks. This conclusion is
about coefficients, independently of replay existence at long times. -/
theorem separating_order (ca : Continuous a) (cb : Continuous b) (st : s < H)
    (different : ¬ EqOn a b (Icc s H)) :
    ∃ j : ℕ, {t | H ≤ t ∧ order (afterOff a H - afterOff b H) s (2*j) 1 t = 0}.Finite := by
  let h := afterOff a H - afterOff b H
  have ch : Continuous h := (continuous_afterOff ca H).sub (continuous_afterOff cb H)
  have rates := afterOff_sub_rates ca cb H
  by_contra! bad
  apply different
  have zero : EqOn h 0 (Icc s H) := by
    apply zero_of_odd_moments st ch
    intro n
    by_contra ne
    obtain ⟨j,_,finite⟩ := finite_zeros_of_moment ch rates n ne
    exact bad j finite
  intro x hx
  simpa [h,afterOff_left _ hx.2,sub_eq_zero] using zero hx

end
end APulso.Nine
