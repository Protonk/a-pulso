import APulso.SilentSlice

/-! No finite number of silent derivatives rules out a fixed future
signal, even when the observation scale, the observation interval
and a strict expenditure allowance are chosen first. -/

namespace APulso.Slice
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Set
noncomputable section

variable {x y : State} {r h : ℝ} {m : ℕ}

/-- The single kick from rest has exactly the indicated price. -/
theorem direct (x : State) :
    ∃ w : History Modes.still x, w.elapsed = 0 ∧ w.action = 0 ∧
      w.cost = 3 * minusOne x.val := by
  suffices ∃ w : History Modes.still (addKick Modes.still x), w.elapsed = 0 ∧
      w.action = 0 ∧ w.cost = 3 * minusOne x.val by
    rwa [Modes.add_still] at this
  refine ⟨History.start.kick x,rfl,rfl,?_⟩
  simp [History.cost,History.kickSum,History.weight,History.action]

theorem price_ceiling (small : r ≤ 1/64) (price : minusOne x.val ≤ 5*r) :
    0 < observable x ∧ ∀ t, 0 ≤ t → flowAction x t ≤ -Real.log (1 - 15*r) := by
  have fresh : 1 - 15*r ≤ observable x :=
    le_trans (by linarith only [price]) (terminal_floor x)
  have pos : 0 < 1 - 15*r := by linarith only [small]
  refine ⟨pos.trans_le fresh,fun t ht => ?_⟩
  have live := (exactWeight x).global_of_pos (pos.trans_le fresh) t ht
  have le : 1 - 15*r ≤ Real.exp (-flowAction x t) := fresh.trans (G_le_prefix _ live)
  have bound := Real.log_le_log pos le
  rw [Real.log_exp] at bound
  linarith only [bound]

/-- Both signs have the same price. The action and lifetime records
agree at every clock on the two coasts. The signed bound persists
throughout an interval, with the same constants at every order. -/
structure FixedWave (m : ℕ) (r h : ℝ) (x y : State) : Prop where
  scale : r ∈ Ioc 0 (1/64)
  window : h ∈ Ioc 0 (1/4)
  left : Quiet m x
  right : Quiet m y
  polynomials : FiniteField x ∧ FiniteField y
  size : minusOne x.val ≤ 5*r
  equal : minusOne x.val = minusOne y.val
  action : ∀ t, 0 ≤ t → flowAction x t ≤ -Real.log (1 - 15*r)
  reflected : ∀ t, 0 ≤ t →
    flowAction x t = flowAction y t ∧
    observable (PeriodicIVP.flow.value x t) = observable (PeriodicIVP.flow.value y t) ∧
    meanRow 1 y t = -meanRow 1 x t
  wave : ∀ t ∈ Icc h (1/4), r^2*t/8 ≤ -(meanRow 1 x t).im

private theorem near_price (hr : 0 < r)
    (near : minusOne (x.val - (reference r r).val) < r) : minusOne x.val ≤ 5*r := by
  have h := ((NegativeBound.state (stateDifference x (reference r r))).add
    (NegativeBound.state (reference r r))).total
  rw [stateDifference,sub_add_cancel] at h
  linarith only [h,near,reference_size hr]

/-- Choose the scale, budget and observation window before specifying
how many derivatives will be tested. Even the desired proximity to the
fixed experiment can be prescribed independently. -/
theorem fixed_wave (hr : 0 < r) (small : r ≤ 1/64) (hh : 0 < h) (short : h ≤ 1/4)
    (m : ℕ) {δ : ℝ} (tol : 0 < δ) :
    ∃ x y, FixedWave m r h x y ∧ minusOne (x.val - (reference r r).val) < δ ∧
      ∀ t, 0 ≤ t → ‖meanRow 1 x t - meanRow 1 (reference r r) t‖ < δ := by
  let ε := min (δ/2) (min r (r^2*h/16))
  obtain ⟨L,hL,a,_,done,dist⟩ := cancel_near hr.ne' (r:ℂ) m (show 0 < ε by unfold ε; positivity)
  let x := launch hL r a
  let y := launch hL r (-a)
  obtain ⟨tiny,cheap,precise⟩ := (show minusOne (x.val - (reference r r).val) < δ/2 ∧
      minusOne (x.val - (reference r r).val) < r ∧
      minusOne (x.val - (reference r r).val) < r^2*h/16 by
    simpa only [ε,lt_min_iff] using dist)
  have eq : minusOne x.val = minusOne y.val := (launch_price _ _ _).symm
  have price := near_price hr cheap
  obtain ⟨fx,act⟩ := price_ceiling small price
  have fy := (price_ceiling small (x := y) (by rwa [← eq])).1
  have cmp (t : ℝ) (ht : 0 ≤ t) := follow (reference_floor hr small)
    (cheap.trans (by linarith only [small])) ht
  refine ⟨x,y,?_,by linarith only [tiny,tol],fun t ht => (cmp t ht).trans_lt
    (by linarith only [tiny])⟩
  refine ⟨⟨hr,small⟩,⟨hh,short⟩,done.realized hL fx,done.neg.realized hL fy,
    ⟨launch_finite _ _ _ _,launch_finite _ _ _ _⟩,price,eq,act,?_,?_⟩
  · intro t ht
    exact launch_reflect hL r a ((exactWeight x).global_of_pos fx t ht)
      ((exactWeight y).global_of_pos fy t ht)
  · intro t ht
    have low := reference_signal hr small (hh.trans_le ht.1) ht.2
    have err := (abs_le.mp ((Complex.abs_im_le_norm _).trans (cmp t (hh.le.trans ht.1)))).2
    rw [Complex.sub_im] at err
    linarith only [low,err,precise,mul_le_mul_of_nonneg_left ht.1 (sq_nonneg r)]

end
end APulso.Slice
