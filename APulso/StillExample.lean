import APulso.StillWake
import APulso.StillMirror

/-! A pair of actual unforced futures whose measured velocities
agree through any prescribed finite order at the switch and then
separate. Both action and fresh lifetime agree at every later clock. -/

namespace APulso.Slice
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Set Filter
open scoped Topology
noncomputable section

variable {K N m : ℕ} {b c : ℝ}

/-- The vertical Fourier reading at (K,0,0) on the fresh coast. -/
def meanRow (K : ℕ) (x : State) : ℝ → ℂ :=
  rows K 1 (PeriodicIVP.flow.value x) 0

theorem meanRow_eq (K N : ℕ) (x : State) :
    meanRow K x = rows K N (PeriodicIVP.flow.value x) 0 := by
  funext t
  simp [meanRow,rows,key]

/-- An attained launch and a finite order of first detection on the
ensuing global coast, with both costs bounded independently of m. -/
structure Delayed (K N m : ℕ) (b c : ℝ) (x : State) : Prop where
  history : ∃ w : History Modes.still x,
    w.elapsed = 0 ∧ w.action = 0 ∧ w.cost ≤ 3 * (|b|/N + |c|/K)
  strict : 3 * (|b|/N + |c|/K) < 1
  fresh : 0 < observable x
  action : ∀ t, 0 ≤ t → flowAction x t ≤ -Real.log (1 - 3 * (|b|/N + |c|/K))
  rates : ∀ n t, 0 ≤ t → HasDerivWithinAt (jet n (meanRow K x))
    (jet (n+1) (meanRow K x) t) (Ici t) t
  quiet : ∀ l < m, jet l (meanRow K x) 0 = 0
  leading : jet m (meanRow K x) 0 = (factor K N b 0)^m * ((c:ℂ)/2)
  nonzero : jet m (meanRow K x) 0 ≠ 0
  awake : ∀ᶠ t in 𝓝[>] (0:ℝ), meanRow K x t ≠ 0

theorem start_delayed (hk : 0 < K) (hn : 0 < N) (hm : 0 < m) (hb : b ≠ 0) (hc : c ≠ 0)
    (small : 3 * (|b|/N + |c|/K) < 1) :
    Delayed K N m b c (start hk hn m b c) := by
  let x := start hk hn m b c
  let z := rows K N (PeriodicIVP.flow.value x)
  have fresh := start_live hk hn m small
  have chains (H : ℝ) (hH : 0 ≤ H) : Chain z K N b H := by
    have live := (exactWeight x).global_of_pos fresh H hH
    apply chain K hn (Arc.of_coast live)
    rw [PeriodicIVP.flow.initial]
    exact start_gap hk hn m b c
  have hz := chains 1 zero_le_one
  have ne : factor K N b 0 ≠ 0 := by simp [factor,hb,hk.ne',Complex.I_ne_zero]
  have launch : PeriodicIVP.flow.value x 0 = start hk hn m b c := PeriodicIVP.flow.initial _
  have quiet (j : ℤ) (hj : j.natAbs < m) : pair z j 0 = 0 := by
    rw [start_pair hk hn hm launch,if_neg hj.ne]
  have hit : pair z m 0 = (c:ℂ)/2 := by
    rw [start_pair hk hn hm launch,if_pos (by omega)]
  have vis : pair z m 0 ≠ 0 := by simp [hit,hc]
  have lead := hz.jet_formula one_pos hm quiet
  refine ⟨start_history hk hn m b c,small,fresh,fun _ ht => start_action hk hn m small ht,
    ?_,?_,?_,?_,?_⟩
  · intro n t ht
    rw [meanRow_eq K N]
    exact (chains (t+1) (by linarith)).jet_rate n 0 t ⟨ht,lt_add_one _⟩
  · rw [meanRow_eq K N]
    exact (hz.quiet_iff one_pos ne m).mpr quiet
  · rw [meanRow_eq K N]
    exact lead.trans (by rw [hit])
  · rw [meanRow_eq K N]
    exact lead.symm ▸ mul_ne_zero (pow_ne_zero _ ne) vis
  · rw [meanRow_eq K N]
    exact hz.awake one_pos hm quiet ne vis


/-- Opposite signs of the product wave give the same launch size,
action and lifetime throughout. The mean signals separate at every
sufficiently short positive delay, even for arbitrarily large m. -/
theorem still_example (hk : 0 < K) (hn : 0 < N) (hm : 0 < m) (hb : b ≠ 0) (hc : c ≠ 0)
    (small : 3 * (|b|/N + |c|/K) < 1) :
    let x := start hk hn m b c
    let y := start hk hn m b (-c)
    Delayed K N m b c x ∧ Delayed K N m b (-c) y ∧
    minusOne x.val = minusOne y.val ∧ observable x = observable y ∧
    (∀ t, 0 ≤ t →
      flowAction x t = flowAction y t ∧
      observable (PeriodicIVP.flow.value x t) = observable (PeriodicIVP.flow.value y t) ∧
      meanRow K y t = -meanRow K x t) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), meanRow K x t ≠ meanRow K y t := by
  intro x y
  have left := start_delayed hk hn hm hb hc small
  have right := start_delayed hk hn hm hb (neg_ne_zero.mpr hc) (by rwa [abs_neg])
  have reflect (t : ℝ) (ht : 0 ≤ t) := start_reflect hk hn m b c
    ((exactWeight x).global_of_pos left.fresh t ht)
    ((exactWeight y).global_of_pos right.fresh t ht)
  refine ⟨left,right,start_size_eq hk hn m b c,start_observable hk hn m b c,?_,?_⟩
  · intro t ht
    obtain ⟨act,obs,neg⟩ := reflect t ht
    exact ⟨act,obs,neg (key K 1 0)⟩
  filter_upwards [left.awake,self_mem_nhdsWithin] with t ht pos eq
  have anti : meanRow K y t = -meanRow K x t :=
    (reflect t (le_of_lt pos)).2.2 (key K 1 0)
  have cancel : meanRow K x t + meanRow K x t = 0 := by
    calc
      _ = meanRow K x t + meanRow K y t := congrArg (meanRow K x t + ·) eq
      _ = 0 := by rw [anti,add_neg_cancel]
  rw [← two_mul] at cancel
  exact ht ((mul_eq_zero.mp cancel).resolve_left two_ne_zero)

end
end APulso.Slice
