import APulso.PlanarCoast
import APulso.TripSupport
import APulso.TripSpectrum
import APulso.TripStart

/-! A comparison valid for the whole coast. A single visit to a
row above the shear shell leaves a strict inequality at every later
date, even if that row subsequently disappears. -/

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set Filter Real
open scoped Topology
noncomputable section

variable {v : State} {s t : ℝ}

def weighted (v : State) (t : ℝ) :=
  exp (2*t) * balance (PeriodicIVP.flow.value v t)

def loss (u : State) := sizeAt 2 u.val ^ 2 - 4 * sizeAt 1 u.val ^ 2 - balance u

theorem attained (hp : Planar v.val) (ht : 0 ≤ t) : t ∈ (flowPrefix v).attained :=
  ⟨ht, by simp [before,hp.global]⟩

theorem weighted_rate (hp : Planar v.val) (ht : 0 ≤ t) :
    HasDerivWithinAt (weighted v) (-2 * exp (2*t) * loss (PeriodicIVP.flow.value v t))
      (Ici t) t := by
  have d := SlowMode.stock_rate (attained hp (show 0 ≤ t+1 by linarith))
    (show t ∈ Ico 0 (t+1) from ⟨ht, by linarith⟩)
  apply (((hasDerivAt_id' t).const_mul 2).exp.hasDerivWithinAt.mul
    ((hp.enstrophy_rate ht).sub (d.const_mul 4))).congr_deriv
  simp only [loss,balance,SlowMode.stock,Pi.sub_apply]
  ring

theorem loss_row (hp : Planar v.val) (hy : EvenY v.val) (ht : 0 ≤ t) (k : Lattice) :
    (length k ^ 2 - 1) * excess (PeriodicIVP.flow.value v t) k ≤
      loss (PeriodicIVP.flow.value v t) :=
  let live := attained hp ht
  dissipation _ (hp.coast live t ⟨ht,le_rfl⟩) (EvenY.propagates v hy ht live.2) k

theorem weighted_anti (hp : Planar v.val) (hy : EvenY v.val) (hs : 0 ≤ s) (st : s ≤ t) :
    weighted v t ≤ weighted v s := by
  have ht := hs.trans st
  refine SlowMode.decrease st (d := fun r => -2 * exp (2*r) * loss (PeriodicIVP.flow.value v r))
    ?_ (fun r hr => weighted_rate hp (hs.trans hr.1)) ?_
  · exact ContinuousOn.mul (by fun_prop : ContinuousOn (fun r : ℝ => exp (2*r)) _)
      (((hp.enstrophy_cont ht).sub (continuousOn_const.mul
        (SlowMode.stock_cont (attained hp ht)))).mono (Icc_subset_Icc_left hs))
  · intro r hr
    have hh := loss_row hp hy (hs.trans hr.1) kick.k
    rw [kick_length,one_pow,sub_self,zero_mul] at hh
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) (exp_pos _).le) hh

/-- Occupation of any higher row at a single time forces a strict loss at
all later times. No hypothesis on the duration of the visit is needed. -/
theorem weighted_strict (hp : Planar v.val) (hy : EvenY v.val) (hs : 0 ≤ s) (st : s < t)
    {k : Lattice} (high : 4 < length k ^ 2) (active : (PeriodicIVP.flow.value v s).val k ≠ 0) :
    weighted v t < weighted v s := by
  refine lt_of_le_of_ne (weighted_anti hp hy hs st.le) ?_
  intro eq
  have h : HasDerivWithinAt (weighted v) 0 (Ici s) s := by
    apply (hasDerivAt_const s (weighted v s)).hasDerivWithinAt.congr_of_eventuallyEq _ rfl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds st)]
      with r (hr : s ≤ r) (rt : r < t)
    exact le_antisymm (weighted_anti hp hy hs hr)
      (eq ▸ weighted_anti hp hy (hs.trans hr) rt.le)
  have e := (uniqueDiffWithinAt_Ici s).eq_deriv (Ici s) (weighted_rate hp hs) h
  have pos : 0 < loss (PeriodicIVP.flow.value v s) :=
    lt_of_lt_of_le (by unfold excess; have : 1 < length k ^ 2 := by linarith
                       positivity) (loss_row hp hy hs k)
  exact (ne_of_lt (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (exp_pos _)) pos)) e

theorem weighted_start (A ε : ℝ) : weighted (initial A ε) 0 = -3/2 * ε^2 := by
  rw [weighted,PeriodicIVP.flow.initial,mul_zero,exp_zero,one_mul,initial_balance]

theorem paid {A ε : ℝ} (hA : A ≠ 0) (he : ε ≠ 0) (ht : 0 < t) :
    weighted (initial A ε) t < -3/2 * ε^2 := by
  have p := initial_planar A ε
  have y := initial_even A ε
  obtain ⟨r,hr,h0,h1⟩ := ((early_upper hA he).and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < t from
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)))).exists
  rw [← weighted_start A]
  have high : 4 < length upper.k ^ 2 := by
    change 4 < length (1,2,0) ^ 2
    norm_num [length,EuclideanSpace.real_norm_sq_eq,vector,Fin.sum_univ_three,Matrix.cons_val_two]
  exact (weighted_strict p y h0.le h1 high hr).trans_le (weighted_anti p y le_rfl h0.le)

end
end APulso.Trip
