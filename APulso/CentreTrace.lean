import APulso.ShearCentre
import APulso.WarningCoast

/-! The central row sees only the sums of opposite transverse
indices. Apply the finite-band estimate to a difference of actual
coasts, at every width. -/

namespace APulso.Slice
open Set Filter Topology
noncomputable section

theorem Chain.zero_rows {z : ℤ → ℝ → ℂ} {T : ℝ} {M : ℝ → ℝ}
    (c : Chain z 1 1 2 T) (ht : 0 ≤ T) (cm : ContinuousOn M (Icc 0 T))
    (wind : ∀ t ∈ Icc 0 T, |2 * Real.exp (-((1:ℝ)^2*t))| ≤ M t)
    (row : ∀ j, ∀ t ∈ Icc 0 T, ‖z j t‖ ≤ 2 * M t)
    (silent : ∀ j, z j 0 = 0) (j : ℤ) : z j T = 0 := by
  let A := ∫ t in 0..T, M t ^ 2
  have decay := ((FloorSemiring.tendsto_pow_div_factorial_atTop (A/2)).comp
    (tendsto_add_atTop_nat 2)).const_mul 32
  by_contra ne
  obtain ⟨m,small⟩ := (decay.eventually_lt_const (show 32 * 0 < ‖z j T‖^2 by
    simpa using sq_pos_of_pos (norm_pos_iff.mpr ne))).exists
  have h := c.control ht cm wind row (j.natAbs+m) (fun i _ => silent i) m j (by simp)
  apply small.not_ge
  exact h.trans_eq (by dsimp only [Function.comp_apply,A]; rw [div_pow,pow_add (2:ℝ)]; ring)

theorem Chain.zero_centre {z : ℤ → ℝ → ℂ} {T : ℝ} {M : ℝ → ℝ}
    (c : Chain z 1 1 2 T) (ht : 0 ≤ T) (cm : ContinuousOn M (Icc 0 T))
    (wind : ∀ t ∈ Icc 0 T, |2 * Real.exp (-((1:ℝ)^2*t))| ≤ M t)
    (row : ∀ j, ∀ t ∈ Icc 0 T, ‖z j t‖ ≤ M t)
    (silent : ∀ j, pair z j 0 = 0) : z 0 T = 0 := by
  have cap (i : ℤ) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖pair z i t‖ ≤ 2 * M t := by
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add (row i t ht) (row (-i) t ht))
  have h := c.paired.zero_rows ht cm wind cap silent 0
  simpa [pair,← two_mul] using h

end
end APulso.Slice

namespace APulso.Interference.Cosine
open Toromi Toromi.Sobolev Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Lifetime Toromi.PeriodicStability APulso.Slice Set
noncomputable section

variable {a b : State} {T : ℝ}

def trace (a : State) := rows 1 1 (PeriodicIVP.flow.value a)

theorem trace_eq (a : State) (j : ℤ) (s : ℝ) :
    trace a j s = (PeriodicIVP.flow.value a s).val (V j) 2 := by
  simp [trace,rows,key,V]

theorem InWind.later (h : InWind a 0) (live : T ∈ (flowPrefix a).attained) :
    InWind (PeriodicIVP.flow.value a T) T := by
  apply Slice.vertical (N := 1) one_pos (Arc.of_coast live) _ T (right_mem_Icc.mpr live.1)
  simpa only [InWind,stream,breeze_zero,PeriodicIVP.flow.initial] using h

theorem InWind.law (h : InWind a 0) (live : T ∈ (flowPrefix a).attained) :
    Chain (trace a) 1 1 2 T := by
  simpa only [trace,Nat.cast_one] using chain 1 (N := 1) one_pos (Arc.of_coast live)
    (b := 2) (by simpa only [InWind,stream,breeze_zero,PeriodicIVP.flow.initial] using h)

theorem trace_bound (a : State) (j : ℤ) (s : ℝ) :
    ‖trace a j s‖ ≤ wiener (PeriodicIVP.flow.value a s).val := by
  let u := PeriodicIVP.flow.value a s
  have h := (summable_masses u.property.1.1
    (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)).2.1
  rw [trace_eq]
  exact (PiLp.norm_apply_le (u.val (V j)) 2).trans (h.le_tsum _ (fun _ _ => norm_nonneg _))

theorem same_centre (ha : InWind a 0) (hb : InWind b 0)
    (initial : ∀ j, a.val (V j) 2 + a.val (V (-j)) 2 = b.val (V j) 2 + b.val (V (-j)) 2)
    (la : T ∈ (flowPrefix a).attained) (lb : T ∈ (flowPrefix b).attained) :
    (PeriodicIVP.flow.value a T).val (V 0) = (PeriodicIVP.flow.value b T).val (V 0) := by
  let z := fun j t => trace a j t - trace b j t
  have c : Chain z 1 1 2 T := by
    refine ⟨fun j => ((ha.law la).cont j).sub ((hb.law lb).cont j),?_⟩
    intro j t ht
    apply (((ha.law la).law j t ht).sub ((hb.law lb).law j t ht)).congr_deriv
    simp only [z,smul_sub,mul_sub,mul_add]
    ring
  let W := fun (v : State) s => wiener (PeriodicIVP.flow.value v s).val
  have wc (v : State) (l : T ∈ (flowPrefix v).attained) : ContinuousOn (W v) (Icc 0 T) :=
    (path_masses (Arc.of_coast l).regular
      (fun t _ => (PeriodicIVP.flow.value v t).property.1.1) (fun _ _ _ => rfl)).2.1
  let M := fun t => 2 + (W a t + W b t)
  have cm : ContinuousOn M (Icc 0 T) := continuousOn_const.add ((wc a la).add (wc b lb))
  rw [(ha.later la).vertical,(hb.later lb).vertical]
  congr 1
  rw [← trace_eq,← trace_eq,← sub_eq_zero]
  apply c.zero_centre la.1 cm
  · intro t ht
    have nn (v : State) : 0 ≤ W v t := (norm_nonneg _).trans (trace_bound v 0 t)
    have h := Real.exp_le_one_iff.mpr (show -((1:ℝ)^2*t) ≤ 0 by linarith [ht.1])
    rw [abs_of_nonneg (by positivity)]
    unfold M
    linarith only [h,nn a,nn b]
  · intro j t _
    exact (norm_sub_le ..).trans ((add_le_add (trace_bound a j t) (trace_bound b j t)).trans
      (le_add_of_nonneg_left (by norm_num)))
  · intro j
    simp only [pair,z,trace_eq,PeriodicIVP.flow.initial]
    linear_combination initial j

end
end APulso.Interference.Cosine
