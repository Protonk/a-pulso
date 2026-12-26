import APulso.ClusterData
import APulso.StillExample
import APulso.WarningSignal

/-! A cheap change of velocity can erase arbitrarily many derivative
readings without erasing the subsequent signal. Work at longitudinal
frequency one and keep the observation times fixed. -/

namespace APulso.Slice
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set
noncomputable section

variable {x y : State} {t r : ℝ}

theorem unit_bound (x y : State) :
    ‖x.val (key 1 1 0) 2 - y.val (key 1 1 0) 2‖ ≤ minusOne (x.val - y.val) := by
  have h := NegativeBound.state (stateDifference x y) {key 1 1 0}
  have len : length (key 1 1 0) = 1 := by
    rw [← sq_eq_sq₀ (show 0 ≤ length (key 1 1 0) from norm_nonneg _) zero_le_one,key_sq]
    norm_num
  simp only [stateDifference,Finset.sum_singleton,negativeRow,len,inv_one,one_mul] at h
  exact (PiLp.norm_apply_le ((x.val - y.val) (key 1 1 0)) 2).trans h

/-- Control the whole future with a single comparison at the switch. -/
theorem follow (floor : 1/2 ≤ observable y) (close : minusOne (x.val - y.val) < 1/6)
    (ht : 0 ≤ t) :
    ‖meanRow 1 x t - meanRow 1 y t‖ ≤ 2 * minusOne (x.val - y.val) := by
  have fx : 0 < observable x := by
    linarith only [floor,close,(abs_le.mp (observable_lipschitz x y)).1]
  have tx := (exactWeight x).global_of_pos fx t ht
  have ty := (exactWeight y).global_of_pos (show 0 < observable y by linarith only [floor]) t ht
  have weight : 1/2 ≤ Real.exp (-flowAction y t) := floor.trans (G_le_prefix _ ty)
  have cost := coast_distance x y tx ty (by linarith only [weight,close])
  refine (unit_bound (PeriodicIVP.flow.value x t) (PeriodicIVP.flow.value y t)).trans ?_
  linarith only [cost, mul_le_mul_of_nonneg_right weight
    (minusOne_nonneg ((PeriodicIVP.flow.value x t).val - (PeriodicIVP.flow.value y t).val))]

theorem reference_size (hr : 0 < r) :
    minusOne (reference r r).val ≤ 4*r := by
  have h : minusOne (wind one_pos (2*r)).val = 2*r := by
    rw [wind,Wave.cosine_size,horizontal_length,horizontal_norm,Nat.cast_one,
      abs_of_pos (by positivity),inv_one,one_mul,mul_one]
  have v := (NegativeBound.state _).mono (basePacket_size (r:ℂ))
  apply ((NegativeBound.state (wind one_pos (2*r))).add v).total.trans_eq
  rw [h,Complex.norm_real,Real.norm_of_nonneg hr.le]
  ring

theorem reference_floor (hr : 0 < r) (small : r ≤ 1/64) : 1/2 ≤ observable (reference r r) := by
  exact le_trans (by linarith only [reference_size hr,small]) (terminal_floor _)

theorem reference_signal (hr : 0 < r) (small : r ≤ 1/64) (ht : 0 < t) (short : t ≤ 1/4) :
    r^2 * t / 4 ≤ -(meanRow 1 (reference r r) t).im := by
  let x := reference r r
  let u := PeriodicIVP.flow.value x
  have h := Arc.of_coast ((exactWeight x).global_of_pos
    (lt_of_lt_of_le (by norm_num) (reference_floor hr small)) t ht.le)
  have init : u 0 = x := PeriodicIVP.flow.initial _
  have gap : Vertical ((u 0).val - (wind one_pos (2*r)).val) := by
    rw [init]
    simp only [x,reference,addKick,add_sub_cancel_left]
    exact basePacket_vertical _
  have law : Chain (rows 1 1 u) 1 1 (2*r) t := by
    simpa only [Nat.cast_one] using chain 1 one_pos h gap
  rw [sq]
  apply base_signal law _ _ hr small hr ht short
  · obtain ⟨M,_,cap⟩ := h.mass_bound
    refine ⟨M,fun j s hs => ?_⟩
    have sm := (summable_masses (u s).property.1.1
      (lower_order (u s).property.1.1 (by decide : 3 ≤ 5) (u s).property.2)).2.1
    exact (PiLp.norm_apply_le ((u s).val (key 1 1 j)) 2).trans
      ((sm.le_tsum _ (fun _ _ => norm_nonneg _)).trans (cap s hs))
  · intro j
    simp only [rows,init,x,reference,addKick,Pi.add_apply,PiLp.add_apply,wind_flat,
      zero_add,basePacket_row]

end
end APulso.Slice
