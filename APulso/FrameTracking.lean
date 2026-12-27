import APulso.FrameGlobal
import APulso.TestDistance

/-! A coast with appreciable remaining discount can be followed in the
moving frame. The constant test detects attainment before we test the distance. -/

namespace APulso.Frame
open Toromi Toromi.Sobolev Toromi.TorusSeries Toromi.GlobalControl
open Toromi.Lifetime Toromi.SuccessorProcedure Set Filter MeasureTheory
noncomputable section

theorem tracking (e : Point) (hne : ∀ k : Lattice, k ≠ 0 → rate e k ≠ 0)
    {g : ℝ → State} (cg : ContinuousOn (fun x => hilbert5 (g x)) (Ici 0))
    (fin : IntegrableOn (fun r => minusOne (g r).val) (Ici 0))
    (η ε : ℝ) (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ a : State, ∀ t ∈ (flowPrefix a).attained,
      η ≤ Real.exp (-flowAction a t) →
      ∃ u : ℝ → State, u 0 = a ∧ Arc u (fun x => (moving e L g x).val) 0 t ∧
        |arcWeight u 0 t - Real.exp (-flowAction a t)| < ε ∧
        3 * minusOne ((PeriodicIVP.flow.value a t).val - (u t).val) < ε := by
  let r := min ε (η * min 1 ε)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [uniform_test e hne cg fin r hr] with L ok
  intro a t ht high
  have price := ok a t ht.1 _ stable_one
  rw [coastValue_of_live _ ht, mul_one] at price
  have low : r ≤ Real.exp (-flowAction a t) :=
    (min_le_right _ _).trans ((mul_le_of_le_one_right hη.le (min_le_left _ _)).trans high)
  obtain ⟨u,init,arc⟩ := (forcedValue_pos_iff ht.1).mp
    (show 0 < forcedValue (moving e L g) 0 t (fun _ => 1) a by
      linarith only [(abs_lt.mp price).1, low])
  rw [arc.value ht.1 init, mul_one] at price
  refine ⟨u,init,arc,price.trans_le (min_le_left _ _),?_⟩
  have dist := ok a t ht.1 _ (stable_deficit (u t))
  rw [arc.value ht.1 init, coastValue_of_live _ ht,
    show deficit (u t) (u t) = 0 by simp [deficit, minusOne, negativeRow],
    mul_zero, zero_sub, abs_neg] at dist
  have strict := ((le_abs_self _).trans_lt dist).trans_le (min_le_right ε _)
  have near := lt_of_mul_lt_mul_left (strict.trans_le
    (mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ min 1 ε))) (Real.exp_pos _).le
  unfold deficit at near
  exact lt_of_not_ge fun h => (not_le_of_gt near) (min_le_min le_rfl h)

end
end APulso.Frame
