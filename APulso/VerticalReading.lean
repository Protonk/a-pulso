import APulso.ReadingOrder
import APulso.Vertical

/-! A vertical excess is rowwise orthogonal to a horizontal velocity.
On a planar unforced background this order persists to every common
attained time. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set
noncomputable section

variable {a b : State}

theorem vertical_norm_sq (flat : ∀ k, b.val k 2 = 0)
    (gap : Vertical (a.val - b.val)) (k : Sobolev.Lattice) :
    ‖a.val k‖^2 = ‖b.val k‖^2 + ‖a.val k - b.val k‖^2 := by
  have x : a.val k 0 = b.val k 0 := sub_eq_zero.mp (gap.first k)
  have y : a.val k 1 = b.val k 1 := sub_eq_zero.mp (gap.second k)
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, x, y, flat]

private theorem row_le (flat : ∀ k, b.val k 2 = 0)
    (gap : Vertical (a.val - b.val)) (k : Sobolev.Lattice) : ‖b.val k‖ ≤ ‖a.val k‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), vertical_norm_sq flat gap]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem mass_sum (a : State) : Summable (fun k => ‖a.val k‖) :=
  (summable_masses a.property.1.1
    (lower_order a.property.1.1 (by decide : 3 ≤ 5) a.property.2)).2.1

theorem wiener_le_of_vertical (flat : ∀ k, b.val k 2 = 0)
    (gap : Vertical (a.val - b.val)) : wiener b.val ≤ wiener a.val :=
  (mass_sum b).tsum_le_tsum (row_le flat gap) (mass_sum a)

theorem wiener_lt_of_vertical (flat : ∀ k, b.val k 2 = 0)
    (gap : Vertical (a.val - b.val)) (ne : a ≠ b) : wiener b.val < wiener a.val := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (show a.val ≠ b.val from fun h => ne (Subtype.ext h))
  have lt : ‖b.val k‖ < ‖a.val k‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), vertical_norm_sq flat gap]
    exact lt_add_of_pos_right _ (sq_pos_of_pos (norm_sub_pos_iff.mpr hk))
  exact (mass_sum b).tsum_lt_tsum (row_le flat gap) lt (mass_sum a)

theorem Arc.of_coast {t : ℝ} (live : t ∈ (flowPrefix a).attained) :
    Arc (PeriodicIVP.flow.value a) (fun _ => 0) 0 t := by
  refine ⟨PeriodicIVP.flow.continuous3 a t live.1 live.2, ?_⟩
  intro x hx k
  simpa only [Pi.zero_apply, add_zero] using OpeningWeight.coefficient_right
    PeriodicIVP.flow a k hx.1 (fun n hn => hx.2.trans (live.2 n hn))

/-- The vertical excess persists along the common future. It suffices
to have a nonzero excess at the opening time. -/
theorem observable_lt_of_vertical (hb : 0 < observable b)
    (plane : ∀ t, t ∈ (flowPrefix b).attained → ∀ k : Sobolev.Lattice,
      k.2.2 ≠ 0 → (PeriodicIVP.flow.value b t).val k = 0)
    (flat : ∀ t, t ∈ (flowPrefix b).attained → ∀ k, (PeriodicIVP.flow.value b t).val k 2 = 0)
    (gap : Vertical (a.val - b.val)) (ne : a ≠ b) : observable a < observable b := by
  have init : ∀ k, b.val k 2 = 0 := by
    simpa only [PeriodicIVP.flow.initial] using flat 0 (flowPrefix b).zero_mem
  apply observable_lt_of_wiener hb _ (wiener_lt_of_vertical init gap ne)
  intro t ta tb
  apply wiener_le_of_vertical (flat t tb)
  exact (Arc.of_coast ta).vertical_difference (Arc.of_coast tb)
    (fun x hx => plane x ((exactWeight b).live_prefix hx.1 hx.2 tb))
    (fun _ _ => Vertical.zero.sub Vertical.zero)
    (by simpa only [PeriodicIVP.flow.initial] using gap) t (right_mem_Icc.mpr ta.1)

end
end APulso
