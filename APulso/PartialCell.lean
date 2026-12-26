import APulso.MeshHistory
import APulso.CellTrack
import APulso.MeshTrack

/-! Compare the accumulated discount at every physical time. Inside
a mesh cell the reference path still owes the current impulse. Its
discount is controlled before that impulse is delivered. -/

namespace APulso.Mesh
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set

/-- Stop at s, using the complete earlier cells and just enough of
the current coast to reach s. The error condition is local to s. -/
theorem accrued_gap {h t H F M : ℝ} {P v : ℝ → State} {f : ℝ → Coeffs}
    (p : Mesh h t) (hv : Arc v f 0 H) (data : Input f P H F)
    (mass : ∀ x ∈ Icc 0 H, wiener (v x).val ≤ M) (hi : t ≤ H)
    {b : State} (w : History (v 0) b) (eq : w.events = p.events P)
    (s : ℝ) (hs : s ∈ Icc 0 t) (small : meshError H F M h s < arcWeight v 0 s) :
    |Real.exp (-(w.accrued s)) - arcWeight v 0 s| ≤ meshError H F M h s := by
  induction p generalizing b with
  | start =>
    have zero : s = 0 := le_antisymm hs.2 hs.1
    subst s
    simp [History.accrued_zero, meshError]
  | @step c t p le width ih =>
    obtain ⟨x, u, live, prefixEq, acc⟩ := p.last_cell le width P w eq
    have time := (p.realized P u prefixEq).1
    rw [acc, History.accrued, time]
    split
    next early => exact ih (le.trans hi) u prefixEq ⟨hs.1, early⟩
    next late =>
      have cs := (not_le.mp late).le
      have upper := hs.2.trans hi
      have before := sub_le_sub_right hs.2 c
      have attained : s-c ∈ (flowPrefix x).attained :=
        (exactWeight x).live_prefix (sub_nonneg.mpr cs) before live
      have part := hv.track_segment data mass p.nonneg le_rfl p.nonneg cs upper upper
        (before.trans width)
      rw [offset_left] at part
      have path := (p.track hv data mass (le.trans hi)).append part
      rw [hv.weight_mul le_rfl p.nonneg cs upper, meshError_join] at path
      obtain ⟨y, q, events, close⟩ := path.exact_start small
      have same : (u.coast (s-c) attained).events = q.events := by
        rw [History.events, prefixEq, events]
      have action := ((u.coast (s-c) attained).events_inj q same).2
      rw [History.action] at action
      rw [min_eq_left before, action]
      exact (le_add_of_nonneg_right (mul_nonneg path.pos.le
        (mul_nonneg (by norm_num) (minusOne_nonneg _)))).trans close

end APulso.Mesh
