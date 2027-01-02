import APulso.LastLevel
import APulso.SlowMode

/-! The scalar step in the prepared projection argument. Control of the
right derivative is needed only near the opening value. A small final
drop then certifies a two-sided time estimate, even if the reader had
no information about intermediate readings. -/

namespace APulso.OpeningReading
open Set Real

variable {b v : ℝ → ℝ} {t η lo hi : ℝ}

/-- Below the threshold at the last observation, we can use the
local rate bounds for the entire interval. -/
theorem elapsed (ht : 0 ≤ t) (ct : ContinuousOn b (Icc 0 t))
    (db : ∀ x ∈ Ico 0 t, HasDerivWithinAt b (v x) (Ici x) x)
    (start : b 0 = 0) (pos : 0 < lo)
    (band : ∀ x ∈ Ico 0 t, b x ≤ η → v x ∈ Icc lo hi)
    (small : b t < η) : b t ∈ Icc (lo*t) (hi*t) := by
  have below (x : ℝ) (hx : x ∈ Icc 0 t) : b x ≤ η := by
    by_contra! above
    obtain ⟨r,hr,eq,tail⟩ := Brocot.last_level hx.2
      (ct.neg.mono (Icc_subset_Icc_left hx.1)) (neg_le_neg above.le) (neg_le_neg small.le)
    have nr := hx.1.trans hr.1
    have falling := SlowMode.decrease hr.2 (ct.neg.mono (Icc_subset_Icc_left nr))
      (fun y hy => (db y ⟨nr.trans hy.1,hy.2⟩).neg)
      (fun y hy => neg_nonpos.mpr (pos.le.trans
        (band y ⟨nr.trans hy.1,hy.2⟩ (neg_le_neg_iff.mp (tail y ⟨hy.1,hy.2.le⟩))).1))
    change -b t ≤ -b r at falling
    change -b r = -η at eq
    linarith
  have slope (a x : ℝ) : HasDerivWithinAt (fun z => a*z) a (Ici x) x := by
    simpa using ((hasDerivAt_id' x).const_mul a).hasDerivWithinAt (s := Ici x)
  constructor
  · exact image_le_of_deriv_right_le_deriv_boundary (f := fun x => lo*x) (by fun_prop)
      (fun x _ => slope lo x) (by simp [start]) ct db
      (fun x hx => (band x hx (below x ⟨hx.1,hx.2.le⟩)).1) (right_mem_Icc.mpr ht)
  · exact image_le_of_deriv_right_le_deriv_boundary ct db (B := fun x => hi*x)
      (by simp [start]) (by fun_prop) (fun x _ => slope hi x)
      (fun x hx => (band x hx (below x ⟨hx.1,hx.2.le⟩)).2) (right_mem_Icc.mpr ht)

/-- The estimate supplied by integration by parts gives a permanent
strict difference, and relative precision set at the opening. -/
theorem projection {D C R ε : ℝ} (ht : 0 < t) (ct : ContinuousOn b (Icc 0 t))
    (db : ∀ x ∈ Ico 0 t, HasDerivWithinAt b (v x) (Ici x) x)
    (start : b 0 = 0) (d : 0 < D) (c : 0 ≤ C) (e : ε < 1) (cut : 0 < η)
    (cert : C * √(R + 2*η) < ε*D)
    (estimate : ∀ x ∈ Ico 0 t, |v x - D| ≤ C * √(R + 2*b x)) :
    0 < b t ∧ (b t < η → b t ∈ Icc ((1-ε)*D*t) ((1+ε)*D*t)) := by
  have pos := mul_pos (sub_pos.mpr e) d
  have close : b t < η → b t ∈ Icc ((1-ε)*D*t) ((1+ε)*D*t) := by
    apply elapsed ht.le ct db start pos
    intro x hx near
    have step := (estimate x hx).trans (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (show R + 2*b x ≤ R + 2*η by linarith)) c)
    obtain ⟨l,r⟩ := abs_le.mp (step.trans cert.le)
    constructor <;> linarith
  refine ⟨?_, close⟩
  rcases lt_or_ge (b t) η with h|h
  · exact (mul_pos pos ht).trans_le (close h).1
  · exact cut.trans_le h

end APulso.OpeningReading
