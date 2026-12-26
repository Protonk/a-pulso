import APulso.SlowMode

/-! A one-time certificate for the direction from which a signed
first-shell reading approaches zero. -/

namespace APulso.SlowMode
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Set Filter Real
open scoped Topology
noncomputable section

variable {x : State} {s t : ℝ}

theorem radius_nn (x : State) (t : ℝ) : 0 ≤ radius x t :=
  mul_nonneg (exp_pos _).le (energy_nn _)

theorem radius_bound (live : t ∈ (flowPrefix x).attained) :
    radius x t ≤ exp (-t) * energy x := by
  have e := energy_decay live le_rfl live.1
  have h : exp (2*t) * stock x t ≤ energy x := by
    simpa [stock,PeriodicIVP.flow.initial] using e
  apply le_trans _ (mul_le_mul_of_nonneg_left h (exp_pos (-t)).le)
  rw [← mul_assoc,← exp_add,show -t+2*t = t by ring]
  exact le_rfl

/-- On crossing this threshold, every later attained observation
retains both the sign and a quantitative margin. -/
theorem retain (q : SlowMode) (live : t ∈ (flowPrefix x).attained)
    (hs : 0 ≤ s) (st : s ≤ t) :
    exp (s-t) * (q.signal x s - stock x s) ≤ q.signal x t - stock x t := by
  have e := q.lower live hs st
  rw [exp_sub,div_mul_eq_mul_div]
  apply (div_le_iff₀ (exp_pos t)).mpr
  simp only [center,radius,← mul_sub] at e
  rwa [mul_comm _ (exp t)]

theorem positive_from (q : SlowMode) (live : t ∈ (flowPrefix x).attained)
    (hs : 0 ≤ s) (st : s ≤ t) (hit : stock x s < q.signal x s) :
    stock x t < q.signal x t :=
  sub_pos.mp (lt_of_lt_of_le (mul_pos (exp_pos _) (sub_pos.mpr hit)) (q.retain live hs st))

/-- A reading with absolute error η, and any upper bound U on the
squared L² norm, can certify the sign once for the rest of the coast. -/
theorem noisy (q : SlowMode) (live : t ∈ (flowPrefix x).attained)
    (hs : 0 ≤ s) (st : s ≤ t) {y U η : ℝ} (bound : stock x s ≤ U)
    (err : |y - q.signal x s| ≤ η) (hit : U + η < y) :
    0 < q.signal x t :=
  lt_of_le_of_lt (energy_nn _) (q.positive_from live hs st (by
    linarith only [bound,(abs_le.mp err).2,hit]))

/-- Supremum of the lower ends of the certified intervals. Its meaning
as a limit below requires a global unforced evolution. -/
def amplitude (q : SlowMode) (x : State) :=
  sSup ((fun t => q.center x t - radius x t) '' Ici 0)

def Global (x : State) : Prop := ∀ t, 0 ≤ t → t ∈ (flowPrefix x).attained

theorem enclose (q : SlowMode) (live : Global x) (ht : 0 ≤ t) :
    |q.center x t - q.amplitude x| ≤ radius x t := by
  let f r := q.center x r - radius x r
  have ub : q.center x t + radius x t ∈ upperBounds (f '' Ici 0) := by
    have gap (r : ℝ) : q.center x r - radius x r ≤ q.center x r + radius x r :=
      (sub_le_self _ (radius_nn _ _)).trans (le_add_of_nonneg_right (radius_nn _ _))
    rintro _ ⟨r,hr,rfl⟩
    rcases le_total r t with h|h
    · exact (q.lower (live t ht) hr h).trans (gap t)
    exact (gap r).trans (q.upper (live r hr) ht h)
  have lo : f t ≤ q.amplitude x := le_csSup ⟨_,ub⟩ (mem_image_of_mem _ ht)
  have hi : q.amplitude x ≤ q.center x t + radius x t :=
    csSup_le ⟨f t,mem_image_of_mem _ ht⟩ ub
  unfold f at lo
  exact abs_le.mpr ⟨by linarith only [hi],by linarith only [lo]⟩

theorem radius_limit (live : Global x) : Tendsto (radius x) atTop (𝓝 0) := by
  have lim := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (energy x)
  rw [zero_mul] at lim
  exact squeeze_zero' (Eventually.of_forall (radius_nn x))
    (eventually_atTop.mpr ⟨0,fun t ht => radius_bound (live t ht)⟩) lim

theorem center_limit (q : SlowMode) (live : Global x) :
    Tendsto (q.center x) atTop (𝓝 (q.amplitude x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨0,fun t ht => by rw [Real.norm_eq_abs]; exact q.enclose live ht⟩)
    (radius_limit live)

theorem signal_limit (q : SlowMode) (live : Global x) :
    Tendsto (q.signal x) atTop (𝓝 0) := by
  have l := Real.tendsto_exp_neg_atTop_nhds_zero.mul (q.center_limit live)
  rw [zero_mul] at l
  exact l.congr (fun t => by simp only [center,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul])

/-- A nonzero positive amplitude has a finite witness. No decision
procedure for the zero case is asserted. -/
theorem positive_iff (q : SlowMode) (live : Global x) :
    0 < q.amplitude x ↔ ∃ s, 0 ≤ s ∧ stock x s < q.signal x s := by
  constructor
  · intro pos
    have lim := (q.center_limit live).sub (radius_limit live)
    rw [sub_zero] at lim
    obtain ⟨s,hs,h⟩ := ((eventually_ge_atTop (0:ℝ)).and (lim.eventually (lt_mem_nhds pos))).exists
    refine ⟨s,hs,?_⟩
    change 0 < exp s * q.signal x s - exp s * stock x s at h
    exact lt_of_mul_lt_mul_left (sub_pos.mp h) (exp_pos s).le
  rintro ⟨s,hs,h⟩
  have e := (abs_le.mp (q.enclose live hs)).2
  have p : radius x s < q.center x s := mul_lt_mul_of_pos_left h (exp_pos _)
  linarith only [e,p]

theorem opposite_amplitude (q : SlowMode) (live : Global x) :
    q.opposite.amplitude x = -q.amplitude x := by
  apply tendsto_nhds_unique (q.opposite.center_limit live)
  exact (q.center_limit live).neg.congr fun t => by simp [center,signal,sample,opposite]

theorem negative_iff (q : SlowMode) (live : Global x) :
    q.amplitude x < 0 ↔ ∃ s, 0 ≤ s ∧ q.signal x s < -stock x s := by
  have e := q.opposite.positive_iff live
  rw [q.opposite_amplitude live] at e
  simpa [signal,sample,opposite,lt_neg] using e

/-- Dido's joined lamp for the leading amplitude. -/
theorem outside_iff (q : SlowMode) (live : Global x) :
    q.amplitude x ≠ 0 ↔ ∃ s, 0 ≤ s ∧ stock x s < |q.signal x s| := by
  rw [ne_iff_lt_or_gt,q.positive_iff live,q.negative_iff live]
  simp only [lt_abs,lt_neg]
  grind

end
end APulso.SlowMode
