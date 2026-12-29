import APulso.Tests

/-! Pass a short comparison between positive readings to an unconditional
bound. The maximum of a tilted reading on a segment detects a violation
strictly inside the positive set, even if a run at an endpoint failed. -/

namespace APulso.QuarterSegment
open Toromi Toromi.GlobalControl Toromi.Lifetime Toromi.SuccessorProcedure
open Toromi.PeriodicStability Set Filter
open scoped Topology
noncomputable section

/-- The straight line from b to a in the real space of admissible data. -/
private def line (a b : State) (t : ℝ) : State :=
  Primitive.decode (Primitive.encode b + t • (Primitive.encode a - Primitive.encode b))

private theorem line_val (a b : State) (t : ℝ) :
    (line a b t).val = b.val + t • (a.val - b.val) := by
  funext k
  change Primitive.read k _ = _
  rw [map_add, map_smul, map_sub, Primitive.read_encode, Primitive.read_encode]
  rfl

private theorem length (a b : State) (t r : ℝ) :
    minusOne ((line a b t).val - (line a b r).val) = |t-r| * minusOne (a.val - b.val) := by
  rw [line_val, line_val, add_sub_add_left_eq_sub, ← sub_smul]
  unfold minusOne
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by
    rw [negativeRow, negativeRow, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_left_comm]

/-- Only comparisons with a positive reading at both ends are needed. -/
def Close (φ : State → ℝ) : Prop :=
  ∀ (a b : State) (η : ℝ), η ∈ Ioo (0:ℝ) 1 → 0 < φ a → 0 < φ b →
    3 * minusOne (a.val - b.val) < φ a →
    minusOne (a.val - b.val) ≤ η * φ a →
    (φ a) ^ ((1:ℝ)/4) - (φ b) ^ ((1:ℝ)/4) ≤
      2 * Real.exp (η/2) / (1-η) * minusOne (a.val - b.val)

private theorem one_sided {φ : State → ℝ} (stable : StableTest φ) (near : Close φ)
    (a b : State) :
    (φ a) ^ ((1:ℝ)/4) - (φ b) ^ ((1:ℝ)/4) ≤ 2 * minusOne (a.val - b.val) := by
  let D := minusOne (a.val - b.val)
  have hn : 0 ≤ D := minusOne_nonneg _
  let q (r : ℝ) := φ (line a b r)
  have cq : Continuous q := by
    have lip : LipschitzWith ⟨3*D,by positivity⟩ q := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq,Real.dist_eq]
      have h := stable.lip (line a b x) (line a b y)
      rw [length] at h
      exact h.trans_eq (show 3 * (|x-y| * D) = 3*D * |x-y| by ring)
    exact lip.continuous
  let f (r : ℝ) := (q r) ^ ((1:ℝ)/4)
  have cf : Continuous f := cq.rpow_const fun _ => Or.inr (by norm_num)
  have first : line a b 0 = b := Subtype.ext (by simp [line_val])
  have last : line a b 1 = a := Subtype.ext (by simp [line_val])
  change _ ≤ 2 * D
  suffices f 1 - f 0 ≤ 2 * D by simpa only [f,q,first,last] using this
  by_contra! bad
  obtain ⟨L,lo,hi⟩ := exists_between bad
  let slope (η : ℝ) := 2 * Real.exp (η/2) / (1-η)
  have cs : ContinuousAt (fun η => slope η * D) 0 := by
    unfold slope
    fun_prop (disch := norm_num)
  have room : ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧ slope η * D < L := by
    have gap := cs.eventually_lt (continuousAt_const (y := L)) (by simpa [slope] using lo)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds gap] with η e h g
    exact ⟨⟨e,h⟩,g⟩
  obtain ⟨η,hη,cheap⟩ := room.exists
  let tilt (r : ℝ) := f r - L*r
  have ct : Continuous tilt := cf.sub (continuous_const.mul continuous_id)
  obtain ⟨t,ht,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) ct.continuousOn
  have high : f 0 < f t - L*t := by
    have g : f 0 < tilt 1 := by unfold tilt; linarith only [hi]
    exact g.trans_le (top (right_mem_Icc.mpr zero_le_one))
  have pt : 0 < t := lt_of_le_of_ne ht.1 (by intro eq; rw [← eq] at high; simp at high)
  have live : 0 < q t := by
    apply lt_of_le_of_ne (stable.range _).1
    intro eq
    have nn : 0 ≤ f 0 := Real.rpow_nonneg (stable.range _).1 _
    have z : f t = 0 := by
      change (φ (line a b t)) ^ ((1:ℝ)/4) = 0
      rw [← eq, Real.zero_rpow (by norm_num)]
    have pl : 0 < L := lt_of_le_of_lt (by positivity) lo
    linarith only [high,z,nn,mul_pos pl pt]
  have left : ∀ᶠ r in 𝓝[<] t, 0 < r ∧ r < t ∧ 0 < q r ∧
      3 * (|t-r| * D) < q t ∧ |t-r| * D < η * q t := by
    have small : ContinuousAt (fun r => |t-r| * D) t := by fun_prop
    have h₁ := (continuousAt_const.mul small).eventually_lt
      (continuousAt_const (y := q t)) (show 3 * (|t-t| * D) < q t by simpa)
    have h₂ := small.eventually_lt (continuousAt_const (y := η * q t))
      (by simpa using mul_pos hη.1 live)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds pt),
      mem_nhdsWithin_of_mem_nhds (cq.continuousAt.eventually (lt_mem_nhds live)),
      mem_nhdsWithin_of_mem_nhds h₁, mem_nhdsWithin_of_mem_nhds h₂] with r hr p l u v
    exact ⟨p,hr,l,u,v⟩
  obtain ⟨r,pr,rt,hr,small,cap⟩ := left.exists
  have cmp := near (line a b t) (line a b r) η hη live hr
    (by rw [length]; exact small) (by rw [length]; exact cap.le)
  rw [length, abs_of_pos (sub_pos.mpr rt)] at cmp
  have strict : f t - f r < L * (t-r) :=
    cmp.trans_lt (lt_of_eq_of_lt (by unfold slope; ring)
      (mul_lt_mul_of_pos_right cheap (sub_pos.mpr rt)))
  have hi' : f r - L*r ≤ f t - L*t := top (show r ∈ Icc (0:ℝ) 1 from ⟨pr.le,rt.le.trans ht.2⟩)
  linarith only [hi',strict]

theorem bound {φ : State → ℝ} (stable : StableTest φ) (near : Close φ) (a b : State) :
    |(φ a) ^ ((1:ℝ)/4) - (φ b) ^ ((1:ℝ)/4)| ≤ 2 * minusOne (a.val - b.val) := by
  refine abs_sub_le_iff.mpr ⟨one_sided stable near a b,?_⟩
  rw [minusOne_sub_rev]
  exact one_sided stable near b a

end
end APulso.QuarterSegment
