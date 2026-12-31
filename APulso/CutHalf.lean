import APulso.CutShort

/-! The third date may depend on the second date and on the tolerance.
A charge against the decrease of the square root of the remaining
duration permits even an arbitrarily short advance. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure
open TerminalRows TerminalJoin Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {u g : ℝ → State} {s T r t b K : ℝ} {f : ℝ → ℝ → ℝ}

/-- Every late start admits a sufficiently cheap closing date at or
beyond the midpoint. There is no requirement that these choices agree. -/
def AfterHalf (T : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T,
    ∃ b ∈ Ico ((T+t)/2) T, f t b ≤ ε * Real.sqrt (T-t)

/-- The two square roots are taken before subtraction. No minimum
advance is imposed on the closing date. -/
def RootDrop (T : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T,
    ∃ b ∈ Ioo t T, f t b ≤ ε * (Real.sqrt (T-t) - Real.sqrt (T-b))

theorem half_of_short (hr : r < T) (test : Short r T f) :
    Small T (fun t => f t ((T+t)/2)) := by
  intro ε pos
  obtain ⟨δ,hδ,bound⟩ := test ε pos
  filter_upwards [Ioo_mem_nhdsLT hr, Ioo_mem_nhdsLT (sub_lt_self T hδ)] with t ht near
  have step : t < (T+t)/2 := by linarith only [ht.2]
  have last : (T+t)/2 < T := by linarith only [ht.2]
  exact (bound t _ ht.1 step last (by linarith only [last,near.1])).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right last.le _)) pos.le)

theorem after_half_of_half (test : Small T (fun t => f t ((T+t)/2))) : AfterHalf T f := by
  intro ε pos
  filter_upwards [test ε pos, self_mem_nhdsWithin] with t small ht
  exact ⟨_,left_mem_Ico.mpr (show (T+t)/2 < T by linarith only [show t < T from ht]),small⟩

theorem root_drop_of_after_half (test : AfterHalf T f) : RootDrop T f := by
  intro ε pos
  filter_upwards [test (ε/4) (by positivity),self_mem_nhdsWithin] with t choice ht
  obtain ⟨b,hb,cheap⟩ := choice
  have lt : t < T := ht
  have root : Real.sqrt (T-b) ≤ 3/4 * Real.sqrt (T-t) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr lt.le)]
    linarith only [lt,hb.1]
  refine ⟨b,⟨by linarith only [lt,hb.1],hb.2⟩,?_⟩
  linarith only [cheap,mul_le_mul_of_nonneg_left root pos.le]

/-- A maximum before T would be exceeded at the chosen later date.
The estimate applies to a continuous finite sum, even when the infinite
sum has no continuous extension with value zero at T. -/
private theorem step_max {Y : ℝ → ℝ} {a ε : ℝ} (aT : a < T) (pos : 0 < ε)
    (ct : ContinuousOn Y (Icc a T)) (last : Y T = 0)
    (step : ∀ t ∈ Ico a T, ∃ b ∈ Ioo t T,
      Y t ≤ ε/2 * (Real.sqrt (T-t) - Real.sqrt (T-b)) + Y b) :
    Y a ≤ ε * Real.sqrt (T-a) := by
  let Z (t : ℝ) := Y t - ε * Real.sqrt (T-t)
  have cZ : ContinuousOn Z (Icc a T) := ct.sub (by fun_prop)
  obtain ⟨t,ht,peak⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr aT.le) cZ
  rcases ht.2.eq_or_lt with eq | lt
  · have bound : Z a ≤ Z t := peak (left_mem_Icc.mpr aT.le)
    rw [eq] at bound
    simpa [Z,last,sub_nonpos] using bound
  obtain ⟨b,hb,cheap⟩ := step t ⟨ht.1,lt⟩
  have bound : Z b ≤ Z t := peak ⟨ht.1.trans hb.1.le,hb.2.le⟩
  have drop := Real.sqrt_lt_sqrt (sub_nonneg.mpr hb.2.le) (sub_lt_sub_left hb.1 T)
  unfold Z at bound
  linarith only [bound,cheap,mul_lt_mul_of_pos_left drop pos]

private def partialAbs (u : ℝ → State) (T : ℝ) (F : Finset Lattice) (t : ℝ) : ℝ :=
  ∑ p ∈ F, |∫ q in t..T, out (u q) {p}|

private theorem partial_cont (h : Run u g s T) (ht : t ∈ Ico s T) (F : Finset Lattice) :
    ContinuousOn (partialAbs u T F) (Icc t T) := by
  apply continuousOn_finsetSum
  intro p _
  have c := intervalIntegral.continuousOn_primitive_interval' (integrable h ht {p}) right_mem_uIcc
  rw [uIcc_of_le ht.2.le] at c
  apply c.abs.congr
  intro y _
  dsimp only
  rw [intervalIntegral.integral_symm, abs_neg]

private theorem partial_step (h : Run u g s T) (st : s ≤ t) (tb : t < b) (bt : b < T)
    (F : Finset Lattice) :
    partialAbs u T F t ≤ 2 * score u t b + partialAbs u T F b := by
  refine le_trans ?_ (add_le_add (attained_abs_finite h st tb bt F) le_rfl)
  unfold partialAbs
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← work_split h ⟨st,tb.trans bt⟩ ⟨tb.le,bt⟩ p]
  exact abs_add_le _ _

/-- One fixed tolerance suffices in the finite maximum argument.
The closing date may depend on the starting date. -/
theorem totalAbs_of_score_drop (h : Run u g s T) {η : ℝ} (pos : 0 < η)
    (test : ∀ᶠ t in 𝓝[<] T, ∃ b ∈ Ioo t T,
      2 * score u t b ≤ η/2 * (Real.sqrt (T-t) - Real.sqrt (T-b))) :
    ∀ᶠ t in 𝓝[<] T, totalAbs u T t ≤ η * Real.sqrt (T-t) := by
  obtain ⟨a,aT,good⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp test
  filter_upwards [Ico_mem_nhdsLT h.lt, Ico_mem_nhdsLT aT] with t st ht
  apply Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
  intro F
  refine step_max (Y := partialAbs u T F) ht.2 pos (partial_cont h st F)
    (by simp [partialAbs]) ?_
  intro x hx
  obtain ⟨b,hb,cheap⟩ := good (show x ∈ Ico a T from ⟨ht.1.trans hx.1,hx.2⟩)
  exact ⟨b,hb,(partial_step h (st.1.trans hx.1) hb.1 hb.2 F).trans (add_le_add cheap le_rfl)⟩

/-- The linear shortfall is small compared with the decrease of the
square root, uniformly in the chosen step. -/
theorem small_of_root_drop (h : Run u g s T) (hr : r ∈ Ico s T) (hK : 0 ≤ K)
    (upper : ∀ t b, r < t → t < b → b < T → score u t b ≤ f t b + K * (b-t))
    (test : RootDrop T f) : Small T (totalAbs u T) := by
  intro ε pos
  have small : 0 < ε/8 := by positivity
  have lim : Tendsto (fun t => 2*K * Real.sqrt (T-t)) (𝓝[<] T) (𝓝 0) := by
    have idt : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    simpa using (idt.const_sub T).sqrt.const_mul (2*K)
  apply totalAbs_of_score_drop h pos
  filter_upwards [Ioo_mem_nhdsLT hr.2, test _ small, lim.eventually (gt_mem_nhds small)]
    with x hx choice lin
  obtain ⟨b,hb,cheap⟩ := choice
  have drop := Real.sqrt_le_sqrt (sub_le_sub_left hb.1.le T)
  have bound : K*(Real.sqrt (T-x)+Real.sqrt (T-b)) ≤ ε/8 := by
    linarith only [le_of_lt lin,mul_le_mul_of_nonneg_left drop hK]
  have fee := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr drop)
  rw [mul_assoc K, ← sq_sub_sq, Real.sq_sqrt (sub_nonneg.mpr hx.2.le),
    Real.sq_sqrt (sub_nonneg.mpr hb.2.le), sub_sub_sub_cancel_left] at fee
  refine ⟨b,hb,?_⟩
  linarith only [upper x b hx.1 hb.1 hb.2,cheap,fee]

/-- A reading that misses at most a linear part of the attained score
can be checked on just one sufficiently long interval at each late start.
The choice may vary with the tolerance. -/
theorem small_of_after_half (h : Run u g s T) (hr : r ∈ Ico s T) (hK : 0 ≤ K)
    (upper : ∀ t b, r < t → t < b → b < T → score u t b ≤ f t b + K * (b-t))
    (test : AfterHalf T f) : Small T (totalAbs u T) :=
  small_of_root_drop h hr hK upper (root_drop_of_after_half test)

/-- In particular the third date can always be the midpoint. -/
theorem small_of_half (h : Run u g s T) (hr : r ∈ Ico s T) (hK : 0 ≤ K)
    (upper : ∀ t b, r < t → t < b → b < T → score u t b ≤ f t b + K * (b-t))
    (test : Small T (fun t => f t ((T+t)/2))) : Small T (totalAbs u T) :=
  small_of_after_half h hr hK upper (after_half_of_half test)

/-- With no lower bound on how far to advance, every motion can
supply a cheap closing date, even relative to the shorter duration. -/
theorem short_step (h : Run u g s T) (ht : t ∈ Ioo s T) {ε : ℝ} (pos : 0 < ε) :
    ∃ b ∈ Ioo t ((T+t)/2), score u t b ≤ ε * Real.sqrt (b-t) := by
  let a := (T+t)/2
  have ta : t < a := by unfold a; linarith only [ht.2]
  have ha : a ∈ Ioo s T := ⟨ht.1.trans ta, by unfold a; linarith only [ht.2]⟩
  have join : Joins u g s a := ⟨u,fun _ _ => rfl,h.arc a ⟨ha.1.le,ha.2⟩⟩
  have test : Short s a (score u) :=
    short_of_joins (attained_prefix h ha) ⟨le_rfl,ha.1⟩ (fun _ _ _ _ _ => le_rfl) join
  obtain ⟨δ,hδ,close⟩ := test ε pos
  obtain ⟨b,tb,lt⟩ := exists_between (lt_min ta (lt_add_of_pos_right t hδ))
  obtain ⟨ba,low⟩ := lt_min_iff.mp lt
  exact ⟨b,⟨tb,ba⟩,close t b ht.1 tb ba (by linarith only [low])⟩

end
end APulso.CutFlow
