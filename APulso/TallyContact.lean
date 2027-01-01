import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose two logarithmic scales for a score envelope. The first
visit to a level of the normalized score gives an actual short
interval. A failed balance at such visits strictly improves a lower
bound for the ratio of the log score to the log duration. -/

namespace APulso.CutFlow
open Set

private structure ContactBounds (f : ℝ → ℝ) (r : ℝ) : Prop where
  start : 0 < r
  pos : ∀ n, r ≤ n → 0 < f n
  mono : MonotoneOn f (Ici r)
  slope : MonotoneOn (fun n => n / 2 - f n) (Ici r)
  half : ∀ n, r ≤ n → f n ≤ n / 2

private def ContactOrBound (f : ℝ → ℝ) (r n : ℝ) : Prop :=
  (∀ m ∈ Ico r n, m / 2 - f m < n / 2 - f n) ∨
    BddAbove ((fun m => m / 2 - f m) '' Ici r)

variable {f : ℝ → ℝ} {r : ℝ}

private theorem ContactBounds.cont (h : ContactBounds f r) :
    ContinuousOn f (Ici r) := by
  refine Metric.continuousOn_iff.mpr fun y hy ε he => ⟨ε,he,fun x hx hxy => ?_⟩
  rw [Real.dist_eq, abs_lt] at hxy ⊢
  rcases le_total x y with xy | yx
  · have hi := h.slope hx hy xy
    dsimp at hi
    constructor <;> linarith only [hi,h.mono hx hy xy,hxy,he]
  · have hi := h.slope hy hx yx
    dsimp at hi
    constructor <;> linarith only [hi,h.mono hy hx yx,hxy,he]

private theorem ContactBounds.balance (h : ContactBounds f r) {n : ℝ} (hn : 5*r ≤ n) :
    ∃ p : ℝ, r ≤ p ∧ n ≤ 5*p ∧ 2*p ≤ n ∧
      n - f n = 5*p/2 - 3*f (2*p)/2 := by
  have rn : r ≤ n := by linarith [h.start]
  have fc : ContinuousOn (fun p => f (2*p)) (Icc (n/5) (n/2)) :=
    h.cont.comp (continuousOn_const.mul continuousOn_id) fun p hp =>
      show r ≤ 2*p by linarith [hp.1,h.start]
  have c : ContinuousOn (fun p => 5*p/2 - 3*f (2*p)/2) (Icc (n/5) (n/2)) :=
    ((continuousOn_const.mul continuousOn_id).div_const _).sub
      ((continuousOn_const.mul fc).div_const _)
  have low : 5*(n/5)/2 - 3*f (2*(n/5))/2 ≤ n - f n := by
    linarith [h.half n rn, h.pos (2*(n/5)) (by linarith [h.start])]
  have high : n - f n ≤ 5*(n/2)/2 - 3*f (2*(n/2))/2 := by
    rw [show 2*(n/2) = n by ring]
    linarith [h.half n rn]
  obtain ⟨p,hp,eq⟩ := intermediate_value_Icc (by linarith [h.start]) c
    (show n - f n ∈ Icc _ _ from ⟨low,high⟩)
  exact ⟨p,by linarith [hp.1],by linarith [hp.1],by linarith [hp.2],eq.symm⟩

/-- On a flat stretch of the normalized score, the first point has
the smallest ratio. When the score is bounded we may use every point. -/
private theorem ContactBounds.earlier (h : ContactBounds f r) {s : ℝ} (rs : r ≤ s) :
    ∃ t : ℝ, s ≤ t ∧ ∀ n ≥ t, ∃ m ∈ Icc s n, f m / m ≤ f n / n ∧
      ContactOrBound f r m := by
  let L (x : ℝ) := x / 2 - f x
  by_cases hb : BddAbove (L '' Ici r)
  · exact ⟨s,le_rfl,fun n hn => ⟨n,right_mem_Icc.mpr hn,le_rfl,.inr hb⟩⟩
  obtain ⟨_,⟨t,ht,rfl⟩,st⟩ := not_bddAbove_iff.mp hb (L s)
  have ts : s ≤ t := le_of_not_gt fun lt => st.not_ge (h.slope ht rs lt.le)
  refine ⟨t,ts,fun n hn => ?_⟩
  have rn : r ≤ n := rs.trans (ts.trans hn)
  have c : ContinuousOn L (Icc r n) :=
    (continuousOn_id.div_const _).sub (h.cont.mono Icc_subset_Ici_self)
  have compact := c.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc (L n)
  obtain ⟨m,first⟩ := compact.exists_isLeast
    ⟨n,right_mem_Icc.mpr rn,show L n ≤ L n from le_rfl⟩
  have hm := first.1.1
  have hit : L n ≤ L m := first.1.2
  have sm : s ≤ m := le_of_not_gt fun lt =>
    st.not_ge (((h.slope ht rn hn).trans hit).trans (h.slope hm.1 rs lt.le))
  refine ⟨m,⟨sm,hm.2⟩,?_,.inl (fun x hx => ?_)⟩
  · apply (div_le_div_iff₀ (h.start.trans_le hm.1) (h.start.trans_le rn)).mpr
    have eq := hit.antisymm (h.slope hm.1 rn hm.2)
    have ls : 0 ≤ L n := sub_nonneg.mpr (h.half n rn)
    have key := mul_le_mul_of_nonneg_left hm.2 ls
    dsimp [L] at eq key
    nlinarith only [key,congrArg (fun z => z*n) eq]
  · have eq := hit.antisymm (h.slope hm.1 rn hm.2)
    change L x < L m
    rw [← eq]
    exact lt_of_not_ge fun le => hx.2.not_ge
      (first.2 ⟨⟨hx.1,hx.2.le.trans hm.2⟩,le⟩)

/-- A failed balance gains a cubic amount in the lower ratio. Only
the three points p, 2p and 2p - f(p)/2 are used. -/
private theorem ContactBounds.gain (h : ContactBounds f r) {a k n p : ℝ}
    (ha : 0 < a) (ah : a ≤ 1/2) (rk : r ≤ k)
    (kp : k ≤ p) (np : n ≤ 5*p) (pn : 2*p ≤ n)
    (bal : n - f n = 5*p/2 - 3*f (2*p)/2)
    (fail : f (2*p - f p/2) + f p/2 < f n)
    (low : ∀ x ∈ Icc k n, a ≤ f x / x) :
    a + a^3/10 < f n / n := by
  have pp := h.start.trans_le (rk.trans kp)
  have lb (x : ℝ) (kx : k ≤ x) (xn : x ≤ n) :=
    (le_div_iff₀ (h.start.trans_le (rk.trans kx))).mp (low x ⟨kx,xn⟩)
  have v := lb p kp (by linarith)
  have u := lb (2*p) (by linarith) pn
  have w := lb (2*p - f p/2) (by linarith [h.half p (rk.trans kp)])
    (by linarith [h.pos p (rk.trans kp)])
  have a1 : 0 < 1 - a := by linarith
  apply (lt_div_iff₀ (show 0 < n by linarith)).mpr
  linarith only [mul_lt_mul_of_pos_left fail a1,
    mul_le_mul_of_nonneg_left w a1.le,
    mul_le_mul_of_nonneg_left v (sq_nonneg (1-a)),
    mul_le_mul_of_nonneg_left u ha.le,
    congrArg (fun x => a*x) bal,
    mul_le_mul_of_nonneg_left np (pow_nonneg ha.le 3)]

/-- A strict improvement at every sufficiently late point would first
give a positive lower bound by compact minimization, then raise it
repeatedly past one half. -/
private theorem ContactBounds.no_gain (h : ContactBounds f r)
    (raise : ∀ k ≥ r, ∃ t ≥ k, ∀ n ≥ t, ∀ a : ℝ, 0 < a →
      (∀ x ∈ Icc k n, a ≤ f x / x) → a + a^3/10 < f n / n) : False := by
  have minOn (n : ℝ) (rn : r ≤ n) :
      ∃ y ∈ Icc r n, ∀ x ∈ Icc r n, f y / y ≤ f x / x := by
    have c : ContinuousOn (fun x => f x / x) (Icc r n) :=
      (h.cont.mono Icc_subset_Ici_self).div continuousOn_id
        (fun _ hx => (h.start.trans_le hx.1).ne')
    obtain ⟨y,hy,least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr rn) c
    exact ⟨y,hy,fun _ hx => least hx⟩
  obtain ⟨t,rt,up⟩ := raise r le_rfl
  obtain ⟨z,hz,first⟩ := minOn t rt
  let c := f z / z
  have cp : 0 < c := div_pos (h.pos z hz.1) (h.start.trans_le hz.1)
  have lower (n : ℝ) (rn : r ≤ n) : c ≤ f n / n := by
    obtain ⟨y,hy,least⟩ := minOn n rn
    have yt : y ≤ t := by
      by_contra! ty
      have yp := div_pos (h.pos y hy.1) (h.start.trans_le hy.1)
      have more := up y ty.le _ yp (fun x hx => least x ⟨hx.1,hx.2.trans hy.2⟩)
      linarith only [more,pow_pos yp 3]
    exact (first y ⟨hy.1,yt⟩).trans (least n (right_mem_Icc.mpr rn))
  let δ := c^3/10
  have dp : 0 < δ := by unfold δ; positivity
  have step (j : ℕ) : ∃ k ≥ r, ∀ n ≥ k, c + j*δ ≤ f n / n := by
    induction j with
    | zero => exact ⟨r,le_rfl,by simpa using lower⟩
    | succ j ih =>
      obtain ⟨k,rk,low⟩ := ih
      obtain ⟨s,ks,raiseAt⟩ := raise k rk
      refine ⟨s,rk.trans ks,fun n sn => ?_⟩
      have cj : c ≤ c + j*δ := le_add_of_nonneg_right (by positivity)
      have more := raiseAt n sn _ (cp.trans_le cj) (fun x hx => low x hx.1)
      have gain : δ ≤ (c + j*δ)^3/10 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ cp.le cj 3) (by norm_num)
      rw [Nat.cast_succ]
      linarith only [more,gain]
  obtain ⟨j,hj⟩ := exists_nat_gt ((1/2-c)/δ)
  obtain ⟨k,rk,low⟩ := step j
  have upper := (div_le_iff₀ (h.start.trans_le rk)).mpr
    (show f k ≤ 1/2*k by linarith only [h.half k rk])
  linarith only [(div_lt_iff₀ dp).mp hj,low k le_rfl,upper]

/-- At arbitrarily late scales the balance and the score comparison
hold together. For an unbounded normalized score we can insist on
the first visit to its level. -/
theorem tally_contact {n₀ : ℝ} (hn₀ : 0 < n₀) (hpos : ∀ n, n₀ ≤ n → 0 < f n)
    (hmono : MonotoneOn f (Ici n₀))
    (hslope : MonotoneOn (fun n => n / 2 - f n) (Ici n₀))
    (hhalf : ∀ n, n₀ ≤ n → f n ≤ n / 2) (N : ℝ) :
    ∃ n p : ℝ, N ≤ n ∧ n₀ ≤ p ∧ n ≤ 5*p ∧ 2*p ≤ n ∧
      n - f n = 5*p/2 - 3*f (2*p)/2 ∧ f n ≤ f (2*p - f p/2) + f p/2 ∧
      ((∀ m ∈ Ico n₀ n, m / 2 - f m < n / 2 - f n) ∨
        BddAbove ((fun m => m / 2 - f m) '' Ici n₀)) := by
  have h : ContactBounds f n₀ := ⟨hn₀,hpos,hmono,hslope,hhalf⟩
  by_contra bad
  apply h.no_gain
  intro k rk
  have ks : k ≤ max N (5*k) := le_max_of_le_right (by linarith)
  obtain ⟨t,st,back⟩ := h.earlier (rk.trans ks)
  refine ⟨t,ks.trans st,fun n tn a ha low => ?_⟩
  obtain ⟨m,hm,small,contact⟩ := back n tn
  obtain ⟨Nm,km⟩ := max_le_iff.mp hm.1
  have rm := rk.trans (ks.trans hm.1)
  obtain ⟨p,rp,mp,pm,bal⟩ := h.balance (n := m) (by linarith)
  have fail : f (2*p - f p/2) + f p/2 < f m :=
    lt_of_not_ge fun good => bad ⟨m,p,Nm,rp,mp,pm,bal,good,contact⟩
  have ah := (low m ⟨ks.trans hm.1,hm.2⟩).trans
    ((div_le_iff₀ (hn₀.trans_le rm)).mpr (show f m ≤ 1/2*m by linarith [hhalf m rm]))
  exact (h.gain ha ah rk (by linarith) mp pm bal fail
    (fun x hx => low x ⟨hx.1,hx.2.trans hm.2⟩)).trans_le small

end APulso.CutFlow
