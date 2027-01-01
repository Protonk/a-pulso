import APulso.TallyEarlier
import APulso.TallyFloorSpectrum

/-! Two opening dates for one loss. At a the energy above the lower
cutoff is small. At c the slope pays for the extra allowance. Both
dates can be required to lie after any attained prefix. -/

namespace APulso.CutFlow
open Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set Real
noncomputable section

variable {u g : ℝ → State} {s r T C B K h P Q U V D a b t c w : ℝ}

private theorem before {d L J : ℝ} (run : Run u g s T) (hr : r ∈ Ico s T)
    (cap : FloorSpectrum u r T d L K B) (dp : 0 < d) (jo : 1 ≤ J)
    (rt : r ≤ t-4*J^2*d) (tt : t < T) :
    ∃ a ∈ Ico (t-4*J^2*d) t, d ≤ t-a ∧ J*√d * Brocot.slopeSize (u a) ≤ B*L := by
  have jp := zero_lt_one.trans_le jo
  have bp := zero_lt_one.trans_le cap.one
  have lp := zero_lt_one.trans_le cap.scale
  have id : (2*J*√d)^2 = 4*J^2*d := by
    rw [mul_pow,sq_sqrt dp.le]; ring
  have fits : 2*d ≤ (2*J*√d)^2 := by
    rw [id]
    exact mul_le_mul_of_nonneg_right (by linarith only [one_le_pow₀ (n := 2) jo]) dp.le
  obtain ⟨a,ha,long,_,low⟩ := earlier_slope run hr rt tt (mul_pos bp lp).le
    (fun x y ax xy yt => cap.diss x y (rt.trans ax) xy (yt.trans_lt tt))
    (by positivity : 0 < 2*J*√d) fits (by rw [id,sub_sub_cancel])
  exact ⟨a,ha,long,by linarith only [low]⟩

theorem WorkScales.span (w : WorkScales u r T C h P Q U V D) :
    h ≤ D ∧ D ≤ 1/P := by
  have pp := zero_lt_one.trans_le w.frequency
  have dp := w.lookback
  have vp := pos_of_mul_pos_left (zero_lt_one.trans_le w.reserve) (sqrt_nonneg _)
  constructor
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos pp)
    exact w.lengths.trans (w.opening.symm.le.trans
      (mul_le_of_le_one_right (by positivity) (sqrt_le_one.mpr w.upper)))
  rw [le_div_iff₀ pp]
  have large : 1 ≤ P*√V := by
    rw [mul_comm]
    exact w.reserve.trans (mul_le_mul
      (le_sqrt_of_sq_le (pow_le_of_le_one vp.le w.upper (by decide)))
      (sqrt_le_iff.mpr ⟨pp.le,le_self_pow₀ w.frequency (by decide)⟩)
      (sqrt_nonneg _) (sqrt_nonneg _))
  exact (le_mul_of_one_le_right (mul_pos dp pp).le large).trans_eq
    ((by ring : D*P*(P*√V) = D*P^2*√V).trans w.opening)


private theorem length_price {J L d : ℝ} (cap : FloorSpectrum u r T d L K B)
    (jp : 0 < J) (dp : 0 < d) (ra : r ≤ a) (ab : a < b) (bt : b < T)
    (long : d ≤ b-a) (fits : b-a ≤ J^2 * d) :
    (∫ z in a..b, Brocot.slopeSize (u z)) ≤ B*J*(L*√d) := by
  have bp := zero_lt_one.trans_le cap.one
  have lp := zero_lt_one.trans_le cap.scale
  have upper : √(b-a) ≤ J*√d := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt dp.le]
    exact ⟨by positivity,fits⟩
  refine (cap.diss a b ra ab bt long).trans ?_
  exact (mul_le_mul_of_nonneg_left upper (mul_pos bp lp).le).trans_eq (by ring)

/-- Choose M before H. A larger H reduces the opening price at c
and only increases the dissipation allowance linearly. -/
theorem two_openings (run : Run u g s T) (hr : r ∈ Ico s T)
    (bo : 1 ≤ B) {τ : ℝ} (tp : 0 < τ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ H : ℝ, 1 ≤ H → ∀ w < T, ∃ z < T, ∃ R : ℝ,
      ∀ {C h P Q U V D t b : ℝ}, R ≤ P → WorkScales u r T C h P Q U V D →
      FloorSpectrum u r T (1/P) (V*√P) K B → FloorSpectrum u r T D (Q/√V/√D) K B →
      z < t → t < b → b < T → b-t ≤ 6*h →
      ∃ c a, w < c ∧ r ≤ c ∧ c ≤ a ∧ a < t ∧ h ≤ t-a ∧
        Brocot.slopeSize (u a) ≤ τ*Q*P^2 ∧ Brocot.slopeSize (u c) ≤ 2*M*P*V/H ∧
        (∫ x in c..b, Brocot.slopeSize (u x)) ≤ 3*M*H*V ∧
        (∫ x in a..b, Brocot.slopeSize (u x)) ≤ M*(Q/√V) := by
  let J := max 1 (B/τ)
  have jo : 1 ≤ J := le_max_left ..
  have jp := zero_lt_one.trans_le jo
  have bj : B ≤ J*τ := (div_le_iff₀ tp).mp (le_max_right ..)
  let M := B*(4*J)
  have bp := zero_lt_one.trans_le bo
  have bm : B ≤ M := le_mul_of_one_le_right bp.le (by linarith only [jo])
  have mp := bp.trans_le bm
  refine ⟨M,bo.trans bm,?_⟩
  intro H ho w wt
  have hp := zero_lt_one.trans_le ho
  obtain ⟨z,gap,zt⟩ := exists_between (max_lt wt hr.2)
  refine ⟨z,zt,(4*H^2+4*J^2)/(z-max w r),?_⟩
  intro C h P Q U V D t b big W hist early late tb bt short
  have pp := zero_lt_one.trans_le W.frequency
  have vp := pos_of_mul_pos_left (zero_lt_one.trans_le W.reserve) (sqrt_nonneg _)
  have qp := (sqrt_pos.mpr W.time).trans_le W.scale
  have dp := W.lookback
  have pp' : 0 < 1/P := by positivity
  obtain ⟨hd,ds⟩ := W.span
  have free : max w r < t-4*J^2*D-4*H^2*(1/P) := by
    have fit := (div_le_iff₀ pp).mpr
      (by rw [mul_comm (z-max w r)]; exact (div_le_iff₀ (sub_pos.mpr gap)).mp big :
        4*H^2+4*J^2 ≤ (z-max w r)*P)
    rw [div_eq_mul_one_div] at fit
    linarith only [late,fit,mul_le_mul_of_nonneg_left ds (sq_nonneg J)]
  obtain ⟨a,ha,long,low⟩ := before run hr early dp jo
    ((le_max_right w r).trans (free.le.trans (sub_le_self _ (by positivity)))) (tb.trans bt)
  have free' := free.trans_le (sub_le_sub_right ha.1 _)
  obtain ⟨wc,rc⟩ := max_lt_iff.mp free'
  obtain ⟨c,hc,look,cheap⟩ := before run hr hist pp' ho rc.le (ha.2.trans (tb.trans bt))
  have ra := rc.le.trans (hc.1.trans hc.2.le)
  have j2 := one_le_pow₀ (n := 2) jo
  have h2 := one_le_pow₀ (n := 2) ho
  have span : b-a ≤ 10*J^2*D := by
    linarith only [short,ha.1,hd,le_mul_of_one_le_left dp.le j2]
  refine ⟨c,a,wc.trans_le hc.1,rc.le.trans hc.1,hc.2.le,ha.2,hd.trans long,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < J*√D by positivity)
    refine low.trans ((mul_le_mul_of_nonneg_right bj (by positivity : 0 ≤ Q/√V/√D)).trans_eq ?_)
    field_simp
    rw [sq_sqrt dp.le]
    linear_combination -W.opening
  · apply le_of_mul_le_mul_left _ (show 0 < H*√(1/P) by positivity)
    refine cheap.trans ((mul_le_mul_of_nonneg_right (bm.trans (by linarith only [mp] : M ≤ 2*M))
      (by positivity : 0 ≤ V*√P)).trans_eq ?_)
    rw [sqrt_div zero_le_one,sqrt_one]
    field_simp
    rw [sq_sqrt pp.le]
  · have long' := look.trans (sub_le_sub_right (ha.2.trans tb).le _)
    have fits : b-c ≤ (4*J*H)^2*(1/P) := by
      have first := span.trans (mul_le_mul_of_nonneg_left ds (by positivity))
      have two := mul_le_mul_of_nonneg_right j2 (sq_nonneg H)
      have one := mul_le_mul_of_nonneg_left h2 (sq_nonneg J)
      linarith only [first,hc.1,mul_le_mul_of_nonneg_right two pp'.le,
        mul_le_mul_of_nonneg_right one pp'.le, mul_pos (mul_pos (sq_pos_of_pos jp)
          (sq_pos_of_pos hp)) pp']
    apply (length_price hist (by positivity) pp' (rc.le.trans hc.1)
      (hc.2.trans (ha.2.trans tb)) bt long' fits).trans
    rw [sqrt_div zero_le_one,sqrt_one,show V*√P*(1/√P) = V by field_simp]
    unfold M
    linarith only [show 0 < B*J*H*V by positivity]
  · have fits : b-a ≤ (4*J)^2*D := by linarith only [span,mul_pos (sq_pos_of_pos jp) dp]
    refine (length_price early (by positivity) dp ra (ha.2.trans tb) bt
      (long.trans (sub_le_sub_right tb.le _)) fits).trans_eq ?_
    rw [div_mul_cancel₀ _ (sqrt_pos.mpr dp).ne']

end
end APulso.CutFlow
