import APulso.InfiniteMoment
import APulso.Peg

/-! Two readings that converge to zero. One finite measurement with
sufficient accuracy can certify which direction each retains for good.
A meter of any fixed positive absolute tolerance can lose both later. -/

namespace APulso
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Set Filter Real
open scoped Topology
noncomputable section

namespace SlowMode

variable {x y : State} {B T c : ℝ}

theorem peg_eventually (q : SlowMode) (floor : exp (-B) ≤ observable x) (nn : 0 ≤ B)
    (pos : 0 < q.amplitude x) : ∀ᶠ s : ℝ in atTop, peg B s < q.signal x s := by
  have lim := (q.center_limit (global_of_floor floor)).sub (peg_limit nn)
  rw [sub_zero] at lim
  filter_upwards [lim.eventually (lt_mem_nhds pos)] with s h
  exact lt_of_mul_lt_mul_left (sub_pos.mp h) (exp_pos s).le

theorem joined_lamp (q : SlowMode) (floor : exp (-B) ≤ observable x) (nn : 0 ≤ B) :
    q.amplitude x ≠ 0 ↔ ∃ s, 0 < s ∧ peg B s < |q.signal x s| := by
  have e := q.opposite.peg_iff floor nn
  rw [q.opposite_amplitude (global_of_floor floor),neg_pos] at e
  have flip (t : ℝ) : q.opposite.signal x t = -q.signal x t := rfl
  rw [ne_iff_lt_or_gt,e,q.peg_iff floor nn]
  simp only [flip,lt_abs,lt_neg]
  grind

/-- Everything in this statement refers to actual readings on these
two coasts. A zero report becomes compatible with either sign, even
after the two finite certificates have been obtained. -/
structure TwoEnds (q : SlowMode) (B : ℝ) (x y : State) : Prop where
  limits : ∃ L : ℝ, 0 < L ∧
    Tendsto (q.center x) atTop (𝓝 (-L)) ∧ Tendsto (q.center y) atTop (𝓝 L)
  measured : ∃ s η : ℝ, 0 < s ∧ 0 < η ∧
    (∀ p, |p - q.signal x s| ≤ η → p < -(peg B s + η)) ∧
    (∀ p, |p - q.signal y s| ≤ η → peg B s + η < p) ∧
    ∀ t, s ≤ t → q.signal x t < 0 ∧ 0 < q.signal y t
  lost : ∀ η : ℝ, 0 < η → ∀ᶠ t : ℝ in atTop,
    |0 - q.signal x t| < η ∧ |0 - q.signal y t| < η

theorem two_ends (q : SlowMode) (fx : exp (-B) ≤ observable x) (fy : exp (-B) ≤ observable y)
    (nn : 0 ≤ B) (cp : 0 < c) (high : ∀ t, T ≤ t → c * exp (-t) < q.signal y t)
    (anti : ∀ t, T ≤ t → q.signal x t = -q.signal y t) : TwoEnds q B x y := by
  have gx := global_of_floor fx
  have gy := global_of_floor fy
  have pos : 0 < q.amplitude y := by
    refine cp.trans_le (ge_of_tendsto (q.center_limit gy) ?_)
    filter_upwards [eventually_ge_atTop T] with t ht
    have e := mul_le_mul_of_nonneg_left (high t ht).le (exp_pos t).le
    rwa [exp_neg,mul_left_comm,mul_inv_cancel₀ (exp_pos _).ne',mul_one] at e
  have flip : q.amplitude x = -q.amplitude y := by
    apply tendsto_nhds_unique (q.center_limit gx)
    apply (q.center_limit gy).neg.congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    simp [center,anti t ht]
  refine ⟨⟨_,pos,by rw [← flip]; exact q.center_limit gx,q.center_limit gy⟩,?_,?_⟩
  · obtain ⟨s,hs,st,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((eventually_ge_atTop T).and (q.peg_eventually fy nn pos))).exists
    let η := (q.signal y s - peg B s) / 3
    have small : 0 < η := div_pos (sub_pos.mpr h) (by norm_num)
    refine ⟨s,η,hs,small,fun p hp => ?_,fun p hp => ?_,fun t ht => ?_⟩
    · rw [anti s st] at hp
      unfold η at *
      linarith only [(abs_le.mp hp).2,h]
    · unfold η at *
      linarith only [(abs_le.mp hp).1,h]
    have w := (q.lamp fy hs (y := q.signal y s) (η := 0) (by simp) (by simpa using h)).2 t ht
    rw [anti _ (st.trans ht)]
    exact ⟨neg_lt_zero.mpr w,w⟩
  intro η hp
  have ax := (q.signal_limit gx).eventually (Metric.ball_mem_nhds _ hp)
  have ay := (q.signal_limit gy).eventually (Metric.ball_mem_nhds _ hp)
  filter_upwards [ax,ay] with t a b
  simpa [Metric.mem_ball,Real.dist_eq] using And.intro a b

end SlowMode

namespace Slice

def sineMode : SlowMode where
  k := (1,0,0)
  unit := by
    change Sobolev.length (key 1 1 0) = 1
    apply (sq_eq_sq₀ (show 0 ≤ Sobolev.length (key 1 1 0) from norm_nonneg _) zero_le_one).mp
    rw [key_sq]; norm_num
  read := -(Complex.imCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) 2))
  bound z := by
    change |-(z 2).im| ≤ ‖z‖
    rw [abs_neg]
    exact (Complex.abs_im_le_norm _).trans (PiLp.norm_apply_le z 2)

theorem sineMode_signal (x : State) (t : ℝ) :
    sineMode.signal x t = -(meanRow 1 x t).im := by
  simp [SlowMode.signal,SlowMode.sample,sineMode,meanRow,rows,key]

theorem FlatPair.floor {x y : State} {t : ℝ} (p : FlatPair t x y) :
    exp (-1) ≤ observable x ∧ exp (-1) ≤ observable y := by
  have e : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  constructor
  · linarith only [e,terminal_floor x,p.size]
  linarith only [e,terminal_floor y,p.size,p.equal]

/-- The directions of the two histories can be recorded once and
retained without seeing the energy or the hidden profiles. -/
theorem which_way :
    ∃ T : ℝ, 0 < T ∧ ∀ H : ℝ, 0 < H → ∀ r : ℝ, 0 < r → r ≤ 1/64 →
      ∃ x y u F v G, (∀ m, Moment m r H x u F ∧ Moment m r H y v G) ∧
        (∀ t, T ≤ t → FlatPair t x y) ∧ SlowMode.TwoEnds sineMode 1 x y := by
  obtain ⟨T,ht,w⟩ := persistent_moment
  refine ⟨T,ht,fun H pos r hr sm => ?_⟩
  obtain ⟨x,y,u,F,v,G,c,cp,h,later⟩ := w H pos r hr sm
  have p := (later T le_rfl).1
  refine ⟨x,y,u,F,v,G,h,fun t st => (later t st).1,?_⟩
  apply sineMode.two_ends (T := T) p.floor.1 p.floor.2 zero_le_one cp
  · intro t st
    have low := (later t st).2.2
    rw [(h 0).2.read (ht.le.trans st)] at low
    rw [sineMode_signal]
    exact lt_neg.mpr low
  intro t st
  rw [sineMode_signal,sineMode_signal,(p.reflected t (ht.le.trans st)).2.2]
  simp

end Slice
end
end APulso
