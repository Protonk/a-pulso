import APulso.TrialCommand
import APulso.CarryLipschitz

/-! Uniform control for the proposed command histories. The price
pays for the forced segment and a global unforced continuation from
any attained date. The action charged is that of a heat reference. -/

namespace APulso.Feedback
open Toromi Toromi.SuccessorProcedure Toromi.GlobalControl Toromi.Lifetime Nine Set Filter
open scoped Topology
noncomputable section

/-- Source radius d, reference amplitude bound B. -/
structure Reserve (c s H ε d B : ℝ) : Prop where
  radius : 0 ≤ d
  size : |c| + 2 * (H-s) * d ≤ B
  short : |ε| * (H-s) < 1/2
  fits : 2 * |ε| * (|ε| * (H-s) * B) ≤ d
  price : 3 * |ε| < Real.exp (-((H-s)*B^2)) * Real.exp (-B^2 / 2)

variable {c s H ε d B : ℝ} {r a b : ℝ → ℝ} {u : ℝ → State}

theorem small_reserve (c s H : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ ε in 𝓝[≠] (0:ℝ), Reserve c s H ε d (|c| + 2 * (H-s) * d) := by
  let B := |c| + 2 * (H-s) * d
  have f : Continuous (fun x : ℝ => |x| * (H-s)) := by fun_prop
  have g : Continuous (fun x : ℝ => 2 * |x| * (|x| * (H-s) * B)) := by fun_prop
  have p : Continuous (fun x : ℝ => 3 * |x|) := by fun_prop
  have short : ∀ᶠ ε in 𝓝[≠] (0:ℝ), |ε| * (H-s) < 1/2 :=
    (f.continuousWithinAt (x := 0)).tendsto.eventually_lt_const (by norm_num)
  have fits : ∀ᶠ ε in 𝓝[≠] (0:ℝ), 2 * |ε| * (|ε| * (H-s) * B) < d :=
    (g.continuousWithinAt (x := 0)).tendsto.eventually_lt_const (by simpa)
  have price : ∀ᶠ ε in 𝓝[≠] (0:ℝ), 3 * |ε| <
      Real.exp (-((H-s)*B^2)) * Real.exp (-B^2 / 2) :=
    (p.continuousWithinAt (x := 0)).tendsto.eventually_lt_const (by simp; positivity)
  filter_upwards [short,fits,price] with ε x y z using ⟨hd.le,le_rfl,x,y.le,z⟩

theorem Reserve.paid (hr : Reserve c s H ε d B)
    (cb : Continuous b) (cap : ∀ t ∈ Icc s H, |b t| ≤ B)
    {t : ℝ} (ht : t ∈ Icc s H) :
    3 * |ε| < arcWeight (ux b) s t * observable (ux b t) := by
  have action : (∫ x in s..t, b x ^ 2) ≤ (H-s)*B^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 s) (sq_nonneg _))
    have bound := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht.1 ((cb.pow 2).intervalIntegrable s t)
      (intervalIntegrable_const (c := B^2))
      (fun x hx => (sq_le_sq.mpr ((cap x ⟨hx.1,hx.2.trans ht.2⟩).trans (le_abs_self _))))
    simpa [smul_eq_mul] using bound
  simp only [arcWeight,ux,Wave.cosine_wiener,xNorm,mul_one,sq_abs,
    Wave.cosine_unit_reading xMode xLength xNorm]
  apply hr.price.trans_le
  apply mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg action)) _ (Real.exp_pos _).le
    (Real.exp_pos _).le
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (sq_le_sq.mpr ((cap t ht).trans (le_abs_self _)))) (by norm_num))

/-- Trial data for one application of the scalar feedback operator. -/
structure ReplayStep (c s H ε : ℝ) (r a b : ℝ → ℝ) (u : ℝ → State)
      : Prop extends Trial c s H r a b where
  base : Arc (ux b) (fun x => (ux (controller ∘ a) x).val) s H
  path : Arc u (fun x => (ux (controller ∘ a) x).val) s H
  jump : u s = addKick (ux b s) (kick ε)

theorem Reserve.replay (hr : Reserve c s H ε d B) (hs : 0 ≤ s) (st : s ≤ H)
    (cr : Continuous r) (cap : ∀ t ∈ Icc s H, |r t| ≤ d) :
    ∃ a b u, ReplayStep c s H ε r a b u := by
  obtain ⟨a,b,h,base⟩ := trial_exists st cr c
  have bound := fun t ht => (h.bound hr.radius cap t ht).trans hr.size
  have paid := hr.paid h.cb bound (right_mem_Icc.mpr st)
  have price := paid.trans_le (mul_le_of_le_one_right (arcWeight_pos _ _ _).le
    (show observable (ux b H) ≤ 1 by
      rw [ux,Wave.cosine_unit_reading xMode xLength xNorm]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))))
  obtain ⟨u,start,path⟩ := base.nearby (g := ux (controller ∘ a))
    (cosine_cont xMode (continuous_controller.comp h.ca)).continuousOn ⟨hs,st⟩
    (addKick (ux b s) (kick ε)) (by simpa only [addKick,add_sub_cancel_left,kick_size] using price)
  exact ⟨a,b,u,h,base,path,start⟩

theorem ReplayStep.rows (h : ReplayStep c s H ε r a b u) (ne : ε ≠ 0) :
    RowSystem (change u b ε) b ε s H := change_system h.base h.path h.jump ne

theorem ReplayStep.fresh (h : ReplayStep c s H ε r a b u)
    (hr : Reserve c s H ε d B) (cap : ∀ t ∈ Icc s H, |r t| ≤ d)
    (t : ℝ) (ht : t ∈ Icc s H) : 0 < observable (u t) := by
  have price := hr.paid h.cb (fun x hx => (h.bound hr.radius cap x hx).trans hr.size) ht
  have gap := (h.base.restrict le_rfl ht.2).weighted_observable_gap
    (h.path.restrict le_rfl ht.2) ht.1
  rw [h.jump,show (addKick (ux b s) (kick ε)).val - (ux b s).val = (kick ε).val from
    add_sub_cancel_left _ _,kick_size] at gap
  have loss := mul_le_mul_of_nonneg_left (neg_le_abs (observable (u t) - observable (ux b t)))
    (arcWeight_pos (ux b) s t).le
  exact pos_of_mul_pos_right (by linarith only [gap,loss,price]) (arcWeight_pos (ux b) s t).le

end
end APulso.Feedback
