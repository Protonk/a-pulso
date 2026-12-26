import APulso.SliceProbe
import APulso.ProbeProfile

/-! Two complete forced histories with a single release, invisible
to every order of the slice experiment. A fixed sine intervention
extracts the sign using one right derivative. -/

namespace APulso.Slice
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure Set Filter
open scoped Topology
noncomputable section

/-- The post-intervention reading is initially zero and has the indicated
right derivative. The edited future is global. -/
def AfterProbe (x : State) (d w : ℝ) : Prop :=
  let y := addKick x (probe d)
  0 < observable y ∧ meanRow 1 y 0 = 0 ∧
    HasDerivWithinAt (meanRow 1 y) (Complex.I * w) (Ici 0) 0

/-- Two fixed release states. All passive derivatives agree with rest,
and both action and fresh lifetime agree with each other along the coasts. -/
structure FlatPair (t : ℝ) (x y : State) : Prop where
  positive : 0 < t
  left : ∀ m, Quiet m x
  right : ∀ m, Quiet m y
  size : minusOne x.val ≤ 5*(1/64)
  equal : minusOne y.val = minusOne x.val
  reflected : ∀ s, 0 ≤ s →
    flowAction x s = flowAction y s ∧
    observable (PeriodicIVP.flow.value x s) = observable (PeriodicIVP.flow.value y s) ∧
    meanRow 1 y s = -meanRow 1 x s
  signal : 0 < (meanRow 1 x t).im ∧ (meanRow 1 y t).im < 0
  test : ∃ c : ℝ, 0 < c ∧
    (x.val (1,1,0) 2).im = -c ∧ (y.val (1,1,0) 2).im = c ∧
    ∀ d : ℝ, |d| ≤ 1/8 → AfterProbe x d (-(d*c)) ∧ AfterProbe y d (d*c)

theorem AfterProbe.ratio {x : State} {w d : ℝ} (h : AfterProbe x d w) :
    Tendsto (fun s => (meanRow 1 (addKick x (probe d)) s).im / s) (𝓝[>] 0) (𝓝 w) := by
  let f := meanRow 1 (addKick x (probe d))
  have z : f 0 = 0 := h.2.1
  have law : HasDerivWithinAt (fun s => (f s).im) w (Ici 0) 0 := by
    apply (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt 0 h.2.2).congr_deriv
    change (Complex.I * (w:ℂ)).im = w
    simp
  rw [hasDerivWithinAt_iff_tendsto_slope] at law
  have eq : Ici (0:ℝ) \ {0} = Ioi 0 := by ext; simp
  rw [eq] at law
  refine law.congr' (Eventually.of_forall fun s => ?_)
  change slope (fun x => (f x).im) 0 s = (f s).im / s
  rw [slope_def_field,z,Complex.zero_im,sub_zero,sub_zero]

/-- Any sufficiently short positive delay works after the single probe.
The clock may depend on the kick size. -/
theorem FlatPair.after {x y : State} {t d : ℝ} (p : FlatPair t x y) (hd : 0 < d) (le : d ≤ 1/8) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (meanRow 1 (addKick x (probe d)) s).im < 0 ∧
      0 < (meanRow 1 (addKick y (probe d)) s).im := by
  obtain ⟨c,cp,_,_,test⟩ := p.test
  obtain ⟨a,b⟩ := test d (by rwa [abs_of_pos hd])
  filter_upwards [self_mem_nhdsWithin,a.ratio.eventually (gt_mem_nhds (neg_lt_zero.mpr
    (mul_pos hd cp))),b.ratio.eventually (lt_mem_nhds (mul_pos hd cp))]
    with s hs left right
  have sp : 0 < s := hs
  exact ⟨by simpa using (div_lt_iff₀ sp).mp left,by simpa using (lt_div_iff₀ sp).mp right⟩

namespace Band
variable {f g : ℤ → ℂ} {hf : Band f} {hg : Band g} {t r : ℝ}

/-- The two sign choices have a common probing frequency. -/
theorem flat_pair (sep : Apart f g) (small : minusOne (pair hf hg).val ≤ 5*(1/64))
    (sign : (g 1).im < 0) (ht : 0 < t) (wave : 0 < (meanRow 1 (pair hf hg) t).im) :
    FlatPair t (pair hf hg) (pair hf (hg.scale (-1))) := by
  have size := (same_price hf hg).trans_le small
  have live := (price_ceiling (r := 1/64) le_rfl small).1
  have rev := (price_ceiling (r := 1/64) le_rfl size).1
  have other := negative sep
  refine ⟨ht,quiet live sep,quiet rev other,small,same_price _ _,
    fun _ h => reflect live rev h,⟨wave,?_⟩,-(g 1).im,neg_pos.mpr sign,?_,?_,fun d hd => ?_⟩
  · rw [(reflect live rev ht.le).2.2,Complex.neg_im]
    exact neg_neg_of_pos wave
  · simpa [rows,key,PeriodicIVP.flow.initial] using congrArg Complex.im (init hf hg 1 1)
  · simpa [rows,key,PeriodicIVP.flow.initial] using
      congrArg Complex.im (init hf (hg.scale (-1)) 1 1)
  have ax := probe_live _ small hd
  have ay := probe_live _ size hd
  have px := probed sep ax
  have py := probed other ay
  refine ⟨⟨ax,px.1,px.2.congr_deriv ?_⟩,ay,py.1,py.2.congr_deriv ?_⟩
  · push_cast; ring
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,Complex.neg_im,
    Complex.ofReal_mul]
  ring

theorem prepare_pair (q : FlatPair t (pair hf hg) (pair hf (hg.scale (-1))))
    (sep : Apart f g) (hr : 0 < r) (size : minusOne (pair hf hg).val ≤ 5*r)
    {H : ℝ} (pos : 0 < H) : ∃ u F v G, ∀ m,
      Moment m r H (pair hf hg) u F ∧ Moment m r H (pair hf (hg.scale (-1))) v G := by
  obtain ⟨u,F,h⟩ := prepare_all q.left (preparable _ _ sep) hr size pos
  obtain ⟨v,G,k⟩ := prepare_all q.right (preparable _ _ (negative sep)) hr
    (q.equal.trans_le size) pos
  exact ⟨u,F,v,G,fun m => ⟨h m,k m⟩⟩

end Band

open CircleData

/-- A single pair works for every order of inspection and every
sufficiently late reading. The delay threshold can be chosen before
the clock and the budget. Only the amplitude depends on the budget. -/
theorem persistent_moment :
    ∃ T : ℝ, 0 < T ∧ ∀ H : ℝ, 0 < H → ∀ r : ℝ, 0 < r → r ≤ 1/64 →
      ∃ x y u F v G c, 0 < c ∧
        (∀ m, Moment m r H x u F ∧ Moment m r H y v G) ∧
        ∀ t, T ≤ t → FlatPair t x y ∧
          c * Real.exp (-t) < (reading H u t).im ∧
          (reading H v t).im < -(c * Real.exp (-t)) := by
  let a := (cap 1).coeff
  let b := (cap (-1)).coeff
  have ha : Rapid a := (cap 1).rapid
  have hb : Rapid b := (cap (-1)).rapid
  have hf : Band (grad a) := Band.gradient ha (cap_real 1)
  have hg : Band (grad b) := Band.gradient hb (cap_real (-1))
  let L := (a 0 * b 0).re / 2
  have lp : 0 < L := half_pos caps_positive
  have large : ∀ᶠ t : ℝ in atTop, L < (overlap a b t).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp (Overlap.limit ha hb)).eventually
      (lt_mem_nhds (half_lt_self caps_positive))
  obtain ⟨T,delay⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and large)
  refine ⟨T,(delay T le_rfl).1,?_⟩
  intro H pos r hr sm
  obtain ⟨s,hs,low,wave⟩ := ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    ((Band.price_small hf hg (show 0 < 5*r by positivity)).and
      (Overlap.visible_uniform ha hb caps_apart lp))).exists
  have sp : 0 < s := hs
  have size := low.trans (mul_le_mul_of_nonneg_left sm (by norm_num : (0:ℝ) ≤ 5))
  have live := (price_ceiling (r := 1/64) le_rfl size).1
  have hz := Band.response (ha := hf) (hb := hg) live
  have init : ∀ j, rows 1 1 (PeriodicIVP.flow.value
      (Band.pair (hf.scale s) (hg.scale s))) j 0 = s * grad b j := fun j => by
    rw [Band.init,if_pos rfl]
  have sep : Apart (fun p => (s:ℂ) * grad a p) (fun p => (s:ℂ) * grad b p) :=
    caps_apart.grad.scale _ _
  have sense : ((s:ℂ) * grad b 1).im < 0 := by
    rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg sp CircleData.sense
  let c := s^2 * L / 4
  have cp : 0 < c := by unfold c; positivity
  let x := Band.pair (hf.scale s) (hg.scale s)
  let y := Band.pair (hf.scale s) ((hg.scale s).scale (-1))
  have signal (t : ℝ) (ht : T ≤ t) : c * Real.exp (-t) < (meanRow 1 x t).im :=
    wave _ hz init t (delay t ht).1.le (delay t ht).2.le
  have q (t : ℝ) (ht : T ≤ t) : FlatPair t x y :=
    Band.flat_pair (hf := hf.scale s) (hg := hg.scale s) sep size sense (delay t ht).1
      (lt_trans (by positivity) (signal t ht))
  obtain ⟨u,F,v,G,e⟩ := Band.prepare_pair (q T le_rfl) sep hr low pos
  refine ⟨x,y,u,F,v,G,c,cp,e,fun t ht => ⟨q t ht,?_⟩⟩
  have nn := (delay t ht).1.le
  rw [(e 0).1.read nn,(e 0).2.read nn,((q t ht).reflected t nn).2.2,Complex.neg_im]
  exact ⟨signal t ht,neg_lt_neg (signal t ht)⟩

theorem infinite_moment :
    ∀ᶠ t : ℝ in atTop, ∀ H : ℝ, 0 < H → ∀ r : ℝ, 0 < r → r ≤ 1/64 →
      ∃ x y u F v G, FlatPair t x y ∧
        ∀ m, Moment m r H x u F ∧ Moment m r H y v G := by
  obtain ⟨T,_,theorem'⟩ := persistent_moment
  filter_upwards [eventually_ge_atTop T] with t ht H pos r hr sm
  obtain ⟨x,y,u,F,v,G,_,_,history,later⟩ := theorem' H pos r hr sm
  exact ⟨x,y,u,F,v,G,(later t ht).1,history⟩

end
end APulso.Slice
