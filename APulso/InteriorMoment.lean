import APulso.FixedWave
import APulso.PrepareAt
import APulso.StillGlue

/-! The moment can lie inside a regular forced history. The entire
transverse mean is zero all the way from rest to release. At release
the derivatives in the experiment are genuine two-sided derivatives. -/

namespace APulso.Slice
open Toromi Toromi.Lifetime Toromi.Sobolev Toromi.GlobalControl Toromi.PeriodicStability
open Toromi.SuccessorProcedure Set
noncomputable section

variable {m : ℕ} {x : State} {r h H : ℝ}

private theorem quiet_component (hx : Quiet m x) (hm : 1 ≤ m) (k : ℕ) (i : Fin 3) :
    let f (t : ℝ) := (PeriodicIVP.flow.value x t).val (k,0,0) i
    f 0 = 0 ∧ HasDerivWithinAt f 0 (Ici 0) 0 := by
  intro f
  by_cases special : k = 1 ∧ i = 2
  · obtain ⟨rfl,rfl⟩ := special
    have eq : f = meanRow 1 x := by funext t; simp [f,meanRow,rows,key]
    rw [eq]
    have d := hx.rates 0 0 le_rfl
    rw [hx.quiet 1 hm] at d
    exact ⟨hx.quiet 0 (Nat.zero_le _),d⟩
  have eq (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : f t = 0 := by
    obtain ⟨z,w,u⟩ := hx.only t ht k
    fin_cases i
    · exact z
    · exact w
    · exact u fun e => special ⟨e,rfl⟩
  exact ⟨eq 0 self_mem_Ici,(hasDerivAt_const (0:ℝ) (0:ℂ)).hasDerivWithinAt.congr_of_mem
    eq self_mem_Ici⟩

/-- Both endpoint data needed by the cubic preparation have zero
transverse mean. -/
theorem Quiet.opening (hx : Quiet m x) (hm : 1 ≤ m) (k : ℕ) :
    x.val (k,0,0) = 0 ∧ vectorField 1 x.val (k,0,0) = 0 := by
  have co := Arc.of_coast ((exactWeight x).global_of_pos hx.fresh 1 zero_le_one)
  have d := co.equation 0 ⟨le_rfl,one_pos⟩ (k,0,0)
  rw [PeriodicIVP.flow.initial,Pi.zero_apply,add_zero] at d
  constructor
  · ext i
    change x.val (k,0,0) i = 0
    simpa only [PeriodicIVP.flow.initial] using (quiet_component hx hm k i).1
  ext i
  let read := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℂ) i
  have di := read.hasFDerivAt.comp_hasDerivWithinAt 0 d
  exact (di.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    ((quiet_component hx hm k i).2.derivWithin (uniqueDiffWithinAt_Ici _))

/-- Elapsed clock relative to the interior moment H. -/
def reading (H : ℝ) (u : ℝ → State) (t : ℝ) : ℂ := (u (H+t)).val (1,0,0) 2

/-- The cost is integrated from rest through H. Action after H is
accounted for separately by the fresh coast. -/
structure Moment (m : ℕ) (r H : ℝ) (x : State) (u g : ℝ → State) : Prop where
  rest : u 0 = Modes.still
  start : g 0 = Modes.still
  ends : ∀ t, H ≤ t → g t = Modes.still
  continuous : ContinuousOn (fun t => hilbert5 (g t)) (Ici 0)
  regular : ∀ J, H ≤ J → Arc u (fun t => (g t).val) 0 J
  cost : 3 * (∫ t in 0..H, minusOne (g t).val) ≤ 16*r
  spent : (∫ t in 0..H, wiener (u t).val ^ 2) ≤ r/3
  past : ∀ t ∈ Icc 0 H, ∀ k : ℕ, (u t).val (k,0,0) = 0
  future : ∀ t, 0 ≤ t → u (H+t) = PeriodicIVP.flow.value x t
  quiet : ∀ n ≤ m, iteratedDeriv n (reading H u) 0 = 0
  derivatives : ∀ n < m, HasDerivAt (iteratedDeriv n (reading H u)) 0 0

theorem Quiet.prepared_near (hx : Quiet m x) (hm : 1 ≤ m) (ready : Preparable x)
    (hr : 0 < r) (size : minusOne x.val ≤ 5*r) (pos : 0 < H) {ε : ℝ} (he : 0 < ε) :
    ∃ u g, Moment m r H x u g ∧ arcAction u H ≤ ε := by
  obtain ⟨u,g,rest,finish,on,off,cg,hu,cost,spent,hidden⟩ :=
    ready.prepare_at pos (lt_min (show 0 < r/3 by positivity) he)
  let v := PeriodicIVP.flow.value x
  let w := release H u v
  let f := release H g (fun _ => Modes.still)
  have meet : u H = v 0 := finish.trans (PeriodicIVP.flow.initial x).symm
  have joined := release_arc hu off cg pos (finish.symm ▸ hx.fresh)
  rw [finish] at joined
  have left (t : ℝ) (ht : t ≤ H) : w t = u t := release_left meet ht
  have source (t : ℝ) (ht : t ≤ H) : f t = g t := release_left off ht
  have past (t : ℝ) (ht : t ∈ Icc 0 H) (k : ℕ) : (w t).val (k,0,0) = 0 := by
    rw [left t ht.2]
    exact hidden _ (hx.opening hm k).1 (hx.opening hm k).2 t ht
  have future (t : ℝ) (ht : 0 ≤ t) : w (H+t) = v t := by
    rw [show w = release H u v from rfl, release_right _ _ (le_add_of_nonneg_right ht),
      add_sub_cancel_left]
  have zero (t : ℝ) (ht : t ∈ Icc (-H) 0) : reading H w t = 0 := by
    have mem : H+t ∈ Icc 0 H := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    simpa [reading] using congrArg (fun z : CVec => z 2) (past (H+t) mem 1)
  have coast (t : ℝ) (ht : 0 ≤ t) : reading H w t = meanRow 1 x t := by
    rw [reading,future t ht]
    simp [meanRow,rows,key,v]
  have rates := glue pos hx.rates hx.cont hx.quiet zero coast
  have small : arcAction w H ≤ min (r/3) ε := by
    apply le_trans _ spent
    apply le_of_eq
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pos.le]
    exact fun t ht => congrArg (fun z : State => wiener z.val ^ 2) (left t ht.2)
  refine ⟨w,f,⟨(left 0 pos.le).trans rest,(source 0 pos.le).trans on,
    fun t ht => release_right _ _ ht,joined.1,joined.2,?_,(le_min_iff.mp small).1,
    past,future,rates.1,rates.2⟩,(le_min_iff.mp small).2⟩
  · have eq : (∫ t in 0..H, minusOne (f t).val) = ∫ t in 0..H, minusOne (g t).val := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le pos.le]
      exact fun t ht => congrArg (fun z : State => minusOne z.val) (source t ht.2)
    rw [eq]
    linarith only [cost,size,min_le_left (r/3) ε]

theorem Quiet.interior_near (hx : Quiet m x) (hm : 1 ≤ m) (finite : FiniteField x)
    (hr : 0 < r) (size : minusOne x.val ≤ 5*r) (pos : 0 < H) {ε : ℝ} (he : 0 < ε) :
    ∃ u g, Moment m r H x u g ∧ arcAction u H ≤ ε := by
  exact hx.prepared_near hm finite.preparable hr size pos he

theorem Quiet.interior (hx : Quiet m x) (hm : 1 ≤ m) (finite : FiniteField x)
    (hr : 0 < r) (size : minusOne x.val ≤ 5*r) (pos : 0 < H) :
    ∃ u g, Moment m r H x u g := by
  obtain ⟨u,g,p,_⟩ := hx.interior_near hm finite hr size pos hr
  exact ⟨u,g,p⟩

theorem Moment.read {u g : ℝ → State} (a : Moment m r H x u g) {t : ℝ} (ht : 0 ≤ t) :
    reading H u t = meanRow 1 x t := by
  rw [reading,a.future t ht]
  simp [meanRow,rows,key]

/-- Prescribe the release clock, expenditure, observation window
and depth of inspection. Every transverse slice has been quiet
throughout the past. The two signed signals then separate. -/
theorem interior_wave (pos : 0 < H) (hr : 0 < r) (small : r ≤ 1/64)
    (hh : 0 < h) (short : h ≤ 1/4) (hm : 1 ≤ m) :
    ∃ x y u g v f, FixedWave m r h x y ∧ Moment m r H x u g ∧ Moment m r H y v f ∧
      ∀ t ∈ Icc h (1/4), r^2*t/8 ≤ -(reading H u t).im ∧
        reading H v t = -reading H u t := by
  obtain ⟨x,y,pair,_,_⟩ := fixed_wave hr small hh short m hr
  obtain ⟨u,g,left⟩ := pair.left.interior hm pair.polynomials.1 hr pair.size pos
  obtain ⟨v,f,right⟩ := pair.right.interior hm pair.polynomials.2 hr
    (pair.equal.symm.trans_le pair.size) pos
  refine ⟨x,y,u,g,v,f,pair,left,right,fun t ht => ?_⟩
  have nn := hh.le.trans ht.1
  rw [left.read nn,right.read nn]
  exact ⟨pair.wave t ht,(pair.reflected t nn).2.2⟩

end
end APulso.Slice
