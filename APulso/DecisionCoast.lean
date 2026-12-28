import APulso.ContactDecision
import APulso.HelpGap

/-! The decision uses two right derivatives of the recipient. It applies
to an attained coast and puts no cutoff on the other transverse rows. -/

namespace APulso.Interference.Cosine
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability Toromi.Lifetime
open APulso.Brocot APulso.Slice Set Filter Topology
open Complex (I)
noncomputable section

def initial (u : State) (j : ℤ) := u.val (V j) 2

theorem trace_start (u : State) (j : ℤ) : trace u j 0 = initial u j := by
  rw [trace_eq,PeriodicIVP.flow.initial]; rfl

/-- Measurements on just the central velocity. -/
structure Recipient (v : ℝ → ℂ) : Prop where
  start : v 0 = 1
  first : jet 1 v 0 = 4*I
  second : jet 2 v 0 = -5-10*I

variable {u : State} {T : ℝ}

theorem Recipient.centre (r : Recipient (trace u 0)) (h : InWind u 0)
    (pos : 0 < T) (live : T ∈ (flowPrefix u).attained) : Contact.Centre (initial u) := by
  have a := r.start
  have b := r.first
  have c := r.second
  rw [trace_start] at a
  rw [(h.law live).jet_eq 1 0 (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,pos⟩)] at b
  rw [(h.law live).jet_eq 2 0 (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,pos⟩)] at c
  change Contact.layer (trace u) 1 0 0 0 = _ at b
  change Contact.layer (trace u) 2 0 0 0 = _ at c
  norm_num [Contact.layer_step,Contact.layer_zero,trace_start,a] at b c
  have br := congrArg Complex.re b
  have bi := congrArg Complex.im b
  have cr := congrArg Complex.re c
  have ci := congrArg Complex.im c
  refine ⟨a,?_,?_⟩ <;> apply Complex.ext <;>
    norm_num [Complex.mul_re,Complex.mul_im] at br bi cr ci ⊢ <;> linarith

theorem Contact.launch (u : State) (n : ℕ) : order (trace u) n 0 = reading n (initial u) := by
  rw [at_launch]
  simp only [trace_start]

theorem InWind.growth (h : InWind u 0) (r : Recipient (trace u 0))
    (pos : 0 < T) (live : T ∈ (flowPrefix u).attained) :
    gain u (V 0) = 0 ∧
    HasDerivWithinAt (fun t => gain (PeriodicIVP.flow.value u t) (V 0)) 11 (Ici 0) 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < gain (PeriodicIVP.flow.value u t) (V 0) := by
  let p := fun t => gain (PeriodicIVP.flow.value u t) (V 0)
  let v := fun n => jet n (trace u 0)
  have chain := h.law live
  have ht : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,pos⟩
  have e (t : ℝ) (a : t ∈ Ico 0 T) : p t = (star (v 0 t) * v 1 t).re := by
    have wind := h.later ((exactWeight u).live_prefix a.1 a.2.le live)
    dsimp only [p,v]
    rw [wind.centre_gain,Complex.sq_norm,Complex.normSq_apply,chain.jet_eq 0 0 a,chain.jet_eq 1 0 a]
    simp only [Chain.layer,trace_eq,contact,Slice.factor]
    norm_num
    ring
  have start : v 0 0 = 1 := r.start
  have first : v 1 0 = 4*I := r.first
  have second : v 2 0 = -5-10*I := r.second
  have zero : p 0 = 0 := by rw [e _ ht,start,first]; norm_num
  have x := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt 0 (chain.jet_rate 0 0 0 ht)
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 (x.mul (chain.jet_rate 1 0 0 ht))
  have rate : HasDerivWithinAt p 11 (Ici 0) 0 := by
    apply (d.congr_of_eventuallyEq_of_mem _ self_mem_Ici).congr_deriv
    · change (star (v 1 0) * v 1 0 + star (v 0 0) * v 2 0).re = 11
      norm_num [start,first,second,Complex.mul_re,Complex.mul_im]
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)]
      with t l lt using e _ ⟨l,lt⟩
  exact ⟨by simpa only [p,PeriodicIVP.flow.initial] using zero,rate,
    positive_after zero rate (by norm_num)⟩

theorem InWind.test_and_work (h : InWind u 0) (centre : Contact.Centre (initial u))
    (zero : effect u (V (-1)) u.val (V 0) = 0) (loss : rowWork u (V (-1)) ≤ -4)
    (gap : 0 ≤ erasureGap u (V (-1)) (V 0)) (cap : Stock (initial u) (20 * weight 2)) :
    2 * Contact.reading 2 (initial u) + 15 * Contact.reading 1 (initial u) ≤ -(1/4) ∧
    (Contact.reading 1 (initial u) ≤ 0 → 0 < rowWork u (V 1)) := by
  let c := initial u
  let a := -(c (-1)).re
  have speed : factor 1 1 2 0 = -I := by norm_num [factor]; ring
  rw [h.left,contact,speed] at zero
  rw [h.gap,speed,Complex.sq_norm,Complex.sq_norm] at gap
  rw [h.work_at,speed] at loss
  change (star (c 0) * (-I * c (-1))).re = 0 at zero
  change 0 ≤ Complex.normSq (-I * (c (-1) + c 1)) - Complex.normSq (-I * c 1) at gap
  change (star (c (-1)) * (-I * (c (-2) + c 0))).re ≤ -4 at loss
  have start : c 0 = 1 := centre.start
  have left : c (-1) = -(a:ℂ) := by
    norm_num [start,Complex.mul_re,Complex.mul_im] at zero
    apply Complex.ext <;> simp [a,zero]
  have right : c 1 = -4 + I - c (-1) := centre.velocities.1
  norm_num [right,start,left,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at loss gap
  have nn : 0 ≤ a := by nlinarith
  have budget : 2*|(c (-2)).re| + 5*|(c (-3)).im| ≤ 20 := by
    have s : 2*|(c (-2)).re| + 5*‖c (-3)‖ ≤ 20 := centre.budget cap
    linarith [Complex.abs_im_le_norm (c (-3))]
  rw [(centre.orders left).1,(centre.orders left).2]
  have work : 4 ≤ a*(c (-2)).im := by linarith
  refine ⟨Contact.price nn work budget,?_⟩
  intro first
  have lim : a ≤ 11/4 := by linarith [le_abs_self (c (-2)).re,abs_nonneg (c (-3)).im]
  have y : 0 < (c (-2)).im := pos_of_mul_pos_right (by linarith : 0 < a*(c (-2)).im) nn
  rw [h.work_at,speed]
  change 0 < (star (c 1) * (-I * (c 0 + c 2))).re
  have two : c 2 = -6*I - c (-2) := centre.velocities.2
  norm_num [right,left,two,start,Complex.mul_re,Complex.mul_im]
  nlinarith only [first,lim,mul_nonneg (by linarith : 0 ≤ 4-a) y.le]

theorem InWind.decision (h : InWind u 0) (centre : Contact.Centre (initial u))
    (zero : effect u (V (-1)) u.val (V 0) = 0) (loss : rowWork u (V (-1)) ≤ -4)
    (gap : 0 ≤ erasureGap u (V (-1)) (V 0)) (cap : Stock (initial u) (20 * weight 2)) :
    2 * Contact.reading 2 (initial u) + 15 * Contact.reading 1 (initial u) ≤ -(1/4) :=
  (h.test_and_work centre zero loss gap cap).1

theorem InWind.threshold (h : InWind u 0) (centre : Contact.Centre (initial u))
    (zero : effect u (V (-1)) u.val (V 0) = 0) (loss : rowWork u (V (-1)) ≤ -4)
    (gap : 0 ≤ erasureGap u (V (-1)) (V 0)) (cap : Stock (initial u) (20 * weight 2)) :
    1/68 ≤ |Contact.reading 1 (initial u)| ∨ 1/68 ≤ |Contact.reading 2 (initial u)| := by
  by_contra! small
  linarith only [h.decision centre zero loss gap cap,small.1,small.2,
    neg_le_abs (Contact.reading 1 (initial u)),neg_le_abs (Contact.reading 2 (initial u))]

theorem InWind.sign (h : InWind u 0) (r : Recipient (trace u 0))
    (pos : 0 < T) (live : T ∈ (flowPrefix u).attained)
    (zero : effect u (V (-1)) u.val (V 0) = 0) (loss : rowWork u (V (-1)) ≤ -4)
    (gap : 0 ≤ erasureGap u (V (-1)) (V 0)) (cap : Stock (initial u) (20 * weight 2)) :
    let D := fun t =>
      let v := PeriodicIVP.flow.value u t
      effect v (V (-1)) v.val (V 0)
    ∀ᶠ t in 𝓝[>] (0:ℝ), if 0 < Contact.reading 1 (initial u) then 0 < D t else D t < 0 := by
  intro D
  have bound := h.decision (r.centre h pos live) zero loss gap cap
  rw [← Contact.launch,← Contact.launch] at bound
  have eq : ∀ᶠ t in 𝓝[>] (0:ℝ), D t = Contact.order (trace u) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT pos] with t ht
    rw [Contact.zero]
    exact (h.later ((exactWeight u).live_prefix ht.1.le ht.2.le live)).left
  have start : Contact.order (trace u) 0 0 = 0 := by
    rw [Contact.zero,PeriodicIVP.flow.initial,← h.left,zero]
  have quiet (l : ℕ) (hl : l < 1) : Contact.order (trace u) l 0 = 0 := by
    rw [show l = 0 by omega,start]
  rw [← Contact.launch]
  rcases lt_trichotomy (Contact.order (trace u) 1 0) 0 with neg|flat|pos'
  · simp only [if_neg neg.not_gt]
    filter_upwards [eq,Contact.negative (h.law live) pos quiet neg] with t e d
    exact e.trans_lt d
  · simp only [if_neg flat.le.not_gt]
    have hit : Contact.order (trace u) 2 0 < 0 := by linarith
    have prior (l : ℕ) (hl : l < 2) : Contact.order (trace u) l 0 = 0 := by
      interval_cases l
      · exact start
      exact flat
    filter_upwards [eq,Contact.negative (h.law live) pos prior hit] with t e d
    exact e.trans_lt d
  simp only [if_pos pos']
  filter_upwards [eq,Contact.positive (h.law live) pos quiet pos'] with t e d
  exact d.trans_eq e.symm

/-- The marked donor is already giving up work. Its effect has a
strict sign on some right interval. Which sign can depend on the coast. -/
theorem InWind.departure (h : InWind u 0) (r : Recipient (trace u 0))
    (pos : 0 < T) (live : T ∈ (flowPrefix u).attained)
    (zero : effect u (V (-1)) u.val (V 0) = 0) (loss : rowWork u (V (-1)) ≤ -4)
    (gap : 0 ≤ erasureGap u (V (-1)) (V 0)) (cap : Stock (initial u) (20 * weight 2)) :
    let D := fun t =>
      let v := PeriodicIVP.flow.value u t
      effect v (V (-1)) v.val (V 0)
    (∀ᶠ t in 𝓝[>] (0:ℝ), 0 < D t) ∨ (∀ᶠ t in 𝓝[>] (0:ℝ), D t < 0) := by
  have d := h.sign r pos live zero loss gap cap
  by_cases hi : 0 < Contact.reading 1 (initial u)
  · left; simpa only [if_pos hi] using d
  right; simpa only [if_neg hi] using d

/-- A sign test for the existence of any direct donor at this recipient. -/
theorem InWind.donors (h : InWind u 0) (r : Recipient (trace u 0))
    (pos : 0 < T) (live : T ∈ (flowPrefix u).attained)
    (zero : effect u (V (-1)) u.val (V 0) = 0) (loss : rowWork u (V (-1)) ≤ -4)
    (gap : 0 ≤ erasureGap u (V (-1)) (V 0)) (cap : Stock (initial u) (20 * weight 2)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), let v := PeriodicIVP.flow.value u t
      (∃ k, rowWork v k < 0 ∧ 0 < effect v k v.val (V 0)) ↔
        0 < Contact.reading 1 (initial u) := by
  have d := h.sign r pos live zero loss gap cap
  have l := (opening_work u (V (-1))).eventually_lt_const (loss.trans_lt (by norm_num : (-4:ℝ) < 0))
  by_cases hi : 0 < Contact.reading 1 (initial u)
  · filter_upwards [d,l] with t ht hl
    exact iff_of_true ⟨V (-1),hl,by simpa only [if_pos hi] using ht⟩ hi
  have right := (h.test_and_work (r.centre h pos live) zero loss gap cap).2 (le_of_not_gt hi)
  filter_upwards [d,l,(opening_work _ _).eventually_const_lt right,Ioo_mem_nhdsGT pos]
    with t ht hl hr time
  have wind := h.later ((exactWeight u).live_prefix time.1.le time.2.le live)
  apply iff_of_false _ hi
  intro donor
  have a := (wind.only_left hl hr.le).mp donor
  rw [← wind.left] at a
  simp only [if_neg hi] at ht
  exact ht.not_gt a

end
end APulso.Interference.Cosine
