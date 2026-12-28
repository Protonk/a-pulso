import APulso.ContactBound

/-! A common interval of one-sided crossings. It need not be a
common interval of constant sign. -/

namespace APulso.Interference.Cosine
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure Toromi.PeriodicStability
open Toromi.Lifetime APulso.Slice APulso.Brocot Set
noncomputable section

namespace Contact

private theorem rise {a b : ℝ} {f g : ℝ → ℝ} (lt : a < b)
    (c : ContinuousOn f (Icc a b)) (d : ContinuousOn g (Icc a b))
    (law : ∀ x ∈ Ico a b, HasDerivWithinAt f (g x) (Ici x) x)
    (nn : ∀ x ∈ Icc a b, 0 ≤ g x) (pos : 0 < g a) : f a < f b := by
  have e := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le lt.le
    c (f' := g) (fun x hx => (law x ⟨hx.1.le,hx.2⟩).Ioi_of_Ici)
    (d.intervalIntegrable_of_Icc lt.le)
  rw [← sub_pos,← e]
  exact intervalIntegral.integral_pos lt d (fun _ h => nn _ ⟨h.1.le,h.2⟩) ⟨a,left_mem_Icc.mpr lt.le,pos⟩

/-- If a positively weighted derivative falls strictly, a function
that has returned to or below its starting value must keep falling. -/
theorem no_recovery {f g p : ℝ → ℝ} {s t : ℝ} (hs : 0 < s) (st : s < t)
    (c : ContinuousOn f (Icc 0 t)) (d : ContinuousOn g (Icc 0 t))
    (law : ∀ x ∈ Ico 0 t, HasDerivWithinAt f (g x) (Ici x) x)
    (pos : ∀ x, 0 < p x) (fall : StrictAntiOn (fun x => p x * g x) (Icc 0 t))
    (low : f s ≤ f 0) : f t < f s := by
  have sm : s ∈ Icc 0 t := ⟨hs.le,st.le⟩
  have neg : p s * g s < 0 := by
    by_contra! nn
    have sub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right st.le
    apply low.not_gt
    apply rise hs (c.mono sub) (d.mono sub)
      (fun x hx => law x ⟨hx.1,hx.2.trans st⟩)
    · exact fun x hx => nonneg_of_mul_nonneg_right
        (nn.trans (fall.antitoneOn (sub hx) sm hx.2)) (pos _)
    exact pos_of_mul_pos_right (nn.trans_lt (fall (left_mem_Icc.mpr (hs.trans st).le) sm hs))
      (pos _).le
  have sub : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs.le
  rw [← neg_lt_neg_iff]
  apply rise st (c.neg.mono sub) (d.neg.mono sub)
    (fun x hx => (law x ⟨hs.le.trans hx.1,hx.2⟩).neg)
  · intro x hx
    exact (neg_pos.mpr (neg_of_mul_neg_right
      ((fall.antitoneOn sm (sub hx) hx.1).trans_lt neg) (pos _).le)).le
  exact neg_pos.mpr (neg_of_mul_neg_right neg (pos _).le)

variable {z : ℤ → ℝ → ℂ} {t T : ℝ}

def test (z : ℤ → ℝ → ℂ) (x : ℝ) := 2 * order z 2 x + 15 * order z 1 x

theorem falling (h : Chain z 1 1 2 T) (ht : t < T)
    (sign : ∀ x ∈ Icc 0 t, test z x < 0) :
    StrictAntiOn (fun x => Real.exp (15/2*x) * order z 1 x) (Icc 0 t) := by
  let p := fun x : ℝ => Real.exp (15/2*x)
  intro a ha b hb ab
  have sub : Icc a b ⊆ Ico 0 T :=
    fun _ hx => ⟨ha.1.trans hx.1,(hx.2.trans hb.2).trans_lt ht⟩
  have cp : ContinuousOn p (Icc a b) := by unfold p; fun_prop
  have cf := (cp.mul ((order_cont h 1).mono sub)).neg
  have cg : ContinuousOn (fun x => -(p x * test z x / 2)) (Icc a b) := by
    have a := (order_cont h 2).mono sub
    have b := (order_cont h 1).mono sub
    unfold test
    fun_prop
  have law (x) (hx : x ∈ Ico a b) :
      HasDerivWithinAt (fun y => -(p y * order z 1 y)) (-(p x * test z x / 2)) (Ici x) x := by
    have dp : HasDerivAt p (p x * (15/2)) x := by
      simpa [p] using ((hasDerivAt_id' x).const_mul (15/2)).exp
    apply (dp.hasDerivWithinAt.mul (order_rate h 1 x (sub ⟨hx.1,hx.2.le⟩))).neg.congr_deriv
    unfold test
    ring
  have good (x) (hx : x ∈ Icc a b) : 0 < -(p x * test z x / 2) :=
    neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _)
      (sign x ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩)) (by norm_num))
  have cmp := rise ab cf cg law (fun x hx => (good x hx).le)
    (good _ (left_mem_Icc.mpr ab.le))
  exact neg_lt_neg_iff.mp cmp

theorem window (M : ℝ) :
    ∃ δ > (0:ℝ), δ ≤ 1/4 ∧ ∀ (z : ℤ → ℝ → ℂ) (t T : ℝ), Chain z 1 1 2 T →
      0 ≤ t → t < T → t < δ → (∀ j, ∀ x ∈ Icc 0 t, ‖z j x‖ ≤ M) →
      test z 0 ≤ -(1/4) → ∀ x ∈ Icc 0 t, test z x < 0 := by
  obtain ⟨a,A⟩ := bound M 3
  obtain ⟨b,B⟩ := bound M 2
  let K := 1 + |2*a + 15*b|
  have pos : 0 < K := by unfold K; positivity
  refine ⟨min (1/4) (1/(4*K)),by positivity,min_le_left ..,?_⟩
  intro z t T h ht live short box start x hx
  have sub : Icc 0 t ⊆ Ico 0 T := fun y hy => ⟨hy.1,hy.2.trans_lt live⟩
  have ct : ContinuousOn (test z) (Icc 0 t) :=
    (((order_cont h 2).mono sub).const_mul _).add (((order_cont h 1).mono sub).const_mul _)
  have cmp := image_le_of_deriv_right_le_deriv_boundary ct
    (f' := fun s => 2 * order z 3 s + 15 * order z 2 s)
    (fun s hs => ((order_rate h 2 s (sub ⟨hs.1,hs.2.le⟩)).const_mul _).add
      ((order_rate h 1 s (sub ⟨hs.1,hs.2.le⟩)).const_mul _))
    (B := fun s => K*s-1/4) (B' := fun _ => K)
    (by simpa using start) (by fun_prop)
    (fun s _ => by simpa using (((hasDerivAt_id' s).const_mul K).sub_const (1/4)).hasDerivWithinAt)
    (fun s hs => by
      have rows := fun j => box j s ⟨hs.1,hs.2.le⟩
      have upper := (le_abs_self _).trans (A z s hs.1 rows)
      have lower := (le_abs_self _).trans (B z s hs.1 rows)
      unfold K
      linarith only [upper,lower,le_abs_self (2*a+15*b)])
  have early := (lt_div_iff₀ (show 0 < 4*K by positivity)).mp
    (hx.2.trans_lt (lt_min_iff.mp short).2)
  exact (cmp hx).trans_lt (by linarith)

end Contact

/-- One interval for the entire observation class. If the left
neighbour no longer helps at a positive date, its effect becomes
strictly smaller at every later date inside the interval. -/
theorem no_return :
    ∃ δ > (0:ℝ), ∀ (u : State) (T : ℝ), InWind u 0 → Recipient (trace u 0) →
      T ∈ (flowPrefix u).attained →
      effect u (V (-1)) u.val (V 0) = 0 → rowWork u (V (-1)) ≤ -4 →
      0 ≤ erasureGap u (V (-1)) (V 0) → Stock (initial u) (20 * weight 2) →
      ∀ s t, 0 < s → s < t → t < T → t < δ →
      let D := fun x => contact (PeriodicIVP.flow.value u x) x (-1)
      D s ≤ 0 → D t < D s := by
  obtain ⟨δ,pos,small,win⟩ := Contact.window (2 * (20 * weight 2))
  refine ⟨δ,pos,?_⟩
  intro u T h r live zero loss gap cap s t hs st lt early D low
  have ht := (hs.trans st).le
  have chain := h.law live
  have rows := h.short_bound ((exactWeight u).live_prefix ht lt.le live)
    (early.le.trans small) cap
  have start : Contact.test (trace u) 0 ≤ -(1/4) := by
    rw [Contact.test,Contact.launch,Contact.launch]
    exact h.decision (r.centre h ((hs.trans st).trans lt) live) zero loss gap cap
  have fall := Contact.falling chain lt (win _ _ _ chain ht lt early rows start)
  have sub : Icc 0 t ⊆ Ico 0 T := fun _ hx => ⟨hx.1,hx.2.trans_lt lt⟩
  have le : Contact.order (trace u) 0 s ≤ Contact.order (trace u) 0 0 := by
    rw [Contact.zero,Contact.zero,PeriodicIVP.flow.initial,← h.left,zero]
    exact low
  have e := Contact.no_recovery hs st ((Contact.order_cont chain 0).mono sub)
    ((Contact.order_cont chain 1).mono sub)
    (fun x hx => Contact.order_rate chain 0 x (sub ⟨hx.1,hx.2.le⟩))
    (p := fun x => Real.exp (15/2*x)) (fun _ => Real.exp_pos _) fall le
  rw [Contact.zero,Contact.zero] at e
  exact e

end
end APulso.Interference.Cosine
