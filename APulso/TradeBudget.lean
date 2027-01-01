import APulso.CompanyTrade

/-! A list of transported classes has a common budget on the whole
trade interval. Normalize by the integral of the oriented net across
the same cut. The receiving and giving intervals each use their own
denominator. -/

namespace APulso.CutFlow
open Toromi Toromi.Sobolev Toromi.SuccessorProcedure TerminalRows Set MeasureTheory Real
noncomputable section

variable {u g : ℝ → State} {s T d l : ℝ} {F H : Finset Lattice} {k : ℕ} {n : ℝ → ℝ}

namespace Trade

variable (I : Trade u s T F d)

/-- The bound applies even when the contribution of each named key
changes sign within the interval. No regularity of n is required. -/
theorem named_absolute (run : Run u g s T)
    (share : ∀ q ∈ Icc I.a I.b, ShareBound (u q) F d l k (n q)) (ne : H.Nonempty) :
    (∑ p ∈ withReflections H, I.read (fun v => |exteriorWork v F d p|)) <
      l*√((2 * ((H.image fun p => ({p,-p} : Finset Lattice)).card : ℝ))/k) := by
  let C := l*√((2 * ((H.image fun p => ({p,-p} : Finset Lattice)).card : ℝ))/k)
  let f (p : Lattice) (q : ℝ) := |exteriorWork (u q) F d p|
  have each (p : Lattice) : ContinuousOn (f p) (Icc I.a I.b) := (I.continuous run p).abs
  have net := (shares_continuous run I.start I.span.le I.stop F d).1
  have less (q) (hq : q ∈ Icc I.a I.b) :
      (∑ p ∈ withReflections H, f p q) < C * signedCut (u q) F d := (share q hq).named ne
  have small := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    I.span (continuousOn_finsetSum (withReflections H) fun p _ => each p) (net.const_mul C)
    (fun q hq => (less q (Ioc_subset_Icc_self hq)).le)
    ⟨I.a,left_mem_Icc.mpr I.span.le,less _ (left_mem_Icc.mpr I.span.le)⟩
  rw [intervalIntegral.integral_finsetSum
    (fun p _ => (each p).intervalIntegrable_of_Icc I.span.le),
    intervalIntegral.integral_const_mul] at small
  unfold read
  rw [← Finset.sum_div]
  exact (div_lt_iff₀ I.pos).mpr small

/-- Sum the positive contributions of all named transported classes.
Each reflected pair is charged once in the class count. -/
theorem named_paid (run : Run u g s T)
    (share : ∀ q ∈ Icc I.a I.b, ShareBound (u q) F d l k (n q)) (ne : H.Nonempty) :
    (∑ p ∈ withReflections H, I.paid p) <
      l*√((2 * ((H.image fun p => ({p,-p} : Finset Lattice)).card : ℝ))/k) := by
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) (I.named_absolute run share ne)
  intro p _
  have c := I.continuous run p
  exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on I.span.le
    ((c.sup continuousOn_const).intervalIntegrable_of_Icc I.span.le)
    (c.abs.intervalIntegrable_of_Icc I.span.le)
    (fun _ _ => max_le (le_abs_self _) (abs_nonneg _))) I.pos.le

theorem named_paid_empty : (∑ p ∈ withReflections ∅, I.paid p) = 0 := by
  simp [withReflections]

/-- Taking the absolute value after integrating each key costs at
most the same budget. -/
theorem named_net (run : Run u g s T)
    (share : ∀ q ∈ Icc I.a I.b, ShareBound (u q) F d l k (n q)) (ne : H.Nonempty) :
    (∑ p ∈ withReflections H, |I.net p|) <
      l*√((2 * ((H.image fun p => ({p,-p} : Finset Lattice)).card : ℝ))/k) := by
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) (I.named_absolute run share ne)
  intro p _
  rw [Trade.net,read,abs_div,abs_of_pos (show 0 < I.total from I.pos)]
  apply div_le_div_of_nonneg_right _ I.pos.le
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun q => exteriorWork (u q) F d p) I.span.le

end Trade

/-- Choose a nonempty part of the reflected company and both closed
intervals. Their trades use the same
reflection classes with opposite orientations. Each budget applies
to every nonempty list chosen after the dates. -/
theorem CompanyReading.trade_budget {r a t b L δ M A : ℝ} {C E : Lattice → ℝ}
    {z : ℝ × ℝ} {S : Finset Lattice}
    (read : CompanyReading u g r a t b L δ M E (fun i x => historyCost C A k (u x) i) l z S)
    (run : Run u g s T) (sa : s ≤ a) (bt : b ≤ T) (allow : Allowance C)
    (factor : 1 ≤ A) (lp : 0 < l) (kp : 0 < k) (ne : F.Nonempty)
    (sub : F ⊆ withReflections S) :
    ∃ e f e' f', z.1 ∈ Ioo e f ∧ z.2 ∈ Ioo e' f' ∧
      Ioo e f ⊆ Ioo a t ∧ Ioo e' f' ⊆ Ioo t b ∧
      ∀ {x y x' y' : ℝ}, x < y → x' < y' → Icc x y ⊆ Ioo e f → Icc x' y' ⊆ Ioo e' f' →
      ∃ I : Trade u s T F 1, ∃ J : Trade u s T F (-1),
        I.a = x ∧ I.b = y ∧ J.a = x' ∧ J.b = y' ∧
        (∀ q ∈ Icc I.a I.b, ShareBound (u q) F 1 l k
          (∑ i ∈ F, receiving u g r q i)) ∧
        (∀ q ∈ Icc J.a J.b, ShareBound (u q) F (-1) l k
          (∑ i ∈ F, matched u g r q i)) ∧
        (∀ q ∈ Icc I.a I.b, ∀ i ∈ F, historyCost C A k (u q) i < l * LineWork.work (u q) i) ∧
        ∀ H : Finset Lattice, H.Nonempty →
          let cap := l*√((2 * ((H.image fun p => ({p,-p} : Finset Lattice)).card : ℝ))/k)
          (∑ p ∈ withReflections H, I.paid p) < cap ∧
          (∑ p ∈ withReflections H, J.paid p) < cap := by
  obtain ⟨e,f,e',f',hx,hy,left,right,pair⟩ := read.shared
  refine ⟨e,f,e',f',hx,hy,left,right,?_⟩
  intro x y x' y' xy xy' before after
  have sx := sa.trans (left (before (left_mem_Icc.mpr xy.le))).1.le
  have yt := (left (before (right_mem_Icc.mpr xy.le))).2.trans (read.late.1.trans read.late.2)
    |>.trans_le bt
  have sx' := sa.trans (read.early.1.trans read.early.2).le
    |>.trans (right (after (left_mem_Icc.mpr xy'.le))).1.le
  have yt' := (right (after (right_mem_Icc.mpr xy'.le))).2.trans_le bt
  have both (p) (hp : p ∈ Ioo e f) (q) (hq : q ∈ Ioo e' f') :=
    share_pair allow factor lp kp (fun i hi =>
      let h := pair i hi p hp q hq
      ⟨h.1,h.2.1⟩) ne sub
  have early (p) (hp : p ∈ Icc x y) := (both p (before hp) _ hy).1
  have late (q) (hq : q ∈ Icc x' y') := (both _ hx q (after hq)).2
  let I : Trade u s T F 1 :=
    ⟨x,y,sx,xy,yt,trade_pos run sx xy yt (fun p hp => (early p hp).cut_pos)⟩
  let J : Trade u s T F (-1) :=
    ⟨x',y',sx',xy',yt',trade_pos run sx' xy' yt' (fun q hq => (late q hq).cut_pos)⟩
  refine ⟨I,J,rfl,rfl,rfl,rfl,early,late,?_,?_⟩
  · intro q hq i hi
    have guard : historyCost C A k (u q) i < l * receiving u g r q i := by
      rcases mem_withReflections.mp (sub hi) with h|h
      · exact (pair i h q (before hq) _ hy).1
      simpa only [historyCost_neg allow,receiving_neg] using (pair (-i) h q (before hq) _ hy).1
    have pos := pos_of_mul_pos_right ((historyCost_nn allow factor k (u q) i).trans_lt guard) lp.le
    have le := receiving_le_import pos
    rw [one_mul] at le
    exact guard.trans_le (mul_le_mul_of_nonneg_left le lp.le)
  intro H nonempty
  exact ⟨I.named_paid run early nonempty,J.named_paid run late nonempty⟩

end
end APulso.CutFlow
