import APulso.Balanced
import APulso.RowLinearity

/-! No finite list of linear scalar tests separates compactly supported
profiles, even if we require a positive first difference and a size cap.
The proof eliminates one reading at a time, using later starts. -/

namespace APulso.Nine
open Set
noncomputable section

/-- The velocity profile and its slope vanish outside the open replay interval. -/
structure Pulse (s H A : ℝ) where
  f : ℝ → ℝ
  slope : ℝ → ℝ
  deriv : ∀ t, HasDerivAt f (slope t) t
  cont : Continuous slope
  bound : ∀ t ∈ Icc s H, |f t| ≤ A
  off : ∀ t, t ≤ s ∨ H ≤ t → f t = 0 ∧ slope t = 0

namespace Pulse

variable {s H A : ℝ}

theorem continuous (a : Pulse s H A) : Continuous a.f :=
  continuous_iff_continuousAt.mpr fun t => (a.deriv t).continuousAt

def combine (a b : Pulse s H A) (p q : ℝ) (cap : |p| + |q| ≤ 1) : Pulse s H A where
  f := mix p q a.f b.f
  slope := mix p q a.slope b.slope
  deriv t := ((a.deriv t).const_mul p).add ((b.deriv t).const_mul q)
  cont := (a.cont.const_mul p).add (b.cont.const_mul q)
  bound t ht := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (a.bound t ht) (abs_nonneg p))
      (mul_le_mul_of_nonneg_left (b.bound t ht) (abs_nonneg q))).trans
        (by
          rw [← add_mul]
          exact mul_le_of_le_one_left ((abs_nonneg _).trans (a.bound t ht)) cap)
  off t ht := by simp [mix, (a.off t ht).1, (b.off t ht).1, (a.off t ht).2, (b.off t ht).2]

/-- The beginning is after r. There is a positive value before d
and no opposing value through d. -/
def Begins (a : Pulse s H A) (r : ℝ) : Prop :=
  (∀ t ≤ r, a.f t = 0) ∧ ∃ d < H, (∀ t ∈ Icc s d, 0 ≤ a.f t) ∧
    ∃ x ∈ Ico s d, 0 < a.f x

theorem bump (pos : 0 < A) {r : ℝ} (sr : s ≤ r) (rh : r < H) :
    ∃ a : Pulse s H A, (∀ x, 0 ≤ a.f x) ∧ a.Begins r := by
  let u (t : ℝ) := (t-r) * (H-t)
  let c := A / ((H-s)^2)^2
  have sh := sr.trans_lt rh
  have hc : 0 < c := by unfold c; have := sub_pos.mpr sh; positivity
  let a (t : ℝ) := c * (max 0 (u t))^2
  let a' (t : ℝ) := c * (2 * max 0 (u t) * (1 * (H-t) + (t-r) * -1))
  have da (t : ℝ) : HasDerivAt a (a' t) t :=
    ((square_pos_part _).comp t (((hasDerivAt_id' t).sub_const r).mul
      ((hasDerivAt_id' t).const_sub H))).const_mul c
  have bound (t : ℝ) (ht : t ∈ Icc s H) : |a t| ≤ A := by
    have le : max 0 (u t) ≤ (H-s)^2 := by
      apply max_le (sq_nonneg _)
      rw [sq]
      exact mul_le_mul (by linarith [ht.2] : t-r ≤ H-s)
        (by linarith [ht.1]) (sub_nonneg.mpr ht.2) (sub_nonneg.mpr sh.le)
    rw [abs_of_nonneg (show 0 ≤ a t by unfold a; positivity)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) le 2) hc.le).trans
    exact (div_mul_cancel₀ _ (by have := sub_pos.mpr sh; positivity)).le
  have off (t : ℝ) (ht : t ≤ r ∨ H ≤ t) : a t = 0 ∧ a' t = 0 := by
    have h : u t ≤ 0 := by
      rcases ht with h|h
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (h.trans rh.le))
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (rh.le.trans h)) (sub_nonpos.mpr h)
    simp [a,a',max_eq_left h]
  refine ⟨⟨a,a',da,by unfold a' u; fun_prop,bound,fun t ht =>
    off t (ht.imp_left (fun h => h.trans sr))⟩,
    (fun t => show 0 ≤ a t by unfold a; positivity),fun t ht => (off t (.inl ht)).1,?_⟩
  obtain ⟨d,rd,dh⟩ := exists_between rh
  obtain ⟨x,rx,xd⟩ := exists_between rd
  refine ⟨d,dh,fun t _ => show 0 ≤ a t by unfold a; positivity,x,⟨sr.trans rx.le,xd⟩,?_⟩
  have p : 0 < u x := mul_pos (sub_pos.mpr rx) (sub_pos.mpr (xd.trans dh))
  change 0 < a x
  rw [show a x = c * (u x)^2 by simp [a,max_eq_right p.le]]
  positivity

/-- The only property of a reading needed for finite elimination. -/
structure Reading (s H A : ℝ) where
  gives : Pulse s H A → ℝ → Prop
  total : ∀ a, ∃ x, gives a x
  linear : ∀ {a b x y}, gives a x → gives b y → ∀ p q (cap : |p|+|q| ≤ 1),
    gives (a.combine b p q cap) (p*x + q*y)

private theorem cancel (x y : ℝ) (ne : y ≠ 0) :
    ∃ p q : ℝ, 0 < p ∧ |p|+|q| ≤ 1 ∧ p*x + q*y = 0 := by
  let p := (1+|x/y|)⁻¹
  have hp : 0 < p := by unfold p; positivity
  refine ⟨p,-p*(x/y),hp,?_,?_⟩
  · rw [abs_mul, abs_neg, abs_of_pos hp]
    calc
      _ = p * (1+|x/y|) := by ring
      _ ≤ 1 := (inv_mul_cancel₀ (by positivity : 1+|x/y| ≠ 0)).le
  rw [mul_assoc,div_mul_cancel₀ _ ne]
  ring

/-- One fixed pulse cancels all listed readings. A second, later pulse
can cancel a new reading without altering the first pulse's beginning. -/
theorem finite_silence (pos : 0 < A) (tests : List (Reading s H A)) {r : ℝ}
    (sr : s ≤ r) (rh : r < H) :
    ∃ a : Pulse s H A, a.Begins r ∧ ∀ R ∈ tests, R.gives a 0 := by
  induction tests generalizing r with
  | nil =>
    obtain ⟨a,_,h⟩ := bump pos sr rh
    exact ⟨a,h,by simp⟩
  | cons R rs ih =>
    obtain ⟨a,⟨off,d,dh,nonneg,x,hx,h⟩,ha⟩ := ih sr rh
    have sd := hx.1.trans hx.2.le
    obtain ⟨b,⟨late,rest⟩,hb⟩ := ih sd dh
    obtain ⟨y,hy⟩ := R.total b
    have rd : r ≤ d := by
      by_contra! bad
      exact h.ne' (off x (hx.2.le.trans bad.le))
    by_cases ne : y = 0
    · subst y
      refine ⟨b,⟨fun t ht => late t (ht.trans rd),rest⟩,?_⟩
      simpa using And.intro hy hb
    obtain ⟨z,hz⟩ := R.total a
    obtain ⟨p,q,hp,cap,eq⟩ := cancel z y ne
    refine ⟨a.combine b p q cap,⟨?_,d,dh,?_,x,hx,?_⟩,?_⟩
    · intro t ht
      simp [combine,mix,off t ht,late t (ht.trans rd)]
    · intro t ht
      simpa [combine,mix,late t ht.2] using mul_nonneg hp.le (nonneg t ht)
    · simpa [combine,mix,late x hx.2.le] using mul_pos hp h
    · intro T hT
      rcases List.mem_cons.mp hT with rfl|ht
      · exact eq ▸ T.linear hz hy p q cap
      simpa using T.linear (ha T ht) (hb T ht) p q cap

end Pulse
end
end APulso.Nine
