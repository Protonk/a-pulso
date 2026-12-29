import APulso.OddPair
import Mathlib.Analysis.Calculus.MeanValue

/-! The real rows after multiplication by i^j. For a positive start on
the central row alone, the rows and their successive gaps stay positive
on the whole remainder of the interval, including the right endpoint. -/

namespace APulso.OddPair
open Set Filter Real
open scoped Topology
noncomputable section

variable {s H t : ℝ} {f r : ℝ → ℝ}

theorem weighted (q b : ℝ) (c : ContinuousOn f (Icc s H))
    (h : ∀ x ∈ Ico s H, HasDerivWithinAt f (r x) (Ici x) x)
    (up : ∀ x ∈ Ico s H, 0 ≤ r x + q * (f x - b)) :
    MonotoneOn (fun x => exp (q*x) * (f x - b)) (Icc s H) := by
  let F := fun x => exp (q*x) * (f x - b)
  let R := fun x => exp (q*x) * (r x + q * (f x - b))
  have cf : ContinuousOn F (Icc s H) :=
    (show Continuous (fun x => exp (q*x)) by fun_prop).continuousOn.mul
      (c.sub continuousOn_const)
  have df : ∀ x ∈ Ico s H, HasDerivWithinAt F (R x) (Ici x) x := by
    intro x hx
    have ed := ((hasDerivAt_id' x).const_mul q).exp
    exact (ed.hasDerivWithinAt.mul ((h x hx).sub_const b)).congr_deriv (by dsimp [R]; ring)
  intro x hx y hy xy
  have sub : Ico x H ⊆ Ico s H := Ico_subset_Ico_left hx.1
  exact image_le_of_deriv_right_le_deriv_boundary
    (continuousOn_const (c := F x)) (fun z _ => hasDerivWithinAt_const z _ _)
    le_rfl (cf.mono (Icc_subset_Icc_left hx.1)) (fun z hz => df z (sub hz))
    (fun z hz => mul_nonneg (exp_pos _).le (up z (sub hz))) ⟨xy,hy.2⟩

private theorem lower_bound (q b : ℝ) (c : ContinuousOn f (Icc s H))
    (h : ∀ x ∈ Ico s H, HasDerivWithinAt f (r x) (Ici x) x)
    (init : b ≤ f s) (up : ∀ x ∈ Ico s H, 0 ≤ r x + q * (f x - b))
    (ht : t ∈ Icc s H) : b ≤ f t := by
  have le := weighted q b c h up (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  exact sub_nonneg.mp <| (mul_nonneg_iff_of_pos_left (exp_pos (q*t))).mp <|
    (mul_nonneg (exp_pos _).le (sub_nonneg.mpr init)).trans le

private theorem rise (q : ℝ) (c : ContinuousOn f (Icc s H))
    (h : ∀ x ∈ Ico s H, HasDerivWithinAt f (r x) (Ici x) x) (init : 0 ≤ f s)
    (up : ∀ x ∈ Ico s H, 0 ≤ r x + q * f x)
    (strict : 0 < f s ∨ ∀ x ∈ Ioo s H, 0 < r x + q * f x)
    (ht : t ∈ Ioc s H) : 0 < f t := by
  have mono : MonotoneOn (fun x => exp (q*x) * f x) (Icc s H) := by
    simpa only [sub_zero] using weighted q 0 c h (by simpa only [sub_zero] using up)
  have hs := left_mem_Icc.mpr (ht.1.le.trans ht.2)
  have ht' := Ioc_subset_Icc_self ht
  rcases strict with start|pos
  · exact (mul_pos_iff_of_pos_left (exp_pos (q*t))).mp <|
      (mul_pos (exp_pos _) start).trans_le (mono hs ht' ht.1.le)
  by_contra! stop
  have zero (x) (hx : x ∈ Icc s t) : f x = 0 := by
    have mem : x ∈ Icc s H := ⟨hx.1,hx.2.trans ht.2⟩
    have lo := (mul_nonneg (exp_pos _).le init).trans (mono hs mem hx.1)
    have hi := (mono mem ht' hx.2).trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le stop)
    exact (mul_eq_zero.mp (hi.antisymm lo)).resolve_left (exp_pos _).ne'
  obtain ⟨x,sx,xt⟩ := exists_between ht.1
  have flat : HasDerivWithinAt f 0 (Ici x) x := by
    apply (hasDerivWithinAt_const x _ (0:ℝ)).congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds sx xt)] with y hy
    exact zero y hy
  have eq := (uniqueDiffWithinAt_Ici x).eq_deriv _ (h x ⟨sx.le,xt.trans_le ht.2⟩) flat
  have bad := pos x ⟨sx,xt.trans_le ht.2⟩
  simp [eq,zero x ⟨sx.le,xt.le⟩] at bad

variable {a : ℕ → ℝ → ℝ}

private def gap (a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) := a j t - a (j+1) t

private def first (a : ℕ → ℝ → ℝ) (t : ℝ) :=
  (1/2 - step t) * gap a 0 t + (1 - 3*step t) * a 1 t + step t * a 2 t

private def source (a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  (2*(j:ℝ) + 3 - step t) * a (j+2) t +
    step t * gap a j t + step t * a (j+3) t

/-- Three scalar equations arranged so that each off-diagonal term
has a nonnegative coefficient. The first gap uses a constant rate 3/2. -/
private structure System (a : ℕ → ℝ → ℝ) (s H : ℝ) : Prop where
  cont : ∀ j, ContinuousOn (a j) (Icc s H)
  row : ∀ j, ∀ t ∈ Ico s H, HasDerivWithinAt (a (j+1))
    (-rate (j+1)*a (j+1) t + step t*(gap a j t + gap a (j+1) t)) (Ici t) t
  start : ∀ t ∈ Ico s H, HasDerivWithinAt (gap a 0)
    (-(3/2)*gap a 0 t + first a t) (Ici t) t
  next : ∀ j, ∀ t ∈ Ico s H, HasDerivWithinAt (gap a (j+1))
    (-rate (j+1)*gap a (j+1) t + source a j t) (Ici t) t
  hs : 0 ≤ s
  init : 0 < gap a 0 s
  zero : ∀ j, a (j+1) s = 0

private theorem System.gcont (u : System a s H) (j) :
    ContinuousOn (gap a j) (Icc s H) :=
  (u.cont j).sub (u.cont (j+1))

private theorem System.step_bounds (u : System a s H) (ht : t ∈ Ico s H) :
    0 < step t ∧ step t ≤ 1/4 := by
  unfold step
  exact ⟨by positivity,div_le_div_of_nonneg_right
    (exp_le_one_iff.mpr (neg_nonpos.mpr (u.hs.trans ht.1))) (by norm_num)⟩

variable {b : ℝ}

/-- Any nonpositive lower bound on all gaps gives a lower bound
four times closer to zero on all rows above the centre. -/
private theorem System.row_bound (u : System a s H) (hb : b ≤ 0)
    (low : ∀ j, ∀ x ∈ Icc s H, b ≤ gap a j x) (j : ℕ) (ht : t ∈ Icc s H) :
    b/4 ≤ a (j+1) t := by
  refine lower_bound (rate (j+1)) _ (u.cont _) (u.row j)
    (by rw [u.zero j]; linarith) ?_ ht
  intro x hx
  have hx' := Ico_subset_Icc_self hx
  obtain ⟨dp,ds⟩ := u.step_bounds hx
  have le : 2 * step x ≤ rate (j+1)/4 := by
    simp only [rate,Nat.cast_add,Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have lo := mul_le_mul_of_nonneg_left (add_le_add (low j x hx') (low (j+1) x hx')) dp.le
  linarith only [lo,mul_le_mul_of_nonpos_right le hb]

private theorem System.improve (u : System a s H) (hb : b ≤ 0)
    (low : ∀ j, ∀ x ∈ Icc s H, b ≤ gap a j x)
    (j : ℕ) (ht : t ∈ Icc s H) : b/2 ≤ gap a j t := by
  have rows (j) {x} (hx : x ∈ Icc s H) := u.row_bound hb low j hx
  cases j with
  | zero =>
    refine lower_bound (3/2) _ (u.gcont _) u.start (by linarith [u.init]) ?_ ht
    intro x hx
    obtain ⟨dp,ds⟩ := u.step_bounds hx
    have hx' := Ico_subset_Icc_self hx
    have lo₀ := mul_le_mul_of_nonneg_left (low 0 x hx') (show 0 ≤ 1/2 - step x by linarith)
    have lo₁ := mul_le_mul_of_nonneg_left (rows 0 hx') (show 0 ≤ 1 - 3*step x by linarith)
    have lo₂ := mul_le_mul_of_nonneg_left (rows 1 hx') dp.le
    unfold first
    linarith only [lo₀,lo₁,lo₂,mul_nonpos_of_nonneg_of_nonpos dp.le hb]
  | succ j =>
    refine lower_bound (rate (j+1)) _ (u.gcont _) (u.next j)
      (by simp only [gap,u.zero]; linarith) ?_ ht
    intro x hx
    obtain ⟨dp,ds⟩ := u.step_bounds hx
    have hx' := Ico_subset_Icc_self hx
    have nj := Nat.cast_nonneg (α := ℝ) j
    have le : (2*(j:ℝ)+3)/4 + step x ≤ rate (j+1)/2 := by
      simp only [rate,Nat.cast_add,Nat.cast_one]
      nlinarith
    have lo₀ := mul_le_mul_of_nonneg_left (low j x hx') dp.le
    have lo₁ := mul_le_mul_of_nonneg_left (rows (j+1) hx')
      (show 0 ≤ 2*(j:ℝ)+3 - step x by linarith)
    have lo₂ := mul_le_mul_of_nonneg_left (rows (j+2) hx') dp.le
    unfold source
    linarith only [lo₀,lo₁,lo₂,mul_le_mul_of_nonpos_right le hb]

private theorem System.nonnegative (u : System a s H)
    (bd : ∃ C : ℝ, ∀ j, ∀ t ∈ Icc s H, |a j t| ≤ C) :
    ∀ j, ∀ t ∈ Icc s H, 0 ≤ gap a j t := by
  obtain ⟨C,cap⟩ := bd
  let G := {v : ℝ | ∃ j, ∃ t ∈ Icc s H, gap a j t = v}
  have below : BddBelow G := by
    refine ⟨-2*C,?_⟩
    rintro _ ⟨j,t,ht,rfl⟩
    unfold gap
    linarith only [(abs_le.mp (cap j t ht)).1,(abs_le.mp (cap (j+1) t ht)).2]
  have low (j) (t) (ht : t ∈ Icc s H) : sInf G ≤ gap a j t :=
    csInf_le below ⟨j,t,ht,rfl⟩
  intro j t ht
  by_contra! neg
  have bad := (low j t ht).trans_lt neg
  have more : sInf G/2 ≤ sInf G := by
    refine le_csInf (s := G) ⟨_,j,t,ht,rfl⟩ ?_
    rintro _ ⟨i,x,hx,rfl⟩
    exact u.improve bad.le low i hx
  linarith only [bad,more]

private theorem System.strict (u : System a s H)
    (nn : ∀ j, ∀ t ∈ Icc s H, 0 ≤ gap a j t) :
    ∀ j, ∀ t ∈ Ioc s H, 0 < gap a j t := by
  have rows (j) {x} (hx : x ∈ Icc s H) : 0 ≤ a (j+1) x := by
    simpa only [zero_div] using u.row_bound le_rfl nn j hx
  intro j
  induction j with
  | zero =>
    intro t ht
    refine rise (3/2) (u.gcont _) u.start u.init.le ?_ (.inl u.init) ht
    intro x hx
    obtain ⟨dp,ds⟩ := u.step_bounds hx
    have hx' := Ico_subset_Icc_self hx
    have good : 0 ≤ first a x :=
      add_nonneg (add_nonneg
        (mul_nonneg (by linarith) (nn 0 x hx'))
        (mul_nonneg (by linarith) (rows 0 hx'))) (mul_nonneg dp.le (rows 1 hx'))
    linarith only [good]
  | succ j ih =>
    have lower (x) (hx : x ∈ Ico s H) : step x * gap a j x ≤ source a j x := by
      obtain ⟨dp,ds⟩ := u.step_bounds hx
      have hx' := Ico_subset_Icc_self hx
      have coeff : 0 ≤ 2*(j:ℝ) + 3 - step x := by linarith [Nat.cast_nonneg (α := ℝ) j]
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (mul_nonneg coeff (rows (j+1) hx')))
        (mul_nonneg dp.le (rows (j+2) hx'))
    intro t ht
    refine rise (rate (j+1)) (u.gcont _) (u.next j) (by simp [gap,u.zero]) ?_ (.inr ?_) ht
    · intro x hx
      have lo := (mul_nonneg (u.step_bounds hx).1.le
        (nn j x (Ico_subset_Icc_self hx))).trans (lower x hx)
      linarith only [lo]
    · intro x hx
      have hx' := Ioo_subset_Ico_self hx
      have lo := (mul_pos (u.step_bounds hx').1
        (ih x (Ioo_subset_Ioc_self hx))).trans_le (lower x hx')
      linarith only [lo]

/-- For every positive delay in a bounded row solution starting with
just a positive central coefficient, every rotated row is positive. -/
theorem all_positive {a : ℕ → ℝ → ℝ} {s H : ℝ}
    (hs : 0 ≤ s) (cont : ∀ j, ContinuousOn (a j) (Icc s H))
    (bd : ∃ C : ℝ, ∀ j, ∀ t ∈ Icc s H, |a j t| ≤ C)
    (head : ∀ t ∈ Ico s H, HasDerivWithinAt (a 0)
      (-a 0 t - 2*step t*a 1 t) (Ici t) t)
    (tail : ∀ j, ∀ t ∈ Ico s H, HasDerivWithinAt (a (j+1))
      (-rate (j+1)*a (j+1) t + step t*(a j t - a (j+2) t)) (Ici t) t)
    (init : 0 < a 0 s) (zero : ∀ j, a (j+1) s = 0) :
    ∀ j, ∀ t ∈ Ioc s H, 0 < a j t := by
  have u : System a s H := by
    refine ⟨cont,?_,?_,?_,hs,by simpa [gap,zero] using init,zero⟩
    · intro j x hx
      exact (tail j x hx).congr_deriv (by unfold gap; ring)
    · intro x hx
      apply ((head x hx).sub (tail 0 x hx)).congr_deriv
      norm_num [rate,first,gap]
      ring
    · intro j x hx
      apply ((tail j x hx).sub (tail (j+1) x hx)).congr_deriv
      simp only [rate,source,gap,Nat.cast_add,Nat.cast_one]
      ring
  have nn := u.nonnegative bd
  intro j t ht
  have gap_pos := u.strict nn j t ht
  have row := u.row_bound le_rfl nn j (Ioc_subset_Icc_self ht)
  unfold gap at gap_pos
  linarith only [gap_pos,row]

end
end APulso.OddPair
