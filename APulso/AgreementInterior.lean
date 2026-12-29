import APulso.AgreementComparison
import APulso.AgreementCone
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Prescribe any finite initial segment of the vertical rows at an
interior date. Compared motions have a common horizontal shear and a
common vertical input. The low rows are fixed at the later endpoint
and the high rows at the earlier one. -/

namespace APulso.Agreement
open OddPair Set Real
noncomputable section

variable {s H t M q : ℝ} {f r : ℝ → ℝ}

/-- Choose the endpoint according to the sign of the diagonal. -/
private theorem upper {g : ℝ} (hM : 0 ≤ M) (c : ContinuousOn f (Icc s H))
    (h : ∀ x ∈ Ico s H, HasDerivWithinAt f (r x) (Ici x) x)
    (u : ∀ x ∈ Ico s H, |r x + q * f x| ≤ g*M)
    (edge : (g ≤ q ∧ |f s| ≤ M) ∨ (q ≤ -g ∧ |f H| ≤ M))
    (ht : t ∈ Icc s H) : f t ≤ M := by
  rcases edge with ⟨pos,init⟩ | ⟨neg,last⟩
  · have mono := weighted (r := -r) q (-M) c.neg (fun x hx => (h x hx).neg) (by
      intro x hx
      simp only [Pi.neg_apply]
      linarith only [(abs_le.mp (u x hx)).2, mul_le_mul_of_nonneg_right pos hM])
    have le := mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
    simp only [Pi.neg_apply] at le
    have left : 0 ≤ exp (q*s) * (-f s - -M) :=
      mul_nonneg (exp_pos _).le (by linarith only [(abs_le.mp init).2])
    have v := (mul_nonneg_iff_of_pos_left (exp_pos _)).mp (left.trans le)
    linarith only [v]
  · have mono := weighted q M c h (by
      intro x hx
      linarith only [(abs_le.mp (u x hx)).1, mul_le_mul_of_nonneg_right neg hM])
    have le := mono ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
    have right : exp (q*H) * (f H - M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (abs_le.mp last).2)
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (le.trans right) (exp_pos _))

private theorem shrink {g : ℝ} (hM : 0 ≤ M) (c : ContinuousOn f (Icc s H))
    (h : ∀ x ∈ Ico s H, HasDerivWithinAt f (r x) (Ici x) x)
    (u : ∀ x ∈ Ico s H, |r x + q * f x| ≤ g*M)
    (edge : (g ≤ q ∧ |f s| ≤ M) ∨ (q ≤ -g ∧ |f H| ≤ M))
    (ht : t ∈ Icc s H) : |f t| ≤ M := by
  refine abs_le.mpr ⟨neg_le.mp ?_, upper hM c h u edge ht⟩
  apply upper (f := -f) (r := -r) (q := q) (g := g) hM c.neg (fun x hx => (h x hx).neg) _ _ ht
  · intro x hx
    simpa only [Pi.neg_apply, mul_neg, ← neg_add, abs_neg] using u x hx
  · simpa only [Pi.neg_apply, abs_neg] using edge

variable {a b f₀ : ℕ → ℝ → ℝ} {d : ℝ → ℝ} {J : ℕ}

private def scaled (μ : ℝ) (a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  exp (μ*t) * a j t

private def incoming (a : ℕ → ℝ → ℝ) (d : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => -2 * d t * a 1 t
  | j+1, t => d t * (a j t - a (j+2) t)

private theorem scaled_law (ha : Rows a d 0 s H) (μ : ℝ) (j : ℕ) (t : ℝ) (ht : t ∈ Ico s H) :
    HasDerivWithinAt (scaled μ a j)
      (-(rate j - μ) * scaled μ a j t + incoming (scaled μ a) d j t) (Ici t) t := by
  have e := ((hasDerivAt_id' t).const_mul μ).exp
  cases j with
  | zero =>
    apply (e.hasDerivWithinAt.mul (ha.head t ht)).congr_deriv
    simp [rate, scaled, incoming]
    ring
  | succ j =>
    apply (e.hasDerivWithinAt.mul (ha.tail j t ht)).congr_deriv
    simp [scaled, incoming]
    ring

private theorem incoming_bound (cap : ∀ j, |a j t| ≤ M) (j : ℕ) :
    |incoming a d j t| ≤ 2 * |d t| * M := by
  cases j with
  | zero =>
    rw [incoming, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (cap 1) (by positivity)
  | succ j =>
    rw [incoming, abs_mul, show 2 * |d t| * M = |d t| * (M+M) by ring]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (cap j) (cap (j+2))))
      (abs_nonneg _)

/-- Zero low rows at H allow exponential decay at the midpoint of the
gap. Only the initial high rows contribute to the bound. -/
theorem Rows.gap_bound {C : ℝ} (ha : Rows a d 0 s H)
    (hd : ∀ x ∈ Ico s H, 4 * |d x| ≤ (J:ℝ) + 1/2)
    (cont : ∀ j, ContinuousOn (a j) (Icc s H))
    (bd : ∃ B : ℝ, ∀ j, ∀ x ∈ Icc s H, |a j x| ≤ B)
    (high : ∀ j, J < j → |a j s| ≤ C) (low : ∀ j, j ≤ J → a j H = 0) :
    ∀ j, ∀ x ∈ Icc s H, exp (((rate J + rate (J+1))/2)*(x-s)) * |a j x| ≤ C := by
  let μ := (rate J + rate (J+1))/2
  have μpos : 0 ≤ μ := by unfold μ rate; positivity
  have gap : 2 * ((J:ℝ) + 1/2) = rate (J+1) - rate J := by
    simp only [rate, Nat.cast_add, Nat.cast_one]
    ring
  have increasing : Monotone rate := by
    intro i j ij
    unfold rate
    gcongr
  let S := {v : ℝ | ∃ j, ∃ x ∈ Icc s H, |scaled μ a j x| = v}
  have above : BddAbove S := by
    obtain ⟨C,cap⟩ := bd
    refine ⟨exp (μ*H)*C, ?_⟩
    rintro _ ⟨j,x,hx,rfl⟩
    rw [scaled, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 μpos))
      (cap j x hx) (abs_nonneg _) (exp_pos _).le
  have cap (j) (x) (hx : x ∈ Icc s H) : |scaled μ a j x| ≤ sSup S :=
    le_csSup above ⟨j,x,hx,rfl⟩
  intro j t ht
  have pos := (abs_nonneg _).trans (cap j t ht)
  let K := max (exp (μ*s) * C) (sSup S / 2)
  have hK : 0 ≤ K := (div_nonneg pos (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_right _ _)
  have smaller : sSup S ≤ K := by
    refine csSup_le ⟨_,j,t,ht,rfl⟩ ?_
    rintro _ ⟨i,x,hx,rfl⟩
    have c : ContinuousOn (scaled μ a i) (Icc s H) :=
      (show Continuous (fun z => exp (μ*z)) by fun_prop).continuousOn.mul (cont i)
    refine shrink (q := rate i - μ) (g := (J:ℝ)+1/2) hK c (scaled_law ha μ i) ?_ ?_ hx
    · intro y hy
      rw [neg_mul, add_right_comm, neg_add_cancel, zero_add]
      refine (incoming_bound (d := d) (fun l => cap l y (Ico_subset_Icc_self hy)) i).trans ?_
      have half : sSup S / 2 ≤ K := le_max_right _ _
      linarith only [mul_le_mul_of_nonneg_right (hd y hy) pos,
        mul_le_mul_of_nonneg_left half (by positivity : (0:ℝ) ≤ (J:ℝ)+1/2)]
    · rcases le_or_gt i J with le|gt
      · right
        refine ⟨?_,by simpa [scaled,low i le] using hK⟩
        unfold μ
        linarith only [increasing le, gap]
      · left
        refine ⟨?_,?_⟩
        · unfold μ
          linarith only [increasing (Nat.succ_le_of_lt gt), gap]
        rw [scaled, abs_mul, abs_of_pos (exp_pos _)]
        exact (mul_le_mul_of_nonneg_left (high i gt) (exp_pos _).le).trans (le_max_left _ _)
  have bound : sSup S ≤ exp (μ*s)*C := by
    rcases le_max_iff.mp smaller with le|le
    · exact le
    have hC := (abs_nonneg _).trans (high (J+1) (Nat.lt_succ_self J))
    exact le_trans (by linarith only [le] : sSup S ≤ 0) (by positivity)
  have v := (cap j t ht).trans bound
  rw [scaled, abs_mul, abs_of_pos (exp_pos _), mul_comm (exp (μ*s))] at v
  rw [mul_sub, exp_sub, div_mul_eq_mul_div]
  exact (div_le_iff₀ (exp_pos _)).mpr v

/-- For terminal zero, take the split as high as necessary. The
initial bound stays fixed while the exponential grows at each x > s. -/
theorem Rows.backward_zero {D : ℝ} (ha : Rows a d 0 s H)
    (hd : ∀ x ∈ Ico s H, |d x| ≤ D) (cont : ∀ j, ContinuousOn (a j) (Icc s H))
    (bd : ∃ C : ℝ, ∀ j, ∀ x ∈ Icc s H, |a j x| ≤ C)
    (last : ∀ j, a j H = 0) : ∀ j, ∀ x ∈ Icc s H, a j x = 0 := by
  intro j t ht
  have sh : s ≤ H := ht.1.trans ht.2
  rcases sh.eq_or_lt with eq|lt
  · rw [ht.2.antisymm (eq.ge.trans ht.1), last]
  obtain ⟨C,cap⟩ := bd
  have zero : EqOn (a j) (fun _ => 0) (Ioc s H) := by
    intro x hx
    change a j x = 0
    by_contra ne
    have pos : 0 < (x-s) * |a j x| := mul_pos (sub_pos.mpr hx.1) (abs_pos.mpr ne)
    obtain ⟨J,hJ⟩ := exists_nat_gt (max (4*D) (C / ((x-s) * |a j x|)))
    obtain ⟨big,large⟩ := max_lt_iff.mp hJ
    have gap (y) (hy : y ∈ Ico s H) : 4 * |d y| ≤ (J:ℝ)+1/2 := by
      linarith only [big, hd y hy]
    have v := ha.gap_bound gap cont ⟨C,cap⟩
      (fun i _ => cap i s (left_mem_Icc.mpr sh)) (fun i _ => last i) j x (Ioc_subset_Icc_self hx)
    have rate_le : (J:ℝ) ≤ (rate J + rate (J+1))/2 := by
      simp only [rate, Nat.cast_add, Nat.cast_one]
      nlinarith [sq_nonneg (J:ℝ)]
    have le : (J:ℝ) * (x-s) ≤ exp (((rate J + rate (J+1))/2)*(x-s)) :=
      (mul_le_mul_of_nonneg_right rate_le (sub_nonneg.mpr hx.1.le)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    exact ((div_lt_iff₀ pos).mp large).not_ge (by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right le (abs_nonneg _)).trans v)
  exact zero.of_subset_closure (cont j) continuousOn_const Ioc_subset_Icc_self
    (by rw [closure_Ioc lt.ne]) ht

/-- With common shear and input, agreement of every row at the terminal
date forces agreement on the full interval. -/
theorem Rows.backward_unique {D : ℝ} (ha : Rows a d f₀ s H) (hb : Rows b d f₀ s H)
    (hd : ∀ x ∈ Ico s H, |d x| ≤ D) (cont : ∀ j, ContinuousOn (a j - b j) (Icc s H))
    (bd : ∃ C : ℝ, ∀ j, ∀ x ∈ Icc s H, |a j x - b j x| ≤ C)
    (last : ∀ j, a j H = b j H) : ∀ j, ∀ x ∈ Icc s H, a j x = b j x := by
  have zero := (ha.sub hb).backward_zero hd cont bd (fun j => sub_eq_zero.mpr (last j))
  exact fun j x hx => sub_eq_zero.mp (zero j x hx)

private theorem low_zero (hJ : 1 ≤ J)
    (hd : ∀ x ∈ Ico s H, |d x| ≤ 1/4)
    (ha : Rows a d 0 s H) (cont : ∀ j, ContinuousOn (a j) (Icc s H))
    (bd : ∃ C : ℝ, ∀ j, ∀ x ∈ Icc s H, |a j x| ≤ C)
    (high : ∀ j, J < j → a j s = 0) (low : ∀ j, j ≤ J → a j H = 0) :
    ∀ j, ∀ x ∈ Icc s H, a j x = 0 := by
  have j1 : (1:ℝ) ≤ J := by exact_mod_cast hJ
  intro j t ht
  have v := ha.gap_bound (fun x hx => by linarith only [j1,hd x hx]) cont bd
    (fun i hi => by simp [high i hi]) low j t ht (C := 0)
  exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right v (exp_pos _))

/-- Equal high initial rows and equal low final rows force full
agreement throughout the interval under the same prescription. -/
theorem low_injective (hJ : 1 ≤ J) (hd : ∀ x ∈ Ico s H, |d x| ≤ 1/4)
    (ha : Rows a d f₀ s H) (hb : Rows b d f₀ s H)
    (cont : ∀ j, ContinuousOn (a j - b j) (Icc s H))
    (bd : ∃ C : ℝ, ∀ j, ∀ x ∈ Icc s H, |a j x - b j x| ≤ C)
    (high : ∀ j, J < j → a j s = b j s) (low : ∀ j, j ≤ J → a j H = b j H) :
    ∀ j, ∀ x ∈ Icc s H, a j x = b j x := by
  have zero := low_zero hJ hd (ha.sub hb) cont bd
    (fun j hj => sub_eq_zero.mpr (high j hj)) (fun j hj => sub_eq_zero.mpr (low j hj))
  exact fun j x hx => sub_eq_zero.mp (zero j x hx)

private theorem rows_sum {ι : Type} [Fintype ι] {u : ι → ℕ → ℝ → ℝ}
    (h : ∀ i, Rows (u i) d 0 s H) (c : ι → ℝ) :
    Rows (fun j x => ∑ i, c i * u i j x) d 0 s H := by
  constructor
  · intro x hx
    have der := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (A := fun i t => c i * u i 0 t)
      (A' := fun i => c i * (-u i 0 x - 2 * d x * u i 1 x + 0))
      (fun i _ => ((h i).head x hx).const_mul _)
    apply der.congr_deriv
    simp only [Pi.zero_apply, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro j x hx
    have der := HasDerivWithinAt.fun_sum (u := Finset.univ)
      (A := fun i t => c i * u i (j+1) t)
      (A' := fun i => c i * (-rate (j+1) * u i (j+1) x + d x * (u i j x - u i (j+2) x) + 0))
      (fun i _ => ((h i).tail j x hx).const_mul _)
    apply der.congr_deriv
    simp only [Pi.zero_apply, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Bounded continuous solutions for the J+1 polynomial basis data.
Section 1.7 supplies the underlying unforced motions. -/
def BasisRows (J : ℕ) (d : ℝ → ℝ) (s H : ℝ) : Prop :=
  ∀ i : Fin (J+1), ∃ a, Rows a d 0 s H ∧
    (∀ j, ContinuousOn (a j) (Icc s H)) ∧
    (∃ C : ℝ, ∀ j, ∀ x ∈ Icc s H, |a j x| ≤ C) ∧
    (∀ j, a j s = if j = (i : ℕ) then 1 else 0)

/-- A polynomial preparation through J realizes arbitrary values
on the same rows at any given date t. Higher rows at t are free.
The same solution continues through the requested horizon H. -/
theorem prescribe_low (hJ : 1 ≤ J) (ht : t ∈ Icc s H) (hd : ∀ x ∈ Ico s t, |d x| ≤ 1/4)
    (supply : BasisRows J d s H) (target : Fin (J+1) → ℝ) :
    ∃ a, Rows a d 0 s H ∧ (∀ j, ContinuousOn (a j) (Icc s H)) ∧
      (∃ C : ℝ, ∀ j, ∀ x ∈ Icc s H, |a j x| ≤ C) ∧
      (∀ j, J < j → a j s = 0) ∧ (∀ j : Fin (J+1), a j t = target j) := by
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice supply
  obtain ⟨C,bound⟩ := Classical.axiomOfChoice (fun i => (hu i).2.2.1)
  let a (c : Fin (J+1) → ℝ) (j : ℕ) (x : ℝ) := ∑ i, c i * u i j x
  have law (c) : Rows (a c) d 0 s H := rows_sum (fun i => (hu i).1) c
  have cont (c) (j) : ContinuousOn (a c j) (Icc s H) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ((hu i).2.1 j)
  have bd (c) : ∃ M : ℝ, ∀ j, ∀ x ∈ Icc s H, |a c j x| ≤ M := by
    refine ⟨∑ i, |c i| * C i, fun j x hx => (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bound i j x hx) (abs_nonneg _)
  have high (c) (j) (hj : J < j) : a c j s = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have ne : j ≠ ↑i := by omega
    simp [(hu i).2.2.2 j, ne]
  let P : (Fin (J+1) → ℝ) →ₗ[ℝ] (Fin (J+1) → ℝ) :=
    { toFun := fun c j => a c j t
      map_add' := by intros; funext; simp [a, add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; funext; simp [a, mul_assoc, Finset.mul_sum] }
  have injective : Function.Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    intro c hc
    have low (j) (hj : j ≤ J) : a c j t = 0 :=
      congrFun hc (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (J+1))
    have sub : Ico s t ⊆ Ico s H := Ico_subset_Ico_right ht.2
    have restricted : Rows (a c) d 0 s t :=
      ⟨fun x hx => (law c).head x (sub hx), fun j x hx => (law c).tail j x (sub hx)⟩
    have sub' : Icc s t ⊆ Icc s H := Icc_subset_Icc_right ht.2
    obtain ⟨M,cap⟩ := bd c
    have zero := low_zero hJ hd restricted (fun j => (cont c j).mono sub')
      ⟨M,fun j x hx => cap j x (sub' hx)⟩ (high c) low
    funext j
    have init : a c j s = c j := by
      unfold a
      refine (Finset.sum_congr rfl (g := fun i => if j = i then c i else 0) ?_).trans
        (Fintype.sum_ite_eq j c)
      intro i _
      simp [(hu i).2.2.2 j, Fin.val_inj]
    exact init.symm.trans (zero j s (left_mem_Icc.mpr ht.1))
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective injective target
  exact ⟨a c,law c,cont c,bd c,high c,fun j => congrFun hc j⟩

/-- Realize the simultaneous cancellations and the exact one-rate price
at any prescribed point of an unforced run before its right endpoint. -/
theorem interior_plateau (N : ℕ) (A : ℝ) (ht : t ∈ Ico s H)
    (hd : ∀ x ∈ Ico s t, |d x| ≤ 1/4) (pos : 0 ≤ d t)
    (shear : HasDerivWithinAt d (-d t) (Ici t) t)
    (supply : BasisRows (2*N+2) d s H) :
    ∃ a, Rows a d 0 s H ∧
      (∀ j, 2*N+2 < j → a j s = 0) ∧
      (∀ k ≤ N, a (2*k+1) t = 0) ∧ (∀ k ≤ N+1, evenValue a t k = plateau N A k) ∧
      (∀ k < N, oddRate a t k = 0 ∧ oddSecond a t k = 4 * ↑(2*k+1 : ℕ) * d t * A) ∧
      oddRate a t N = d t * A ∧
      d t * commonSize (evenValue a t) N = price N * firstSize (oddRate a t) N := by
  let target (i : Fin (2*N+2+1)) := if i.val % 2 = 0 ∧ i.val ≤ 2*N then A else 0
  obtain ⟨a,h,_,_,high,lo⟩ := prescribe_low (by omega : 1 ≤ 2*N+2)
    (Ico_subset_Icc_self ht) hd supply target
  have odd (k) (hk : k ≤ N) : a (2*k+1) t = 0 := by
    have e := lo ⟨2*k+1,by omega⟩
    dsimp only [target] at e
    rwa [if_neg (by omega)] at e
  have tie (k) (hk : k ≤ N+1) : evenValue a t k = plateau N A k := by
    unfold evenValue plateau
    have e := lo ⟨2*k,by omega⟩
    dsimp only [target] at e
    rw [e]
    split_ifs <;> first | rfl | omega
  exact ⟨a,h,high,odd,tie,h.plateau_rates ht shear pos odd tie⟩

end
end APulso.Agreement
