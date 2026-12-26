import APulso.ExactDates
import APulso.BandGlobal
import APulso.ConfluentZeros

/-! Mixed observations identify the initial profile. In each block
of equal dates read the signal, its derivative, and so on. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Filter Real Matrix
open scoped Topology ContDiff
noncomputable section

variable {r : ℝ} {m : ℕ} {d : Fin m → ℝ} {x y : Fin (m+1) → ℝ}

private def field (r : ℝ) (x : Fin (m+1) → ℝ) :=
  rows 1 1 (PeriodicIVP.flow.value (release r x))

private theorem initial (r : ℝ) (x : Fin (m+1) → ℝ) (j : ℤ) :
    field r x j 0 = ∑ i, (x i : ℂ) * row 1 i j := by
  simp [field,release,under,Band.init]

private theorem symmetry (r : ℝ) (x : Fin (m+1) → ℝ) :
    OddSines (fun j => field r x j 0) := by
  simp_rw [initial]
  exact Exact.combine_symm (w := fun i j _ => row 1 i j) x (row_symmetry 1)

private theorem identify_of_observations {n : ℕ} {d : Fin n → ℝ} (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < 1)
    (ord : Monotone d) (pos : ∀ i, 0 < d i)
    (lx : 0 < observable (release r x)) (ly : 0 < observable (release r y))
    (enough : n = m+1 ∨ n = m ∧
      sineMode.amplitude (release r x) = sineMode.amplitude (release r y))
    (same : ∀ i k, i ≤ k → d i = d k →
      iteratedDeriv (k.val-i.val) (sineMode.signal (release r x)) (d i) =
      iteratedDeriv (k.val-i.val) (sineMode.signal (release r y)) (d i)) : x = y := by
  let z (j : ℤ) (t : ℝ) := field r y j t - field r x j t
  have X : Current (field r x) (Current.sineWind r) 1 := under_current _ lx
  have Y : Current (field r y) (Current.sineWind r) 1 := under_current _ ly
  have symm : OddSines (fun j => z j 0) := by
    constructor
    · intro j
      simp [z,(symmetry r x).imag,(symmetry r y).imag]
    intro j
    simp only [z,(symmetry r x).reflect,(symmetry r y).reflect,mul_sub]
  have even (i : ℕ) : z ((2*i:ℕ):ℤ) 0 = 0 := by
    simp only [z,initial,row_even,mul_zero,sub_self]
  have high (j : ℕ) (hj : 2*m+1 < j) : z j 0 = 0 := by
    simp [z,initial,fun i => row_high 1 i j hj]
  have jets (i k : Fin n) (ik : i ≤ k) (eq : d i = d k) :
      iteratedDeriv (k.val-i.val) (fun t => (z 0 t).im) (d i) = 0 := by
    have smooth (v : Fin (m+1) → ℝ) (law : Current (field r v) (Current.sineWind r) 1) :
        ContDiffAt ℝ (↑(k.val-i.val) : ℕ∞ω) (fun t => (field r v 0 t).im) (d i) :=
      contDiffAt_infty.mp ((Exact.evolves hr law (symmetry r v)).smooth 0 (pos i)) _
    have hit := same i k ik eq
    simp only [show ∀ v : Fin (m+1) → ℝ, sineMode.signal (release r v) =
      (fun t => -(field r v 0 t).im) from fun v => funext fun _ => sineMode_signal _ _,
      iteratedDeriv_fun_neg,neg_inj] at hit
    simp only [z,Complex.sub_im,iteratedDeriv_fun_sub (smooth y Y) (smooth x X),hit,sub_self]
  have zero (j : ℤ) : z j 0 = 0 := by
    rcases enough with rfl | ⟨rfl,lim⟩
    · exact Exact.zero_test_finite hr small cheap (Y.sub X) symm even high ord pos jets j
    have top : Tendsto (fun t => exp t * (z 0 t).im) atTop (𝓝 0) := by
      have l := (sineMode.center_limit ((exactWeight _).global_of_pos lx)).sub
        (sineMode.center_limit ((exactWeight _).global_of_pos ly))
      rw [lim,sub_self] at l
      apply l.congr
      intro t
      simp [SlowMode.center,sineMode_signal,meanRow,z,field,mul_sub]
      ring
    exact Exact.zero_test_with_repeats hr small cheap (Y.sub X) symm even high top ord pos jets j
  apply Eq.symm
  apply sub_eq_zero.mp
  apply funext
  apply row_separate one_ne_zero
  intro j
  simpa [z,initial,sub_mul,Finset.sum_sub_distrib] using zero j

/-- Each occurrence after the first at a given date measures one
additional derivative. The observations are of the raw meter S. -/
theorem identify_mixed (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < 1)
    (ord : Monotone d) (pos : ∀ i, 0 < d i)
    (lx : 0 < observable (release r x)) (ly : 0 < observable (release r y))
    (lim : sineMode.amplitude (release r x) = sineMode.amplitude (release r y))
    (same : ∀ i k, i ≤ k → d i = d k →
      iteratedDeriv (k.val-i.val) (sineMode.signal (release r x)) (d i) =
      iteratedDeriv (k.val-i.val) (sineMode.signal (release r y)) (d i)) : x = y := by
  exact identify_of_observations hr small cheap ord pos lx ly (.inr ⟨rfl,lim⟩) same

/-- Every vertical profile in this family is a global release. -/
theorem release_global (r : ℝ) {n : ℕ} (b : Fin n → ℝ) : 0 < observable (release r b) :=
  (wind r).pair_global _

/-- One additional finite observation replaces the limiting amplitude.
Read the value at each new clock and a further derivative on each repetition. -/
theorem identify_finite {d : Fin (m+1) → ℝ} (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < 1)
    (ord : Monotone d) (pos : ∀ i, 0 < d i)
    (same : ∀ i k, i ≤ k → d i = d k →
      iteratedDeriv (k.val-i.val) (sineMode.signal (release r x)) (d i) =
      iteratedDeriv (k.val-i.val) (sineMode.signal (release r y)) (d i)) : x = y := by
  exact identify_of_observations hr small cheap ord pos (release_global _ x) (release_global _ y)
    (.inl rfl) same

/-- At a single positive time, the value and the first m derivatives
of the raw signed reading recover all m+1 coefficients. -/
theorem identify_at_time (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < 1)
    {t : ℝ} (ht : 0 < t)
    (same : ∀ k ≤ m, iteratedDeriv k (sineMode.signal (release r x)) t =
      iteratedDeriv k (sineMode.signal (release r y)) t) : x = y :=
  identify_finite hr small cheap (d := fun _ => t) monotone_const (fun _ => ht)
    (fun i k _ _ => same (k.val-i.val) (by omega))

/-- At a positive clock each derivative is a linear measurement of the
coefficients. Globality holds before we choose any budget. -/
theorem release_derivative (hr : r ≠ 0) {t : ℝ} (ht : 0 < t)
    (k : ℕ) (b : Fin (m+1) → ℝ) :
    iteratedDeriv k (sineMode.signal (release r b)) t =
      ∑ i, iteratedDeriv k (sineMode.signal (input r 1 i)) t * b i := by
  let F (i : Fin (m+1)) := sineMode.signal (input r 1 i)
  have live (i : Fin (m+1)) : 0 < observable (input r 1 i) := (wind r).pair_global _
  have smooth (i : Fin (m+1)) : ContDiffAt ℝ ∞ (F i) t := by
    let z := rows 1 1 (PeriodicIVP.flow.value (input r 1 i))
    have law : Current z (Current.sineWind r) 1 := under_current _ (live i)
    have symm : OddSines (fun j => z j 0) := by
      simpa only [z,input,under,Band.init,if_pos rfl] using! row_symmetry (1:ℝ) i
    rw [show F i = fun x => -(z 0 x).im from funext fun _ => sineMode_signal _ _]
    exact ((Exact.evolves hr law symm).smooth 0 ht).neg
  have eq : sineMode.signal (release r b) =ᶠ[𝓝 t] (fun x => ∑ i, F i x * b i) := by
    filter_upwards [eventually_ge_nhds ht] with x hx
    exact Band.signal_combine (wind r) (row_band 1) b live (release_global _ b) hx
  rw [eq.iteratedDeriv_eq k,iteratedDeriv_fun_sum (f := fun i x => F i x * b i)
    (fun i _ => (contDiffAt_infty.mp (smooth i) k).mul contDiffAt_const)]
  simp only [F,iteratedDeriv_mul_const_field]

/-- Any m specified derivative readings, even of arbitrary orders, can
agree with the empty vertical profile on a nonzero admissible input.
The budget needs room only for the fixed wind. -/
theorem miss_one_fewer {B : ℝ} (hr : r ≠ 0)
    (cheap : 3 * minusOne (wind r).shear.val < allowance B)
    (pos : ∀ i, 0 < d i) (order : Fin m → ℕ) :
    ∃ b : Fin (m+1) → ℝ, b ≠ 0 ∧ 3 * minusOne (release r b).val < B ∧
      exp (-B) < observable (release r b) ∧
      ∀ i, iteratedDeriv (order i) (sineMode.signal (release r b)) (d i) =
        iteratedDeriv (order i) (sineMode.signal (release r (0 : Fin (m+1) → ℝ))) (d i) := by
  let M : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of (Fin.cons 0 (fun i j =>
    iteratedDeriv (order i) (sineMode.signal (input r 1 j)) (d i)))
  have det : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 (fun j => by simp [M])
  obtain ⟨b,ne,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
  obtain ⟨c,hc,price⟩ := add_small (wind r) (row_band 1) b cheap
  change 3 * minusOne (release r (c • b)).val < allowance B at price
  refine ⟨c • b,smul_ne_zero hc.ne' ne,(lt_min_iff.mp price).1,?_,?_⟩
  · apply lt_of_lt_of_le _ (terminal_floor _)
    linarith only [(lt_min_iff.mp price).2]
  intro i
  rw [release_derivative hr (pos i),release_derivative hr (pos i)]
  have vanish := congrFun (show M *ᵥ (c • b) = 0 by rw [Matrix.mulVec_smul,ker,smul_zero]) i.succ
  simpa only [M,Matrix.mulVec,dotProduct,Matrix.of_apply,Fin.cons_succ,Pi.zero_apply,
    mul_zero,Finset.sum_const_zero] using vanish

end
end APulso.Slice.Late
