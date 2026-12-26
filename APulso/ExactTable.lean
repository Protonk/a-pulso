import APulso.SineZeros
import APulso.LateOneWind
import APulso.FixedScale

/-! For a small fixed wind, the amplitude and m positive-time readings
determine the first m+1 odd sine coefficients. Solve for the coefficients
before imposing the release budget. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl
open Filter Real Matrix
open scoped Topology
noncomputable section

variable {r a B : ℝ} {m : ℕ} {d : Fin m → ℝ}

/-- Only the odd transverse tones appear in the experimental inputs. -/
def input (r a : ℝ) (i : Fin (m+1)) := under r (row_band a i)

/-- The first row is the limiting amplitude. All other rows are
rescaled observations on these same coasts. -/
def table (r a : ℝ) (d : Fin m → ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Matrix.of (Fin.cons (α := fun _ => Fin (m+1) → ℝ)
    (fun i => sineMode.amplitude (input r a i))
    (fun l i => sineMode.center (input r a i) (d l)))

theorem table_zero (x : Fin (m+1) → ℝ) :
    (table r a d *ᵥ x) 0 = ∑ i, sineMode.amplitude (input r a i) * x i := by
  simp [table,mulVec,dotProduct]

theorem table_date (x : Fin (m+1) → ℝ) (l : Fin m) :
    (table r a d *ᵥ x) l.succ = ∑ i, sineMode.center (input r a i) (d l) * x i := by
  simp [table,mulVec,dotProduct]

theorem row_even (a : ℝ) (i : Fin (m+1)) (j : ℕ) :
    row a i ((2*j : ℕ) : ℤ) = 0 := by
  have h : ¬ (oddFreq i ≤ 2*j ∧ 2*j ≤ oddFreq i) := by unfold oddFreq; omega
  simp only [row,grad,tones,Int.natAbs_natCast,h,if_false,mul_zero]

theorem row_high (a : ℝ) (i : Fin (m+1)) (j : ℕ) (hj : 2*m+1 < j) :
    row a i j = 0 := by
  have h : ¬ j ≤ oddFreq i := by unfold oddFreq; omega
  simp [row,grad,tones,h]

/-- Combine actual basis currents with coefficients that cancel the
amplitude. The combined current is available for any linear test
before imposing a budget on the corresponding release. -/
theorem input_combination (live : ∀ i : Fin (m+1), 0 < observable (input r a i))
    {x : Fin (m+1) → ℝ} (kill : ∑ i, sineMode.amplitude (input r a i) * x i = 0) :
    ∃ z : Exact.Field, Current z (Current.sineWind r) 1 ∧
      OddSines (fun j => z j 0) ∧ (∀ j : ℕ, z ((2*j:ℕ):ℤ) 0 = 0) ∧
      (∀ j : ℕ, 2*m+1 < j → z j 0 = 0) ∧
      Tendsto (fun t => exp t * (z 0 t).im) atTop (𝓝 0) ∧
      (∀ j : ℤ, z j 0 = ∑ i, (x i:ℂ) * row a i j) ∧
      ∀ t, ∑ i, sineMode.center (input r a i) t * x i = -(exp t * (z 0 t).im) := by
  let v (i : Fin (m+1)) := input r a i
  let w (i : Fin (m+1)) := rows 1 1 (PeriodicIVP.flow.value (v i))
  let z := Exact.combine w x
  have each (i : Fin (m+1)) : Current (w i) (Current.sineWind r) 1 :=
    under_current _ (live i)
  have law : Current z (Current.sineWind r) 1 :=
    Current.combine (each 0).rapid each (fun i => (x i:ℂ))
  have init (j : ℤ) : z j 0 = ∑ i, (x i:ℂ) * row a i j := by
    simp [z,Exact.combine,w,v,input,under,Band.init]
  have symm : OddSines (fun j => z j 0) := by
    apply Exact.combine_symm
    intro i
    simpa only [w,v,input,under,Band.init,if_pos rfl] using! row_symmetry a i
  have even (j : ℕ) : z ((2*j:ℕ):ℤ) 0 = 0 := by
    simp only [init,row_even,mul_zero,Finset.sum_const_zero]
  have high (j : ℕ) (hj : 2*m+1 < j) : z j 0 = 0 := by
    simp [init,fun i => row_high a i j hj]
  have eq (t : ℝ) : ∑ i, sineMode.center (v i) t * x i = -(exp t * (z 0 t).im) := by
    simp [z,Exact.combine,w,SlowMode.center,sineMode_signal,meanRow,Complex.im_sum,
      Finset.mul_sum,mul_comm,Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have top : Tendsto (fun t => exp t * (z 0 t).im) atTop (𝓝 0) := by
    have lim := tendsto_finsetSum Finset.univ (fun i _ =>
      (sineMode.center_limit ((exactWeight _).global_of_pos (live i))).mul_const (x i))
    rw [kill] at lim
    have l := lim.neg
    rw [neg_zero] at l
    exact l.congr fun t => neg_eq_iff_eq_neg.mpr (eq t)
  exact ⟨z,law,symm,even,high,top,init,eq⟩

theorem table_det (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < 1) (ha : a ≠ 0)
    (live : ∀ i : Fin (m+1), 0 < observable (input r a i))
    (ord : StrictMono d) (pos : ∀ i, 0 < d i) : (table r a d).det ≠ 0 := by
  intro bad
  obtain ⟨x,ne,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  have kill := congrFun h 0
  rw [table_zero,Pi.zero_apply] at kill
  obtain ⟨z,law,symm,even,high,top,init,eq⟩ := input_combination live kill
  have zeros (i : Fin m) : (z 0 (d i)).im = 0 := by
    have e := congrFun h i.succ
    rw [table_date,Pi.zero_apply] at e
    exact (mul_eq_zero.mp (neg_eq_zero.mp ((eq _).symm.trans e))).resolve_left (exp_pos _).ne'
  have clear := Exact.zero_test hr small cheap law symm even high top ord pos zeros
  exact ne (funext (row_separate ha x fun j => (init j).symm.trans (clear j)))

/-- Choose a normalization small enough that every basis experiment
is global. This is internal to forming the table. -/
theorem live_inputs (m : ℕ) (small : 3 * minusOne (wind r).shear.val < allowance B) :
    ∃ a : ℝ, 0 < a ∧ ∀ i : Fin (m+1), 0 < observable (input r a i) := by
  have all : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i : Fin (m+1), 0 < observable (input r a i) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [cargo_small (wind r) (band (oddFreq i) (oddFreq i)) small] with a h
    apply lt_of_lt_of_le _ (terminal_floor _)
    apply sub_pos.mpr
    exact h.trans_le ((min_le_right _ _).trans (sub_le_self _ (exp_pos _).le))
  exact ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and all).exists

theorem table_solve (det : (table r a d).det ≠ 0) (y : Fin m → ℝ) :
    ∃ x : Fin (m+1) → ℝ, (∑ i, sineMode.amplitude (input r a i) * x i = 0) ∧
      ∀ l, ∑ i, sineMode.center (input r a i) (d l) * x i = y l := by
  let b : Fin (m+1) → ℝ := Fin.cons 0 y
  let M := table r a d
  have eq : M *ᵥ (M.det⁻¹ • M.cramer b) = b := by
    rw [mulVec_smul,mulVec_cramer,inv_smul_smul₀ det]
  refine ⟨M.det⁻¹ • M.cramer b,?_,fun l => ?_⟩
  · exact (table_zero _).symm.trans (congrFun eq 0)
  exact (table_date _ _).symm.trans (congrFun eq l.succ)

end
end APulso.Slice.Late
