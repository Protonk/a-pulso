import APulso.ConfluentZeros
import APulso.ExactTable
import APulso.DateMatrix

/-! Replacing all dated observations by Taylor coefficients at one
positive clock preserves invertibility. The columns are still the
actual basis experiments under the same sine wind. -/

namespace APulso.Slice.Late
open Toromi Toromi.Lifetime Toromi.SuccessorProcedure Toromi.GlobalControl
open Set Real Matrix
open scoped ContDiff
noncomputable section

variable {r a T : ℝ} {m : ℕ}

theorem input_smooth (hr : r ≠ 0) {i : Fin (m+1)}
    (live : 0 < observable (input r a i)) :
    ContDiffOn ℝ ∞ (sineMode.center (input r a i)) (Ioi 0) := by
  let z := rows 1 1 (PeriodicIVP.flow.value (input r a i))
  have law : Current z (Current.sineWind r) 1 := under_current _ live
  have symm : OddSines (fun j => z j 0) := by
    simpa only [z,input,under,Band.init,if_pos rfl] using! row_symmetry a i
  have reg := (Exact.evolves hr law symm).smoothOn 0
  have ex : ContDiffOn ℝ ∞ exp (Ioi 0) := by fun_prop
  apply (ex.mul reg.neg).congr
  intro t _
  rw [SlowMode.center,sineMode_signal]
  rfl

/-- A null vector of the limiting table kills the amplitude and the
ordinary derivatives of the corresponding linear combination. -/
private theorem jet_kernel {L x : Fin (m+1) → ℝ} {F : Fin (m+1) → ℝ → ℝ}
    (smooth : ∀ i, ContDiffAt ℝ ∞ (F i) T) (zero : Coalescing.jet L F T *ᵥ x = 0) :
    (∑ i, L i * x i = 0) ∧
    ∀ k < m, iteratedDeriv k (fun t => ∑ i, F i t * x i) T = 0 := by
  constructor
  · simpa [Coalescing.jet,mulVec,dotProduct] using congrFun zero 0
  intro k hk
  have e := congrFun zero (Fin.succ (⟨k,hk⟩ : Fin m))
  simp only [Coalescing.jet,mulVec,dotProduct,of_apply,Fin.cons_succ,Coalescing.coeff,mul_assoc,
    ← Finset.mul_sum,Pi.zero_apply] at e
  rw [iteratedDeriv_fun_sum (f := fun i t => F i t * x i)
    (fun i _ => (contDiffAt_infty.mp (smooth i) k).mul contDiffAt_const)]
  simp only [iteratedDeriv_mul_const_field]
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

/-- One amplitude and the Taylor coefficients through order m−1 at T
identify the first m+1 odd sine coefficients. -/
theorem jet_det (hr : r ≠ 0) (small : |r| < 1/4)
    (cheap : 3 * minusOne (wind r).shear.val < 1) (ha : a ≠ 0)
    (live : ∀ i : Fin (m+1), 0 < observable (input r a i)) (ht : 0 < T) :
    (Coalescing.jet (m := m) (fun i => sineMode.amplitude (input r a i))
      (fun i => sineMode.center (input r a i)) T).det ≠ 0 := by
  intro bad
  obtain ⟨x,ne,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  obtain ⟨kill,jets⟩ := jet_kernel
    (fun i => (input_smooth hr (live i)).contDiffAt (Ioi_mem_nhds ht)) h
  obtain ⟨z,law,symm,even,high,top,init,eq⟩ := input_combination live kill
  have reg : ContDiffAt ℝ ∞ (fun t => (z 0 t).im) T := (Exact.evolves hr law symm).smooth 0 ht
  have vanish : ∀ k < m, iteratedDeriv k (fun t => (z 0 t).im) T = 0 := by
    apply (Exact.jets_mul_iff (f := exp) (by fun_prop) reg (exp_pos T).ne').mp
    intro k hk
    have v := jets k hk
    rw [funext eq,iteratedDeriv_fun_neg,neg_eq_zero] at v
    exact v
  have clear := Exact.confluent_zero_test hr small cheap law symm even high top ht vanish
  exact ne (funext (row_separate ha x fun j => (init j).symm.trans (clear j)))

end
end APulso.Slice.Late
