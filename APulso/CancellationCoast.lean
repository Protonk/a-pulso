import APulso.CancellationOrder
import APulso.AgreementBasis

/-! Prescribe a finite cancellation at any point with some interval
remaining. The initial data are finite and the higher rows at the
point of cancellation are unspecified. -/

namespace APulso.Agreement
open Toromi.SuccessorProcedure hiding step
open APulso.Slice Set
open OddPair (step)
noncomputable section

variable {H t : ℝ}

@[simp] theorem abs_reversed (a : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :
    |reversed a j t| = |a j t| := by simp [reversed,abs_mul]

/-- The full reflected line of one unforced arc from polynomial data. -/
structure OnCoast (a : ℕ → ℝ → ℝ) (J : ℕ) (H : ℝ) : Prop where
  law : Rows a step 0 0 H
  cont : ∀ j, ContinuousOn (a j) (Icc 0 H)
  high : ∀ j, J < j → a j 0 = 0
  arc : ∃ u : ℝ → State, u 0 = polynomialStart (1/4) J (fun j => a j 0) ∧
    Arc u (fun _ => 0) 0 H ∧ (∀ x ∈ Icc 0 H, overShear (u x) (step x)) ∧
    (∀ j, ∀ x ∈ Icc 0 H, rows 1 1 u j x = signedRows a j x)

theorem prescribe_reversed (J : ℕ) (hJ : 1 ≤ J) (ht : t ∈ Ico 0 H) (target : ℕ → ℝ) :
    ∃ a, OnCoast a J H ∧ ∀ j ≤ J, reversed a j t = target j := by
  have hH := ht.1.trans ht.2.le
  have hd : ∀ x ∈ Ico 0 t, |step x| ≤ 1/4 := by
    intro x hx
    unfold step
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)) (by norm_num)
  obtain ⟨a,h,c,bd,high,lo⟩ := prescribe_low hJ (Ico_subset_Icc_self ht) hd
    (step_basis J hH) (fun i => (-1:ℝ)^i.val * target i.val)
  have hs : Rows a (shear (1/4)) 0 0 H := step_eq_shear ▸ h
  obtain ⟨u,hi,hu,vert,line⟩ := hs.realize hH c bd high
  rw [← step_eq_shear] at vert
  refine ⟨a,⟨h,c,high,u,hi,hu,vert,line⟩,fun j hj => ?_⟩
  have eq : a j t = (-1:ℝ)^j * target j := lo ⟨j,by omega⟩
  rw [reversed,eq,← mul_assoc,← mul_pow]
  simp

/-- Choose the first m zero orders and the next coefficient independently,
including at a prescribed positive time. -/
theorem coast_delay (m : ℕ) (A B : ℝ) (ht : t ∈ Ico 0 H) :
    ∃ a, OnCoast a (m+1) H ∧ a 0 t = A ∧
      (∀ k < m, jet k (reversed a 1) t = 0) ∧ reversed a (m+1) t = B := by
  obtain ⟨a,h,eq⟩ := prescribe_reversed (m+1) (by omega) ht
    (fun j => if j ≤ m then delay j t * A else B)
  have start : a 0 t = A := by simpa using eq 0 (by omega)
  refine ⟨a,h,start,(h.law.delay_iff m ht).mpr ?_,by simpa using eq (m+1) le_rfl⟩
  intro j hj
  simpa [hj,start] using eq j (by omega)

end
end APulso.Agreement
