import APulso.ExactDates

/-! An explicit choice of wind and a coefficient bound for pricing the
release before computing any flow. -/

namespace APulso.Slice.Late
open Toromi Toromi.Sobolev Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Real
noncomputable section

theorem wind_price (r : ℝ) : 3 * minusOne (wind r).shear.val = 6 * |r| := by
  have len (j : ℤ) (one : j.natAbs = 1) : length (0,j,0) = 1 := by
    have e := Band.line_sq 0 j
    have sq : (j:ℝ)^2 = 1 := by
      rcases (show j = 1 ∨ j = -1 by omega) with h|h <;> rw [h] <;> norm_num
    have nn : 0 ≤ length (0,j,0) := norm_nonneg _
    norm_num [sq] at e
    exact e.resolve_right (by linarith only [nn])
  rw [minusOne,tsum_eq_sum (s := {(0,1,0),(0,-1,0)})]
  · rw [Finset.sum_pair (by decide)]
    norm_num [negativeRow,Band.shear_row,grad,tones,len 1 rfl,len (-1) rfl,
      PiLp.norm_single,norm_mul]
    ring
  rintro ⟨k,j,l⟩ h
  by_cases plane : k = 0 ∧ l = 0
  · obtain ⟨rfl,rfl⟩ := plane
    simp at h
    have off : tones 1 1 j = 0 := if_neg (by omega)
    simp [negativeRow,Band.shear_row,grad,off]
  simp [negativeRow,Band.shear,Band.line,plane]

private theorem row_price {n : ℕ} (i : Fin n) (k : ℤ) :
    NegativeBound (Band.line k 2 (row 1 i)) 2 := by
  let u := Band.line k 2 (row 1 i)
  let p : ℤ := oddFreq i
  have pos : 0 < p := by unfold p oddFreq; omega
  let P : Finset Lattice := {(k,p,0),(k,-p,0)}
  have support (q : Lattice) (h : q ∉ P) : negativeRow u q = 0 := by
    obtain ⟨l,j,a⟩ := q
    by_cases line : l = k ∧ a = 0
    · obtain ⟨rfl,rfl⟩ := line
      simp [P,p] at h
      have off : tones (oddFreq i) (oddFreq i) j = 0 := if_neg (by omega)
      simp [negativeRow,u,Band.line,row,grad,off]
    simp [negativeRow,u,Band.line,line]
  have bound (j : ℤ) (hj : j ≠ 0) : negativeRow u (k,j,0) ≤ 1 := by
    have le : |(j:ℝ)| ≤ length (k,j,0) := by
      apply le_of_sq_le_sq _ (show 0 ≤ length (k,j,0) from norm_nonneg _)
      rw [sq_abs,Band.line_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have hl := (abs_pos.mpr (show (j:ℝ) ≠ 0 by exact_mod_cast hj)).trans_le le
    rw [negativeRow,← div_eq_inv_mul]
    apply (div_le_one hl).mpr
    simp only [u,Band.line,and_self,↓reduceIte,PiLp.norm_single,row,grad,tones]
    split <;> simp <;> first | exact le | exact hl.le
  apply NegativeBound.of_sum (summable_of_ne_finset_zero (s := P)
    (fun q h => support q h))
  rw [minusOne,tsum_eq_sum support,show P = {(k,p,0),(k,-p,0)} from rfl,
    Finset.sum_pair (by simp; omega)]
  exact (add_le_add (bound p pos.ne') (bound (-p) (by omega))).trans (by norm_num)

/-- The price of every odd tone is bounded independently of its
frequency in the chosen normalization. -/
theorem release_price {n : ℕ} (r : ℝ) (b : Fin n → ℝ) :
    3 * minusOne (release r b).val ≤ 6 * |r| + 12 * ∑ i, |b i| := by
  let e (i j : Fin n) : ℝ := if j = i then 1 else 0
  have id_fit : fit e b = b := by funext i; simp [fit,e]
  have unit (i : Fin n) : minusOne (Band.combine (row_band 1) (e i)).cargo.val ≤ 4 := by
    have h := ((row_price i 1).add (row_price i (-1))).total
    simpa [Band.cargo,e,apply_ite Complex.ofReal,show (2:ℝ) + 2 = 4 by norm_num] using h
  have cap : minusOne (Band.combine (row_band 1) b).cargo.val ≤ 4 * ∑ i, |b i| := by
    have h := cargo_fit (row_band 1) e b
    rw [id_fit] at h
    refine h.trans ?_
    rw [mul_comm,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (unit i) (abs_nonneg _)
  have total : minusOne (release r b).val ≤ minusOne (wind r).shear.val + 4 * ∑ i, |b i| :=
    ((NegativeBound.state _).add ((NegativeBound.state _).mono cap)).total
  linarith only [total,wind_price r]

/-- An explicit wind works before even the number of dates is known. -/
theorem explicit_dates {B : ℝ} (budget : 0 < B) (m : ℕ) (d : Fin m → ℝ)
    (ord : StrictMono d) (pos : ∀ i, 0 < d i) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ 1) →
      ∃! b : Fin (m+1) → ℝ, FixedRecord B c d y (release ((1 - exp (-B))/12) b) := by
  have h := exp_lt_one_iff.mpr (neg_neg_of_pos budget)
  have rp : 0 < (1 - exp (-B))/12 := by linarith only [h]
  apply at_dates rp.ne' _ _ ord pos
  · rw [abs_of_pos rp]
    linarith only [exp_pos (-B)]
  rw [wind_price,abs_of_pos rp,allowance,lt_min_iff]
  constructor <;> linarith only [h,add_one_le_exp (-B)]

end
end APulso.Slice.Late
