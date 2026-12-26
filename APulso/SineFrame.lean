import APulso.SineRows
import APulso.SplitRows

/-! A finite collection of coordinates of the full solution gives an
invertible fitting problem. The unmeasured rows keep evolving. -/

namespace APulso.Slice.Exact
open Current Late
noncomputable section

variable {n : ℕ} {r t : ℝ} {z : Field} {u : ℕ → Field}

/-- Superpose the initial columns with real weights. -/
def combine (w : Fin n → Field) (x : Fin n → ℝ) : Field :=
  fun j s => ∑ i, (x i : ℂ) * w i j s

theorem combine_trace (w : Fin n → Field) (x : Fin n → ℝ) (j : ℕ) (s : ℝ) :
    traceRows (combine w x) j s = ∑ i, traceRows (w i) j s * x i := by
  simp [traceRows,combine,Complex.im_sum,mul_comm]

theorem combine_symm {w : Fin n → Field} (x : Fin n → ℝ)
    (symm : ∀ i, OddSines (fun j => w i j 0)) :
    OddSines (fun j => combine w x j 0) := by
  constructor
  · intro j
    simp [combine,Complex.re_sum,fun i => (symm i).imag j]
  intro j
  simp only [combine,fun i => (symm i).reflect j,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem split (hz : Current z (sineWind r) 1) (s : OddSines (fun j => z j 0))
    (small : |r| < 1/4) (ht : 0 ≤ t) (N : ℕ) (high : ∀ j : ℕ, N < j → z j 0 = 0)
    (low : ∀ i : Fin (N+1), traceRows z i.val t = 0) (j : ℤ) : z j 0 = 0 := by
  apply hz.split_zero (N := N) small ht _ _ j
  · intro i hi
    rcases le_total 0 i with h|h
    · simpa only [Int.natAbs_of_nonneg h] using high i.natAbs hi
    have off : z (-i) 0 = 0 := by
      simpa only [Int.natAbs_of_nonneg (neg_nonneg.mpr h)] using
        high (-i).natAbs (by simpa using hi)
    simpa [off] using s.reflect (-i)
  have pos (i : ℕ) (hi : i ≤ N) : z i t = 0 :=
    Complex.ext (hz.imaginary_at s.imag ht _) (low ⟨i,Nat.lt_succ_of_le hi⟩)
  intro i hi
  rcases le_total 0 i with h|h
  · simpa only [Int.natAbs_of_nonneg h] using pos i.natAbs hi
  have off : z (-i) t = 0 := by
    simpa only [Int.natAbs_of_nonneg (neg_nonneg.mpr h)] using
      pos (-i).natAbs (by simpa using hi)
  simpa [off] using hz.reflect_at s.reflect ht (-i)

def sectionRows (u : ℕ → Field) (x : Fin n → ℝ) := combine (fun k => u k.val) x

variable (cols : ∀ k, Column r k (u k))

include cols in
theorem section_flow (x : Fin n → ℝ) : Current (sectionRows u x) (sineWind r) 1 :=
  Current.combine (u := fun k : Fin n => u k.val) (cols 0).flow.rapid (fun k => (cols k.val).flow) (fun i => (x i : ℂ))

include cols in
theorem section_symm (x : Fin n → ℝ) :
    OddSines (fun j => sectionRows u x j 0) :=
  combine_symm x fun k => (cols k.val).symm

include cols in
theorem section_high (x : Fin n → ℝ) (j : ℕ) (hj : n ≤ j) : sectionRows u x j 0 = 0 := by
  unfold sectionRows combine
  apply Finset.sum_eq_zero
  intro i _
  change (x i:ℂ) * u i.val j 0 = 0
  rw [(cols i.val).initial,if_neg (by omega),mul_zero]

include cols in
theorem section_init (x : Fin n → ℝ) (j : Fin n) :
    traceRows (sectionRows u x) j.val 0 = x j := by
  simp [sectionRows,traceRows,combine,fun k => (cols k).initial,← Fin.ext_iff]

include cols in
theorem frame (hr : r ≠ 0) (small : |r| < 1/4) :
    Frame (rates hr) (fun k => traceRows (u k)) := by
  refine ⟨fun k => evolves hr (cols k).flow (cols k).symm,fun k i => ?_,?_⟩
  · simp only [traceRows,(cols k).initial]
    split <;> simp
  rintro (_|J) t ht x fit k
  · exact Fin.elim0 k
  have low (i : Fin (J+1)) : traceRows (sectionRows u x) i.val t = 0 := by
    rw [sectionRows,combine_trace]
    exact fit i
  have zero := split (section_flow cols x) (section_symm cols x) small ht J
    (section_high cols x) low k.val
  rw [← section_init cols x k,traceRows,zero,Complex.zero_im]

end
end APulso.Slice.Exact
