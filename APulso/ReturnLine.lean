import APulso.FourierProducts
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-! At a fixed output k, sum the output heat rate divided by the
incoming heat rate over any finite part of one coset of ℤk. -/

namespace APulso.ReturnLine
open Toromi.Sobolev Toromi.PeriodicStability FourierProducts Finset
noncomputable section

private def major (j : ℤ) : ℝ := 2 / (1 + (j : ℝ)^2)

private theorem interval (N : ℕ) :
    ∑ j ∈ Icc (-(N : ℤ)) N, major j ≤ 8 - 6 / ((N : ℝ)+1) := by
  induction N with
  | zero => norm_num [major]
  | succ N ih =>
    rw [Nat.cast_succ (R := ℤ), sum_Icc_succ_eq_add_endpoints]
    refine (add_le_add le_rfl ih).trans ?_
    simp only [major, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_neg,
      neg_sq, Nat.cast_succ]
    field_simp
    nlinarith [sq_nonneg (N : ℝ)]

private theorem sum_major (T : Finset ℤ) : ∑ j ∈ T, major j ≤ 8 := by
  let N := T.sup Int.natAbs
  have incl : T ⊆ Icc (-(N : ℤ)) N := by
    intro j hj
    have : j.natAbs ≤ N := le_sup (f := Int.natAbs) hj
    rw [mem_Icc]
    omega
  exact (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by unfold major; positivity)).trans
    ((interval N).trans (sub_le_self _ (by positivity)))

private theorem coords (q : Lattice) :
    length q ^ 2 = (q.1 : ℝ)^2 + (q.2.1 : ℝ)^2 + (q.2.2 : ℝ)^2 := by
  norm_num [length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three,
    Matrix.cons_val_two]

theorem split (k q a : Lattice) :
    incomingDecay k q + incomingDecay k a =
      length (q-a)^2 + length (q+a-k)^2 + length k^2 := by
  simp only [incomingDecay, coords, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Int.cast_sub, Int.cast_add]
  ring

private theorem shift_sq (j : ℤ) (k : Lattice) :
    length (j • k)^2 = (j : ℝ)^2 * length k^2 := by
  simp [coords, zsmul_eq_mul]
  ring

/-- Measure the integer displacement from an input of least decay. -/
theorem compare {k q a : Lattice} (hk : k ≠ 0) {j : ℤ} (step : q-a = j • k)
    (le : incomingDecay k a ≤ incomingDecay k q) :
    length k^2 / incomingDecay k q ≤ 2 / (1 + (j : ℝ)^2) := by
  have eq := split k q a
  rw [step, shift_sq] at eq
  have h : length k^2 * (1 + (j : ℝ)^2) ≤ 2 * incomingDecay k q := by
    linarith only [eq, le, sq_nonneg (length (q+a-k))]
  have pos : 0 < length k := zero_lt_one.trans_le (frequency_gap hk)
  have good : 0 < incomingDecay k q := by
    linarith only [h, show 0 < length k^2 * (1 + (j : ℝ)^2) by positivity]
  exact (div_le_div_iff₀ good (by positivity)).mpr h

/-- A single label modulo ℤk. The finite set may have gaps and k
need not be primitive. -/
theorem bound {k q₀ : Lattice} (hk : k ≠ 0) (S : Finset Lattice)
    (line : ∀ q ∈ S, ∃ j : ℤ, q = q₀ + j • k) :
    ∑ q ∈ S, length k ^ 2 / incomingDecay k q ≤ 8 := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · norm_num
  obtain ⟨a,ha,least⟩ := exists_min_image S (incomingDecay k) ne
  choose! j hj using line
  let shift (q : Lattice) := j q - j a
  have step (q) (hq : q ∈ S) : q-a = shift q • k := by
    unfold shift
    rw [sub_smul]
    exact (congrArg₂ (· - ·) (hj q hq) (hj a ha)).trans (by abel)
  have inj : Set.InjOn shift ↑S := by
    intro q hq r hr same
    exact sub_left_inj.mp (show q - a = r - a by rw [step q hq, step r hr, same])
  calc
    ∑ q ∈ S, length k ^ 2 / incomingDecay k q ≤ ∑ q ∈ S, major (shift q) :=
      sum_le_sum fun q hq => compare hk (step q hq) (least q hq)
    _ = ∑ n ∈ S.image shift, major n := (sum_image inj).symm
    _ ≤ 8 := sum_major _

end
end APulso.ReturnLine
