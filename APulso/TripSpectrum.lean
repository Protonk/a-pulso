import APulso.TripRead
import APulso.PlanarReading

/-! On the sublattice (m,2j,0), only the kicked pair lies below the
shell of the shear. Enstrophy minus four times energy consequently
bounds the next pair that can oppose the return. -/

namespace APulso.Trip
open Toromi Toromi.Lifetime Toromi.GlobalControl Toromi.SuccessorProcedure
open Toromi.Sobolev Toromi.PeriodicStability Set Filter Real
open scoped Topology
noncomputable section

def balance (v : State) := sizeAt 1 v.val ^ 2 - 4 * energy v

def excess (v : State) (k : Lattice) :=
  (length k ^ 2 - 4) * ‖v.val k‖ ^ 2

private theorem sq_sum (v : State) (n : ℕ) (hn : n ≤ 5) :
    HasSum (fun k => (length k ^ 2)^n * ‖v.val k‖ ^ 2) (sizeAt n v.val ^ 2) := by
  have h := (lower_order v.property.1.1 hn v.property.2 : regular n v.val).hasSum
  rw [sizeAt, totalSize, Real.sq_sqrt (tsum_nonneg (fun _ => sq_nonneg _))]
  simpa only [profile, mul_pow, ← pow_mul, Nat.mul_comm n] using h

private theorem excess_sum (v : State) : HasSum (excess v) (balance v) := by
  have h0 : HasSum (fun k => ‖v.val k‖ ^ 2) (energy v) := by
    rw [SlowMode.l2]
    have s : Summable (fun k => ‖v.val k‖ ^ 2) := by
      simpa [regular, profile] using lower_order v.property.1.1 (by decide : 0 ≤ 5) v.property.2
    exact s.hasSum
  unfold excess
  simpa only [pow_one, sub_mul, balance] using
    (sq_sum v 1 (by decide)).sub (h0.mul_left 4)

private theorem dissipation_sum (v : State) :
    HasSum (fun k => (length k ^ 2 - 1) * excess v k)
      (sizeAt 2 v.val ^ 2 - 4 * sizeAt 1 v.val ^ 2 - balance v) := by
  have h := ((sq_sum v 2 (by decide)).sub ((sq_sum v 1 (by decide)).mul_left 4)).sub
    (excess_sum v)
  convert! h using 1
  funext k
  unfold excess
  ring

private theorem low {v : State} (hp : Planar v.val)
    (hy : ∀ k : Lattice, k.2.1 % 2 ≠ 0 → v.val k = 0) (k : Lattice)
    (h : k ∉ ({kick.k, -kick.k} : Finset Lattice)) : 0 ≤ excess v k := by
  by_cases hz : v.val k = 0
  · simp [excess,hz]
  have h0 : k ≠ 0 := by rintro rfl; exact hz v.property.1.1
  have u := not_not.mp (mt (hp.plane k) hz)
  have m := not_not.mp (mt (hy k) hz)
  have big : 4 ≤ length k ^ 2 := by
    rcases k with ⟨x,y,z⟩
    change z = 0 at u
    subst z
    change y % 2 = 0 at m
    simp [kick, Prod.ext_iff] at h h0
    have main : (2 : ℤ) ≤ |x| ∨ 2 ≤ |y| := by
      have px := le_abs_self x
      have nx := neg_le_abs x
      have py := le_abs_self y
      have ny := neg_le_abs y
      omega
    have sq : (4 : ℤ) ≤ x ^ 2 + y ^ 2 := by
      rcases main with w | w
      · nlinarith [sq_nonneg y, sq_abs x]
      · nlinarith [sq_nonneg x, sq_abs y]
    simp [length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three]
    exact_mod_cast sq
  exact mul_nonneg (sub_nonneg.mpr big) (sq_nonneg _)

theorem dissipation (v : State) (hp : Planar v.val)
    (hy : ∀ k : Lattice, k.2.1 % 2 ≠ 0 → v.val k = 0) (k : Lattice) :
    (length k ^ 2 - 1) * excess v k ≤
      sizeAt 2 v.val ^ 2 - 4 * sizeAt 1 v.val ^ 2 - balance v := by
  rw [← (dissipation_sum v).tsum_eq]
  apply (dissipation_sum v).summable.le_tsum
  intro p _
  by_cases h : p ∈ ({kick.k,-kick.k} : Finset Lattice)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [kick, length, EuclideanSpace.real_norm_sq_eq,
      vector, Fin.sum_univ_three]
  by_cases h0 : p = 0
  · simp [excess,h0,v.property.1.1]
  exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (frequency_gap h0))) (low hp hy p h)

theorem kick_row (v : State) (hp : Planar v.val) (hr : (v.val kick.k 1).im = 0) :
    ‖v.val kick.k‖ ^ 2 = (a v.val / 2) ^ 2 := by
  have x : v.val kick.k 0 = 0 := by
    simpa [kick, PiLp.inner_apply, freq, Fin.sum_univ_three] using v.property.1.2.2 kick.k
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, x, hp.flat, Complex.sq_norm, Complex.normSq_apply, hr, a]
  ring

theorem excess_pair (v : State) (k : Lattice) : excess v (-k) = excess v k := by
  rw [excess,excess,v.property.1.2.1]
  simp [length,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.norm_sq_eq,conjVec,vector,
    Fin.sum_univ_three]

theorem initial_row (A ε : ℝ) : (initial A ε).val kick.k = ((ε : ℂ) / 2) • kick.v := by
  simp only [initial, addKick, Pi.add_apply, Wave.cosine, Wave.harmonic]
  rw [Wave.rows_off _ _ (by decide), zero_add, Wave.rows_pos]

theorem a_initial (A ε : ℝ) : a (initial A ε).val = ε := by
  rw [a, initial_row]
  simp [kick]
  ring

theorem b_initial (A ε : ℝ) : b (initial A ε).val = 0 := by
  norm_num [b, initial, addKick, Wave.cosine, Wave.harmonic, Wave.rows,
    shear,kick,Prod.ext_iff]

theorem initial_balance (A ε : ℝ) : balance (initial A ε) = -3/2 * ε^2 := by
  have away (k : Lattice) (off : k ∉ ({kick.k,-kick.k} : Finset Lattice)) :
      excess (initial A ε) k = 0 := by
    by_cases h : k ∈ ({shear.k,-shear.k} : Finset Lattice)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> norm_num [excess,length,EuclideanSpace.real_norm_sq_eq,
        shear,vector,Fin.sum_univ_three,Matrix.cons_val_two]
    have e : (initial A ε).val k = 0 := by
      simp only [initial, addKick, Pi.add_apply, Wave.cosine, Wave.harmonic]
      rw [Wave.rows_off _ _ h,Wave.rows_off _ _ off,add_zero]
    simp [excess,e]
  rw [← (excess_sum _).tsum_eq,tsum_eq_sum away, Finset.sum_pair kick.ne_neg,
    excess_pair, excess, kick_length, initial_row, norm_smul, kick_norm]
  simp [Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  ring

private theorem off_cost (v : State) (n : ℤ) (h : (n:ℝ)^2 = 16) :
    221 * (v.val (1,n,0) 1).re ^ 2 ≤ excess v (1,n,0) := by
  have d : v.val (1,n,0) 0 = -(n:ℂ) * v.val (1,n,0) 1 := by
    have hm := v.property.1.2.2 (1,n,0)
    simp [freq, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply] at hm
    simpa [neg_mul,mul_comm] using eq_neg_of_add_eq_zero_left hm
  have l : length (1,n,0) ^ 2 = 17 := by
    norm_num [length, EuclideanSpace.real_norm_sq_eq,vector,Fin.sum_univ_three,
      Matrix.cons_val_two,h]
  rw [excess,l,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,d,norm_mul,mul_pow,
    norm_neg,Complex.norm_intCast]
  have row := sq_le_sq.mpr (show |(v.val (1,n,0) 1).re| ≤ |‖v.val (1,n,0) 1‖| by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact Complex.abs_re_le_norm _)
  rw [sq_abs,h]
  linarith only [row,sq_nonneg ‖v.val (1,n,0) 2‖]

/-- Keep the original pair and the four rows at transverse frequency four.
Everything discarded from this lower bound has nonnegative weight. -/
theorem spectrum (v : State) (hp : Planar v.val)
    (hy : ∀ k : Lattice, k.2.1 % 2 ≠ 0 → v.val k = 0) (hr : (v.val kick.k 1).im = 0) :
    -3/2 * (a v.val)^2 + 17/13 * (c v.val)^2 ≤ balance v := by
  let S : Finset Lattice := {kick.k,-kick.k,(1,4,0),-(1,4,0),(1,-4,0),-(1,-4,0)}
  have sub : ({kick.k,-kick.k} : Finset Lattice) ⊆ S := by decide
  have bound := (excess_sum v).summable.sum_le_tsum S
    (fun p h => low hp hy p (fun r => h (sub r)))
  rw [(excess_sum v).tsum_eq] at bound
  unfold S at bound
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    excess_pair,excess_pair,excess_pair] at bound
  have e : excess v kick.k = -3 * (a v.val / 2)^2 := by
    rw [excess,kick_length,kick_row v hp hr]
    ring
  unfold c
  linarith only [bound, e, off_cost v 4 (by norm_num), off_cost v (-4) (by norm_num),
    sq_nonneg ((v.val (1,4,0) 1).re - (v.val (1,-4,0) 1).re)]

end
end APulso.Trip
