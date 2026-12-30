import APulso.LineCover

/-! The dependence on the full arithmetic step in Sparse.thin is
necessary. Even one point per line admits a cubic box in a single
dyadic band when the step is at least as large as the box. -/

namespace APulso.LineCover
open Toromi.Sobolev Finset LineScale
open scoped Classical
noncomputable section

private def box (r : ℕ) : Finset Lattice :=
  Ico (2*r : ℤ) (3*r : ℤ) ×ˢ (Ico (0:ℤ) r ×ˢ Ico (0:ℤ) r)

private theorem volume (r : ℕ) : (box r).card = r ^ 3 := by
  simp only [box, card_product, Int.card_Ico]
  rw [show ((3:ℤ)*r - 2*r).toNat = r by omega]
  simp
  ring

private theorem small {p q : Lattice} {r : ℕ} (hp : p ∈ box r) (hq : q ∈ box r) :
    radius (p-q) < r := by
  simp only [box, mem_product, mem_Ico] at hp hq
  simp only [radius,Prod.fst_sub,Prod.snd_sub]
  omega

private theorem unique {r : ℕ} {k : Lattice} (hk : r ≤ radius k) :
    Sparse k 1 (box r) := by
  intro n q
  rw [← Nat.cast_one (R := ℝ), Nat.cast_le]
  apply card_le_one.mpr
  intro p hp p' hp'
  obtain ⟨hp,i,hi⟩ := mem_filter.mp hp
  obtain ⟨hp',j,hj⟩ := mem_filter.mp hp'
  have lt := small (mem_filter.mp hp).1 (mem_filter.mp hp').1
  have diff : p-p' = (i-j) • k := by
    rw [hi,hj,sub_smul]; abel
  have sc : radius ((i-j) • k) = (i-j).natAbs * radius k := by
    simp only [radius,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Int.natAbs_mul,Nat.mul_max_mul_left]
  rw [diff, sc] at lt
  by_cases h : i = j
  · rw [hi,hj,h]
  exact False.elim ((not_le.mpr lt)
    (hk.trans (Nat.le_mul_of_pos_left _ (by omega))))

private theorem inside {p : Lattice} {r : ℕ} (hp : p ∈ box r) :
    2 * (r:ℝ) ≤ length p ∧ length p < 4 * (r:ℝ) := by
  simp only [box, mem_product, mem_Ico] at hp
  have lo : 2*r ≤ radius p := by unfold radius; omega
  refine ⟨le_trans (by exact_mod_cast lo) (radius_le p), ?_⟩
  have sq : length p ^ 2 = (p.1 : ℝ)^2 + (p.2.1 : ℝ)^2 + (p.2.2 : ℝ)^2 := by
    norm_num [length, EuclideanSpace.real_norm_sq_eq, vector, Fin.sum_univ_three, Matrix.cons_val_two]
  have x : (p.1:ℝ)^2 < (3 * (r:ℝ))^2 :=
    pow_lt_pow_left₀ (by exact_mod_cast hp.1.2) (by exact_mod_cast (show 0 ≤ p.1 by omega)) (by decide)
  have y : (p.2.1:ℝ)^2 < (r:ℝ)^2 :=
    pow_lt_pow_left₀ (by exact_mod_cast hp.2.1.2) (by exact_mod_cast hp.2.1.1) (by decide)
  have z : (p.2.2:ℝ)^2 < (r:ℝ)^2 :=
    pow_lt_pow_left₀ (by exact_mod_cast hp.2.2.2) (by exact_mod_cast hp.2.2.1) (by decide)
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  linarith only [sq,x,y,z,sq_nonneg (r:ℝ)]

private theorem one_band (n : ℕ) :
    band (box (2^n)) (n+1) = box (2^n) := by
  apply filter_true_of_mem
  intro p hp
  obtain ⟨lo,hi⟩ := inside hp
  push_cast at lo hi
  rw [pow_succ]
  constructor <;> linarith only [lo,hi]

/-- Every nonzero step k admits a finite set with at most one key
on each arithmetic line that forces a thinness constant larger than
one eighth of the radius of k. -/
theorem obstruction {k : Lattice} (hk : k ≠ 0) :
    ∃ F : Finset Lattice, Sparse k 1 F ∧ ∀ C, Thin C F → (radius k : ℝ) < 8*C := by
  have rp : 1 ≤ radius k := by
    by_contra! e
    unfold radius at e
    exact hk (Prod.ext (by change k.1 = 0; omega)
      (Prod.ext (by change k.2.1 = 0; omega) (by change k.2.2 = 0; omega)))
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near rp (show (1:ℕ) < 2 by decide)
  refine ⟨box (2^n),unique lo,?_⟩
  intro C h
  have big := h (n+1)
  rw [one_band, volume, Nat.mul_comm 2 (n+1), pow_mul, pow_succ (2:ℝ) n] at big
  push_cast at big
  have size : (radius k : ℝ) < (2:ℝ)^n * 2 := by rw [pow_succ] at hi; exact_mod_cast hi
  refine size.trans_le ?_
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((2:ℝ)^n)^2)
  linarith only [big]

end
end APulso.LineCover
