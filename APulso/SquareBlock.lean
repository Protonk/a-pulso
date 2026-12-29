import APulso.SquareOverlap

/-! Weight the incidence matrix by the length assigned to the remaining
input. For each such input, the selected rows and columns match once.
For the smaller coefficients use the common-column estimate. -/

namespace APulso.SquareBlock
open Toromi.Sobolev RelayOrders RelayPositive SquarePacking Finset

variable {F T : Finset Order} {D P r : ℕ}
variable {y w : Lattice → ℝ} {a b : ℝ}

/-- Holding the longer input fixed makes equality of the two row
indices equivalent to equality of the two column indices. -/
private theorem same {e f : Order} (eq : other e = other f) :
    short e = short f ↔ e.1 = f.1 := by
  unfold other at eq
  constructor
  · intro h
    rwa [h,sub_left_inj] at eq
  · intro h
    rwa [h,sub_right_inj] at eq

private theorem squares (sub : T ⊆ F) {f : Order → Lattice} (x : Lattice → ℝ)
    (inj : Set.InjOn f ↑T) :
    (∑ e ∈ T, x (f e)^2) ≤ ∑ j ∈ F.image f, x j^2 := by
  have le := sum_le_sum_of_subset_of_nonneg (image_subset_image (f := f) sub)
    (fun j _ _ => sq_nonneg (x j))
  rwa [sum_image inj] at le

/-- A single partner can contribute at most the product of the two
norms, before including its own weight. -/
theorem fixed (ho : Oriented F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ya : (∑ p ∈ F.image short, y p^2) ≤ a^2)
    (wb : (∑ k ∈ F.image Prod.fst, w k^2) ≤ b^2)
    (sub : T ⊆ F) (q : Lattice) (partner : ∀ e ∈ T, other e = q) :
    (∑ e ∈ T, y (short e) * w e.1) ≤ a*b := by
  have row : Set.InjOn short ↑T := by
    intro e he f hf h
    have eq := (partner e he).trans (partner f hf).symm
    exact ends_inj ho (sub he) (sub hf) (Prod.ext h ((same eq).mp h))
  have col : Set.InjOn (Prod.fst : Order → Lattice) ↑T := by
    intro e he f hf h
    have eq := (partner e he).trans (partner f hf).symm
    exact ends_inj ho (sub he) (sub hf) (Prod.ext ((same eq).mpr h) h)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq T (fun e => y (short e)) (fun e => w e.1)).trans
    (mul_le_mul ((squares sub y row).trans ya) ((squares sub w col).trans wb)
      (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem selected (ho : Oriented F) (wn : ∀ k, 0 ≤ w k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ya : (∑ p ∈ F.image short, y p^2) ≤ a^2)
    (wb : (∑ k ∈ F.image Prod.fst, w k^2) ≤ b^2)
    (S : Finset Lattice) :
    (∑ e ∈ F with other e ∈ S, y (short e) * w e.1 * w (other e)) ≤
      a*b * ∑ q ∈ S, w q := by
  let U := F.filter fun e => other e ∈ S
  have cover : ∀ e ∈ U, other e ∈ S := fun _ h => (mem_filter.mp h).2
  rw [← sum_fiberwise_of_maps_to cover,mul_sum]
  refine sum_le_sum fun q _ => ?_
  have sub : U.filter (fun e => other e = q) ⊆ F :=
    (filter_subset _ _).trans (filter_subset _ _)
  have le := fixed ho ha hb ya wb sub q fun _ h => (mem_filter.mp h).2
  apply le_trans _ (mul_le_mul_of_nonneg_right le (wn q))
  rw [sum_mul]
  exact (sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]).le

/-- At r ≤ P² the diagonal in the common-column count fits under
the same bound as the off-diagonal terms. -/
theorem test (h : Low F D) (ho : Oriented F) (hp : 0 < P) (hPr : P ≤ r) (hrp : r ≤ P^2)
    (row : ∀ e ∈ F, length (short e) < 2*(P:ℝ))
    (col : ∀ e ∈ F, length e.1 < 2*(r:ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ya : (∑ p ∈ F.image short, y p^2) ≤ a^2)
    (wb : (∑ k ∈ F.image Prod.fst, w k^2) ≤ b^2) :
    (∑ e ∈ F, y (short e) * w e.1) ≤ Real.sqrt (constant D) * a * b * ((P:ℝ)*r) := by
  have cn : 0 ≤ constant D := by unfold constant; positivity
  have rp : (r:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast hrp
  have big : 125*(r:ℝ)^3 + 33696 * (2*(D:ℝ)+1) * (r:ℝ)^2 * (P:ℝ)^2 ≤
      constant D * (r:ℝ)^2 * (P:ℝ)^2 := by
    unfold constant
    linarith only [mul_le_mul_of_nonneg_left rp (sq_nonneg (r:ℝ))]
  apply le_of_sq_le_sq _ (by positivity)
  refine (h.test ho (hp.trans_le hPr) hPr row col y w).trans ?_
  have ll := mul_le_mul big ya (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  apply (mul_le_mul ll wb (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt cn]
  ring

/-- Keep the partners in S with their full weights. For all remaining
ones a uniform bound by the selected sum divided by Pr suffices. -/
theorem large (h : Low F D) (ho : Oriented F) (hp : 0 < P) (hPr : P ≤ r) (hrp : r ≤ P^2)
    (row : ∀ e ∈ F, length (short e) < 2*(P:ℝ))
    (col : ∀ e ∈ F, length e.1 < 2*(r:ℝ))
    (yn : ∀ p, 0 ≤ y p) (wn : ∀ k, 0 ≤ w k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ya : (∑ p ∈ F.image short, y p^2) ≤ a^2)
    (wb : (∑ k ∈ F.image Prod.fst, w k^2) ≤ b^2)
    (S : Finset Lattice)
    (tail : ∀ e ∈ F, other e ∉ S → w (other e) ≤ (∑ q ∈ S, w q) / ((P:ℝ)*r)) :
    (∑ e ∈ F, y (short e) * w e.1 * w (other e)) ≤
      (1 + Real.sqrt (constant D)) * a * b * ∑ q ∈ S, w q := by
  let V := ∑ q ∈ S, w q
  have hr := hp.trans_le hPr
  have vn : 0 ≤ V := sum_nonneg fun _ _ => wn _
  have nn : 0 ≤ V / ((P:ℝ)*r) := by positivity
  have bound := test h ho hp hPr hrp row col ha hb ya wb
  rw [← sum_filter_add_sum_filter_not F (fun e => other e ∈ S)]
  calc
    _ ≤ a*b*V + (∑ e ∈ F, y (short e)*w e.1) * (V / ((P:ℝ)*r)) := by
      apply add_le_add (selected ho wn ha hb ya wb S)
      rw [sum_mul]
      apply le_trans (sum_le_sum fun e he => mul_le_mul_of_nonneg_left
        (tail e (mem_filter.mp he).1 (mem_filter.mp he).2) (mul_nonneg (yn _) (wn _)))
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => mul_nonneg (mul_nonneg (yn _) (wn _)) nn
    _ ≤ a*b*V + Real.sqrt (constant D) * a * b * ((P:ℝ)*r) * (V / ((P:ℝ)*r)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right bound nn)
    _ = _ := by
      rw [mul_assoc _ ((P:ℝ)*r), mul_div_cancel₀ _ (by positivity : (P:ℝ)*r ≠ 0)]
      unfold V
      ring

/-- The other input and the shorter one together determine the output. -/
private theorem inputs_inj (ho : Oriented F) :
    Set.InjOn (fun e => (short e,other e)) ↑F := by
  intro e he f hf h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  exact ends_inj ho he hf (Prod.ext a ((same b).mp a))

/-- For small P the number of shorter inputs alone bounds the sum.
This estimate does not require any restriction on the marks. -/
theorem small (ho : Oriented F) (hp : 0 < P)
    (row : ∀ e ∈ F, length (short e) < 2*(P:ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ya : (∑ p ∈ F.image short, y p^2) ≤ a^2)
    (wb : (∑ k ∈ F.image Prod.fst, w k^2) ≤ b^2)
    (partners : (∑ q ∈ F.image other, w q^2) ≤ b^2) :
    (∑ e ∈ F, y (short e) * w e.1 * w (other e)) ≤
      12 * Real.sqrt ((P:ℝ)^3) * a * b * b := by
  have rows : F.image short ⊆ cube (2*P) := by
    intro p h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    rw [mem_cube]
    exact_mod_cast ((radius_le _).trans (row e he).le)
  have count : ((F.image short).card : ℝ) ≤ 144 * (P:ℝ)^3 := by
    refine (Nat.cast_le.mpr (card_le_card rows)).trans ((SquarePlane.cube_count hp).trans ?_)
    gcongr
    norm_num
  have ends : (∑ e ∈ F, (y (short e) * w e.1)^2) ≤ a^2 * b^2 := by
    simp only [mul_pow]
    exact (RelayReuse.projection F (F.image short) (F.image Prod.fst) short Prod.fst
      (fun p => y p^2) (fun k => w k^2)
      (fun _ he => ⟨mem_image_of_mem _ he,mem_image_of_mem _ he⟩)
      (ends_inj ho) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).trans
        (mul_le_mul ya wb (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  have rest : (∑ e ∈ F, (w (other e))^2) ≤ 144 * (P:ℝ)^3 * b^2 := by
    have bound := RelayReuse.projection F (F.image short) (F.image other) short other
      (fun _ => 1) (fun q => w q^2) (fun _ he => ⟨mem_image_of_mem _ he,mem_image_of_mem _ he⟩)
      (inputs_inj ho) (fun _ => zero_le_one) (fun _ => sq_nonneg _)
    simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at bound
    exact bound.trans (mul_le_mul count partners (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  apply (sum_mul_sq_le_sq_mul_sq F (fun e => y (short e) * w e.1) (fun e => w (other e))).trans
  apply (mul_le_mul ends rest (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

end APulso.SquareBlock
