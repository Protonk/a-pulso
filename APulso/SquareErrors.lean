import APulso.BrocotLattice
import APulso.RelayOrders

/-! The three possible pairs of unchanged coefficients in a split.
A weighted row sum uses only the lattice estimates below and above
one cube. The bound costs energy without a logarithm in the cutoff. -/

namespace APulso.SquareErrors
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot Finset RelayOrders
open scoped Classical
noncomputable section

private def kernel (a b : Lattice) : ℝ :=
  length a / length b / max (length a) (length b)^3

private theorem low {a : Lattice} (ha : a ≠ 0) (b : Lattice) :
    kernel a b ≤ (length a)⁻¹ * (length b)⁻¹ ^ 2 := by
  by_cases hb : b = 0
  · simp [kernel,hb,show length 0 = 0 by simp [length,vector]]
  have p : 0 < length a := zero_lt_one.trans_le (frequency_gap ha)
  have q : 0 < length b := zero_lt_one.trans_le (frequency_gap hb)
  have r : 0 < max (length a) (length b) := lt_max_of_lt_left p
  unfold kernel
  field_simp
  rw [pow_succ (max _ _)]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem high (a b : Lattice) :
    kernel a b ≤ length a * (1 / length b ^ 4) := by
  by_cases hb : b = 0
  · simp [kernel,hb,show length 0 = 0 by simp [length,vector]]
  have q : 0 < length b := zero_lt_one.trans_le (frequency_gap hb)
  unfold kernel
  calc
    _ ≤ length a / length b / length b^3 := by
      exact div_le_div_of_nonneg_left (div_nonneg (norm_nonneg _) q.le)
        (by positivity) (pow_le_pow_left₀ q.le (le_max_right ..) 3)
    _ = _ := by field_simp

private theorem row (a : Lattice) (S : Finset Lattice) :
    (∑ b ∈ S, kernel a b) ≤ 78 := by
  by_cases ha : a = 0
  · simp [kernel,ha,show length 0 = 0 by simp [length,vector]]
  have base := frequency_gap ha
  have pos : 0 < length a := zero_lt_one.trans_le base
  let n := ⌊length a⌋₊
  have pn : 1 ≤ n := Nat.le_floor (by simpa using base)
  have pn' : (1:ℝ) ≤ n := by exact_mod_cast pn
  have lo : (n:ℝ) ≤ length a := Nat.floor_le pos.le
  have hi : length a < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have first : (∑ b ∈ S ∩ cube n, kernel a b) ≤ 26 := by
    refine (sum_le_sum fun b _ => low ha b).trans ?_
    rw [← mul_sum]
    have spare := (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := S))
      (fun b _ _ => sq_nonneg ((length b)⁻¹))).trans (low_sum n)
    refine (mul_le_mul_of_nonneg_left spare (inv_nonneg.mpr pos.le)).trans ?_
    rw [inv_mul_le_iff₀ pos]
    linarith only [lo]
  have last : (∑ b ∈ S \ cube n, kernel a b) ≤ 52 := by
    refine (sum_le_sum fun b _ => high a b).trans ?_
    rw [← mul_sum]
    have cap := high_sum n pn (S \ cube n) (fun _ h => (mem_sdiff.mp h).2)
    refine (mul_le_mul_of_nonneg_left cap pos.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le pn')]
    linarith only [hi,pn']
  rw [← sum_inter_add_sum_sdiff S (cube n)]
  linarith only [first,last]

private theorem charge (u : State) (G : Finset Order) (a b : Order → Lattice)
    (inj : Set.InjOn (fun e => (a e,b e)) ↑G) :
    (∑ e ∈ G, ‖u.val (a e)‖^2 * kernel (a e) (b e)) ≤ 78 * energy u := by
  let V := G.image a
  let W := G.image b
  let f (p : Lattice × Lattice) := ‖u.val p.1‖^2 * kernel p.1 p.2
  have sub : G.image (fun e => (a e,b e)) ⊆ V ×ˢ W := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ he,mem_image_of_mem _ he⟩
  have sum : HasSum (fun k => ‖u.val k‖^2) (energy u) := by
    simpa [profile,energy_eq] using squares u 0 (by decide)
  calc
    _ = ∑ p ∈ G.image (fun e => (a e,b e)), f p := (sum_image inj).symm
    _ ≤ ∑ p ∈ V ×ˢ W, f p := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p _ _
      have ha : 0 ≤ length p.1 := norm_nonneg _
      have hb : 0 ≤ length p.2 := norm_nonneg _
      unfold f kernel
      positivity
    _ ≤ ∑ k ∈ V, 78 * ‖u.val k‖^2 := by
      rw [sum_product]
      apply sum_le_sum
      intro k _
      simp only [f,← mul_sum]
      rw [mul_comm 78]
      exact mul_le_mul_of_nonneg_left (row k W) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum.summable.sum_le_tsum V (fun _ _ => sq_nonneg _)).trans_eq sum.tsum_eq)
        (by norm_num)

private theorem two (u : State) (a b : Lattice) {r : ℝ} (ha : length a ≤ r)
    (hb : length b ≤ r) :
    2 * (‖u.val a‖ * ‖u.val b‖ / r^3) ≤
      ‖u.val a‖^2 * kernel a b + ‖u.val b‖^2 * kernel b a := by
  have h0 : length 0 = 0 := by simp [length,vector]
  by_cases za : a = 0
  · simp [kernel, za,h0,u.property.1.1]
  by_cases zb : b = 0
  · simp [kernel, zb,h0,u.property.1.1]
  have p : 0 < length a := zero_lt_one.trans_le (frequency_gap za)
  have q : 0 < length b := zero_lt_one.trans_le (frequency_gap zb)
  have m : 0 < max (length a) (length b) := lt_max_of_lt_left p
  have small := div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg (u.val a))
    (norm_nonneg (u.val b))) (pow_pos m 3) (pow_le_pow_left₀ m.le (max_le ha hb) 3)
  refine (mul_le_mul_of_nonneg_left small zero_le_two).trans ?_
  unfold kernel
  rw [max_comm (length b) (length a)]
  field_simp
  linarith only [sq_nonneg (length a * ‖u.val a‖ - length b * ‖u.val b‖)]

/-- The remaining two slots determine a split. Neither zero entries
nor repeated use of just one of the two keys cause a loss. -/
theorem pair (u : State) (G : Finset Order) (a b : Order → Lattice)
    (inj : Set.InjOn (fun e => (a e,b e)) ↑G)
    (ha : ∀ e, length (a e) ≤ longest e) (hb : ∀ e, length (b e) ≤ longest e) :
    (∑ e ∈ G, ‖u.val (a e)‖ * ‖u.val (b e)‖ / longest e ^ 3) ≤ 78 * energy u := by
  have rev : Set.InjOn (fun e => (b e,a e)) ↑G :=
    fun _ he _ hf h => inj he hf (congrArg Prod.swap h)
  have cost := sum_le_sum (s := G) fun e _ => two u (a e) (b e) (ha e) (hb e)
  rw [← mul_sum, sum_add_distrib] at cost
  linarith only [cost,charge u G a b inj,charge u G b a rev]

/-- Three unchanged pairs when the third coefficient varies in turn. -/
def weight (u : State) (e : Order) : ℝ :=
  (‖u.val (e.1-e.2)‖ * ‖u.val e.2‖ + ‖u.val (e.1-e.2)‖ * ‖u.val e.1‖ +
    ‖u.val e.2‖ * ‖u.val e.1‖) / longest e ^ 3

/-- A single energy payment for the entire screened graph. The bound
also applies to a subset chosen by its own error tests. -/
theorem bound (u : State) (G : Finset Order) :
    (∑ e ∈ G, weight u e) ≤ 234 * energy u := by
  let p (e : Order) := e.1-e.2
  have hp (e : Order) : length (p e) ≤ longest e :=
    (le_max_left ..).trans (le_max_right ..)
  have hq (e : Order) : length e.2 ≤ longest e :=
    (le_max_right ..).trans (le_max_right ..)
  have hk (e : Order) : length e.1 ≤ longest e := le_max_left ..
  have pq := pair u G p Prod.snd (by
    rintro ⟨k,q⟩ _ ⟨k',q'⟩ _ h
    change (k-q,q) = (k'-q',q') at h
    obtain ⟨h,rfl⟩ := Prod.mk.inj h
    rw [sub_left_inj.mp h]) hp hq
  have pk := pair u G p Prod.fst (by
    rintro ⟨k,q⟩ _ ⟨k',q'⟩ _ h
    change (k-q,k) = (k'-q',k') at h
    obtain ⟨h,rfl⟩ := Prod.mk.inj h
    rw [sub_right_inj.mp h]) hp hk
  have qk := pair u G Prod.snd Prod.fst (fun _ _ _ _ h => congrArg Prod.swap h) hq hk
  simp only [weight, add_div, sum_add_distrib]
  unfold p at pq pk
  linarith only [pq,pk,qk]

/-- If the comparison radius is too small on each split of F, the
whole cost of F is controlled before any repair of the incident sums. -/
theorem discard (u : State) (F : Finset Order) (w : Order → ℝ) {η B : ℝ}
    (hb : 0 ≤ B) (fail : ∀ e ∈ F, η * w e ≤ B * weight u e) :
    η * (∑ e ∈ F, w e) ≤ B * (234 * energy u) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bound u F) hb)
  rw [mul_sum, mul_sum]
  exact sum_le_sum fail

end
end APulso.SquareErrors
