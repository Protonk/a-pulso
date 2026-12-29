import APulso.SquareChange
import APulso.ResidueCount

/-! A quadratic count of shorter inputs at each output limits the share
of the selected splits. The comparison at a place always uses the
whole graph. Changing the cutoff between the two estimates does not
require a new graph. -/

namespace APulso.ResidueShare
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime RelayOrders RelayPositive RelayRoots
open RelayInterval RelayVertices RelayPeel SquarePacking SquareWeights Finset
open scoped Classical
noncomputable section

variable {x : State} {P : Set Lattice} {G F : Finset Order} {L α ε C R W z : ℝ}

private theorem short_le_longest (e : Order) : length (short e) ≤ longest e := by
  rcases short_cases e with a|a <;> rw [a.1]
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)

/-- Apply (59) only at the output. The sum on the right still includes
all its other splits. -/
private theorem one_output (h : Kept x P G L α) (sub : F ⊆ G)
    (k : Lattice) (fixed : ∀ e ∈ F, e.1 = k)
    (cap : (∑ e ∈ F, (length (short e))⁻¹) ≤ W) :
    L * (1+X x) * (∑ e ∈ F, c x e) ≤ W * total inc (c x) G (true,k) := by
  have nn : 0 ≤ total inc (c x) G (true,k) :=
    sum_nonneg fun _ he => (h.positive _ (mem_filter.mp he).1).le
  refine RelayReuse.lost_share F longest (c x) nn
    (fun e he => zero_lt_one.trans_le (longest_one h (sub he)))
    (fun e he => (h.small e (sub he) (true,k) (fixed e he)).le) ?_
  exact (sum_le_sum fun e he =>
    inv_anti₀ (zero_lt_one.trans_le (short_one h (sub he))) (short_le_longest e)).trans cap

private theorem output_sum (x : State) (F : Finset Order) (hw : 0 ≤ W)
    (cap : ∀ k : Lattice, (∑ e ∈ F with e.1 = k, 1 / length (short e)^3) ≤ W) :
    (∑ e ∈ F, 1 / length (short e)^3 * w x e.1^2) ≤ W * Z x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w_sum x (F.image Prod.fst)) hw)
  rw [← sum_fiberwise_of_maps_to (s := F) (g := Prod.fst) (t := F.image Prod.fst)
    (fun _ he => mem_image_of_mem _ he), mul_sum]
  apply sum_le_sum
  intro k _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cap k) (sq_nonneg _))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun _ he => by rw [(mem_filter.mp he).2])

/-- The two input keys determine the output. Orientation prevents
counting one unordered split twice, even on a tie in length. -/
private theorem input_sum (x : State) (ho : Oriented F) :
    (∑ e ∈ F, y x (short e)^2 * w x (other e)^2) ≤ X x * Z x := by
  have inj : Set.InjOn (fun e => (short e,other e)) ↑F := by
    intro e he f hf h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    rw [other, other, a] at b
    exact ends_inj ho he hf (Prod.ext a (sub_left_inj.mp b))
  refine (RelayReuse.projection F (F.image short) (F.image other) short other
    (fun j => y x j^2) (fun j => w x j^2)
    (fun _ he => ⟨mem_image_of_mem _ he, mem_image_of_mem _ he⟩) inj
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)).trans ?_
  exact mul_le_mul (y_sum x _) (w_sum x _) (sum_nonneg fun _ _ => sq_nonneg _) (X_nn x)

private theorem edge (h : Kept x P G L α) (e : Order) (he : e ∈ G) :
    (c x e)^2 ≤ (1 / length (short e)^3 * w x e.1^2) *
      (2 * (y x (short e)^2 * w x (other e)^2)) := by
  have hp := zero_lt_one.trans_le (short_one h he)
  refine (pow_le_pow_left₀ (h.positive e he).le (SquareChange.edge h he) 2).trans_eq ?_
  simp only [mul_pow, Real.sq_sqrt zero_le_two, negativeRow, y_sq]
  field_simp

private theorem combined (h : Kept x P G L α) (sub : F ⊆ G) (hw : 0 ≤ W)
    (cap : ∀ k : Lattice, (∑ e ∈ F with e.1 = k, 1 / length (short e)^3) ≤ W) :
    (∑ e ∈ F, c x e)^2 ≤ (W * Z x) * (2 * (X x * Z x)) := by
  have hn (e : Order) (_ : e ∈ F) : 0 ≤ 1 / length (short e)^3 * w x e.1^2 :=
    mul_nonneg (div_nonneg zero_le_one (pow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
  have hp (e : Order) (_ : e ∈ F) : 0 ≤ 2 * (y x (short e)^2 * w x (other e)^2) :=
    mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul F hn hp (fun e he => edge h e (sub he))).trans
    (mul_le_mul (output_sum x F hw cap) ?_ (sum_nonneg hp) (mul_nonneg hw (Z_nn x)))
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (input_sum x (h.oriented.subset sub)) zero_le_two

private theorem scale {A B S X Z : ℝ}
    (hc : 0 < C) (hz : 0 < z) (hx : 0 ≤ X) (hn : 0 ≤ Z)
    (large : C^2 * z^3 ≤ L) (ha : 0 ≤ A) (cut : R = (1+X) * C * z^2)
    (low : L * (1+X) * A ≤ 2*C*R * S)
    (high : B^2 ≤ (3*C/R * Z) * (2 * (X * Z))) :
    z * (A+B) ≤ 2*S + Real.sqrt 6 * Z := by
  rw [mul_add]
  apply add_le_add
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+X) * C^2 * z^2)
    calc
      _ = C^2 * z^3 * (1+X) * A := by ring
      _ ≤ L * (1+X) * A := by gcongr
      _ ≤ 2*C*R * S := low
      _ = _ := by rw [cut]; ring
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    refine (mul_le_mul_of_nonneg_left high (sq_nonneg z)).trans ?_
    rw [cut]
    field_simp
    nlinarith [sq_nonneg Z]

/-- The small shorter inputs can be charged to the local comparison
at their outputs. The count applies separately at each output. -/
theorem low (h : Kept x P G L α) (sub : F ⊆ G)
    (count : ∀ k : Lattice, ResidueCount.Sparse (F.filter fun e => e.1 = k)
      (fun e => length (short e)) C)
    (hc : 0 ≤ C) (hr : 0 < R) (cut : ∀ e ∈ F, length (short e) ≤ R) :
    L * (1+X x) * (∑ e ∈ F, c x e) ≤ 2*C*R * ∑ e ∈ G, c x e := by
  let V := G.image Prod.fst
  rw [← sum_fiberwise_of_maps_to (s := F) (g := Prod.fst) (t := V)
      (fun _ he => mem_image_of_mem _ (sub he)),
    ← sum_fiberwise_of_maps_to (s := G) (g := Prod.fst) (t := V)
      (fun _ he => mem_image_of_mem _ he), mul_sum, mul_sum]
  apply sum_le_sum
  intro k _
  have cap := ResidueCount.low (count k) hc hr
    (fun _ he => zero_lt_one.trans_le (short_one h (sub (mem_filter.mp he).1)))
    (fun _ he => cut _ (mem_filter.mp he).1)
  simpa only [total, inc, if_true] using one_output h
    ((filter_subset (fun e : Order => e.1 = k) F).trans sub)
    k (fun _ he => (mem_filter.mp he).2) cap

/-- For large shorter inputs use the inverse cube at each output
and count the two input keys once across the entire graph. -/
theorem high (h : Kept x P G L α) (sub : F ⊆ G)
    (count : ∀ k : Lattice, ResidueCount.Sparse (F.filter fun e => e.1 = k)
      (fun e => length (short e)) C)
    (hc : 0 ≤ C) (hr : 0 < R) (cut : ∀ e ∈ F, R < length (short e)) :
    (∑ e ∈ F, c x e)^2 ≤ (3*C/R * Z x) * (2 * (X x * Z x)) := by
  refine combined h sub (by positivity) fun k => ?_
  exact ResidueCount.high (count k) hc hr
    (fun _ he => zero_lt_one.trans_le (short_one h (sub (mem_filter.mp he).1)))
    (fun _ he => cut _ (mem_filter.mp he).1)

/-- One cutoff balances both estimates without any bound on X.
The exceptional family may depend on the graph, date and field. -/
theorem share (h : Kept x P G L α) (sub : F ⊆ G)
    (count : ∀ k : Lattice, ResidueCount.Sparse (F.filter fun e => e.1 = k)
      (fun e => length (short e)) C)
    (hc : 0 < C) (hz : 0 < z) (large : C^2 * z^3 ≤ L) :
    z * (∑ e ∈ F, c x e) ≤ 2 * (∑ e ∈ G, c x e) + Real.sqrt 6 * Z x := by
  let R := (1+X x) * C * z^2
  have hx := X_nn x
  have hr : 0 < R := by unfold R; positivity
  have smaller {D : Finset Order} (ds : D ⊆ F) (k : Lattice) :
      ResidueCount.Sparse (D.filter fun e => e.1 = k) (fun e => length (short e)) C :=
    (count k).mono (filter_subset_filter _ ds)
  let p := fun e => length (short e) ≤ R
  have lo : F.filter p ⊆ F := filter_subset _ _
  have hi : F.filter (fun e => ¬p e) ⊆ F := filter_subset _ _
  rw [← sum_filter_add_sum_filter_not F p (c x)]
  exact scale hc hz hx (Z_nn x) large
    (sum_nonneg fun _ he => (h.positive _ (sub (lo he))).le) rfl
    (low h (lo.trans sub) (smaller lo) hc.le hr (fun _ he => (mem_filter.mp he).2))
    (high h (hi.trans sub) (smaller hi) hc.le hr (fun _ he => lt_of_not_ge (mem_filter.mp he).2))

/-- Fix the desired share before specifying the state or its graph.
Every larger local constant works with the same quadratic count. -/
theorem threshold (hC : 0 < C) (ha : 0 < α) (he : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {x : State} {P : Set Lattice} {G F : Finset Order} {L : ℝ},
      L₀ ≤ L → Kept x P G L α → F ⊆ G →
      (∀ k : Lattice, ResidueCount.Sparse (F.filter fun e => e.1 = k)
        (fun e => length (short e)) C) →
      (∑ e ∈ F, c x e) < ε * ∑ e ∈ G, c x e := by
  let z := (2 + Real.sqrt 6 / α) / ε
  have hz : 0 < z := by unfold z; positivity
  refine ⟨C^2 * z^3, by positivity, ?_⟩
  intro x P G F L hL h sub count
  apply lt_of_mul_lt_mul_left _ hz.le
  refine (share h sub count hC hz hL).trans_lt ?_
  have strict := mul_lt_mul_of_pos_left h.big (by positivity : 0 < Real.sqrt 6 / α)
  rw [← mul_assoc, div_mul_cancel₀ _ ha.ne'] at strict
  rw [← mul_assoc, show z * ε = 2 + Real.sqrt 6 / α from div_mul_cancel₀ _ he.ne', add_mul]
  exact add_lt_add_right strict _

end
end APulso.ResidueShare
