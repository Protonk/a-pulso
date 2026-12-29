import APulso.SquarePacking
import APulso.SquareMatrix
import APulso.SquarePartition

/-! Charge the small shells of a remainder against the incident sums of
the whole retained graph. Each edge may be tested at both of its ends.
Taking the geometric mean lets the common-column bound act directly. -/

namespace APulso.SquareCharge
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime RelayOrders RelayVertices RelayPositive RelayRoots RelayInterval
open RelayPeel SquarePacking Finset
open scoped Classical
noncomputable section

variable {x : State} {Q : Set Lattice} {F G : Finset Order} {L α : ℝ}

private theorem incident_nn (h : Kept x Q G L α) (v : Bool × Lattice) :
    0 ≤ total inc (c x) G v :=
  sum_nonneg fun _ he => (h.positive _ (mem_filter.mp he).1).le

private theorem rows (h : Kept x Q G L α) (sub : F ⊆ G) :
    (∑ p ∈ F.image short, total inc (c x) G (false,p)) ≤ 2 * ∑ e ∈ G, c x e := by
  have cover : F.image short ⊆ inputs G := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    rcases short_cases e with a|a
    · rw [a.1]; exact (both (sub he)).1
    rw [a.1]; exact (both (sub he)).2
  rw [← RelayDeletion.inputs G (inputs G) (c x) h.oriented (fun _ he => both he)]
  exact sum_le_sum_of_subset_of_nonneg cover fun _ _ _ => incident_nn h _

private theorem cols (h : Kept x Q G L α) (sub : F ⊆ G) :
    (∑ k ∈ F.image Prod.fst, total inc (c x) G (true,k)) ≤ ∑ e ∈ G, c x e := by
  have cover : F.image Prod.fst ⊆ G.image Prod.fst := image_subset_image sub
  refine (sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => incident_nn h _)).trans_eq ?_
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g := Prod.fst) (t := G.image Prod.fst)
    (fun _ he => mem_image_of_mem Prod.fst he) (c x))
  exact sum_congr rfl fun _ _ => sum_congr (by ext; simp [inc]) fun _ _ => rfl

/-- Strict local comparisons at both ends of one edge. -/
theorem edge (h : Kept x Q G L α) (hl : 0 ≤ L) {r : ℝ} (hr : 0 ≤ r)
    {e : Order} (he : e ∈ G) (lower : r ≤ longest e) :
    L * (1+X x) * r * c x e <
      Real.sqrt (total inc (c x) G (false,short e)) *
        Real.sqrt (total inc (c x) G (true,e.1)) := by
  have hx := X_nn x
  have pos := h.positive e he
  have red := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left lower (show 0 ≤ L * (1+X x) by positivity)) pos.le
  have a := red.trans_lt (h.small e he _ (short_inc e))
  have b := red.trans_lt (h.small e he (true,e.1) rfl)
  have nn : 0 ≤ L * (1+X x) * r * c x e := by positivity
  rw [← Real.sqrt_mul (incident_nn h _)]
  apply (Real.lt_sqrt nn).mpr
  rw [sq]
  exact (mul_le_mul_of_nonneg_right a.le nn).trans_lt (mul_lt_mul_of_pos_left b (nn.trans_lt a))

abbrev Overlap (F : Finset Order) (M : ℝ) : Prop :=
  ∀ p ∈ F.image short, (∑ q ∈ F.image short, ((neighbors F p ∩ neighbors F q).card : ℝ)) ≤ M

/-- The two test vectors cost at most twice the original sum and
once the original sum, even if only a few of its edges are in F. -/
theorem shell (h : Kept x Q G L α) (hl : 0 ≤ L) (sub : F ⊆ G)
    {r M : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ M) (lower : ∀ e ∈ F, r ≤ longest e)
    (overlap : Overlap F M) :
    L * (1+X x) * r * (∑ e ∈ F, c x e) ≤ Real.sqrt (2*M) * (∑ e ∈ G, c x e) := by
  let f (p : Lattice) := Real.sqrt (total inc (c x) G (false,p))
  let g (k : Lattice) := Real.sqrt (total inc (c x) G (true,k))
  have sn : 0 ≤ ∑ e ∈ G, c x e := sum_nonneg fun _ he => (h.positive _ he).le
  have row : (∑ p ∈ F.image short, f p ^ 2) ≤ 2 * ∑ e ∈ G, c x e := by
    simpa only [f, Real.sq_sqrt (incident_nn h _)] using rows h sub
  have col : (∑ k ∈ F.image Prod.fst, g k ^ 2) ≤ ∑ e ∈ G, c x e := by
    simpa only [g, Real.sq_sqrt (incident_nn h _)] using cols h sub
  calc
    _ ≤ ∑ e ∈ F, f (short e) * g e.1 := by
      rw [mul_sum]
      exact sum_le_sum fun e he => (edge h hl hr (sub he) (lower e he)).le
    _ ≤ _ := by
      rw [sum_neighbors (h.oriented.subset sub)]
      apply le_of_sq_le_sq _ (by positivity)
      refine (SquareMatrix.bound (neighbors F) _ _ f g (fun _ _ => neighbors_sub F _)
        overlap).trans ?_
      apply (mul_le_mul (mul_le_mul_of_nonneg_left row hm) col
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring

/-- A fourth-power bound for the row overlap gives a linear cost in r. -/
theorem small (h : Kept x Q G L α) (hl : 0 ≤ L) (sub : F ⊆ G)
    {r C : ℝ} (hr : 0 < r) (hc : 0 ≤ C) (lower : ∀ e ∈ F, r ≤ longest e)
    (overlap : Overlap F (C*r^4)) :
    L * (1+X x) * (∑ e ∈ F, c x e) ≤ Real.sqrt (2*C) * r * (∑ e ∈ G, c x e) := by
  have hs := shell h hl sub hr.le (by positivity) lower overlap
  rw [← mul_assoc 2 C, Real.sqrt_mul (by positivity : 0 ≤ 2*C),
    show r^4 = (r^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)] at hs
  apply le_of_mul_le_mul_left _ hr
  linarith only [hs]

def block (F : Finset Order) (r : ℝ) : Finset Order :=
  F.filter fun e => r ≤ longest e ∧ longest e < 2*r

/-- Sum the dyadic estimate below a moving threshold. The matrix
hypothesis is needed only on the shells below the threshold. -/
theorem below (h : Kept x Q G L α) (hl : 0 ≤ L) (sub : F ⊆ G)
    {C : ℝ} (hc : 0 ≤ C) (n : ℕ)
    (overlap : ∀ i < n, Overlap (block F (2^i)) (C*(2^i : ℝ)^4)) :
    L * (1+X x) * (∑ e ∈ F with longest e < (2:ℝ)^n, c x e) ≤
      Real.sqrt (2*C) * (2:ℝ)^n * (∑ e ∈ G, c x e) := by
  induction n with
  | zero =>
    have empty : (F.filter fun e => longest e < 1) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he,lt⟩ := mem_filter.mp he
      have ge := frequency_gap (RelayPositive.distinct (h.positive e (sub he))).1
      exact (not_le.mpr lt) (ge.trans (le_max_left _ _))
    have sn : 0 ≤ ∑ e ∈ G, c x e := sum_nonneg fun _ he => (h.positive _ he).le
    rw [pow_zero, empty, sum_empty, mul_zero]
    positivity
  | succ n ih =>
    have old := ih fun i hi => overlap i (Nat.lt_succ_of_lt hi)
    have new := small h hl (F := block F (2^n)) ((filter_subset _ _).trans sub)
      (by positivity : 0 < (2:ℝ)^n) hc (fun _ he => (mem_filter.mp he).2.1)
      (overlap n (Nat.lt_succ_self n))
    rw [pow_succ', ← SquarePartition.split longest (c x) F (by positivity), mul_add]
    exact (add_le_add old new).trans_eq (by ring)

end
end APulso.SquareCharge
