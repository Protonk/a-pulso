import APulso.SquarePartition
import APulso.SquareBlock
import APulso.SquareWeights
import APulso.SquareLargest
import APulso.SquareCharge

/-! At one fixed shell sum the shorter-input blocks. Below the square
root of the upper cutoff we pay for the number of rows. Above it the
same collection of partners supplies every largest-subset test. -/

namespace APulso.SquareShell
open Toromi.Sobolev Toromi.SuccessorProcedure RelayOrders RelayPositive RelayRoots RelayInterval
open SquarePacking SquareWeights SquareLargest Finset
noncomputable section

def cost (D : ℕ) : ℝ := 384 + 48 * (1 + Real.sqrt (constant D))

theorem cost_nonneg (D : ℕ) : 0 ≤ cost D := by unfold cost; positivity

variable {x : State} {Q : Set Lattice} {G F T : Finset Order} {L α : ℝ}
variable {D r P : ℕ}

private theorem short_upper (e : Order) : length (short e) ≤ longest e := by
  rcases short_cases e with h|h
  · rw [h.1]
    exact (le_max_right _ _).trans (le_max_right _ _)
  rw [h.1]
  exact (le_max_left _ _).trans (le_max_right _ _)

private theorem w_budget (x : State) (U : Finset Lattice) :
    (∑ k ∈ U, (w x k)^2) ≤ Real.sqrt (Z x)^2 := by
  rw [Real.sq_sqrt (Z_nn x)]
  exact w_sum x U

/-- Here r is the upper end of the shell. Its lower end is r/2. -/
private theorem product (h : Kept x Q G L α) (sub : T ⊆ G)
    (shell : ∀ e ∈ T, (r:ℝ)/2 ≤ longest e ∧ longest e < (r:ℝ))
    (row : ∀ e ∈ T, (P:ℝ) ≤ length (short e) ∧ length (short e) < 2*(P:ℝ)) :
    Real.sqrt r * (∑ e ∈ T, c x e) * Real.sqrt ((P:ℝ)*r) ≤
      16 * ∑ e ∈ T, y x (short e) * w x e.1 * w x (other e) := by
  rw [mul_sum,sum_mul,mul_sum]
  refine sum_le_sum fun e he => ?_
  obtain ⟨lo,hi⟩ := shell e he
  have single := SquareWeights.block h (sub he) (by positivity) (by positivity)
    lo (by linarith only [hi]) (row e he).1
  rw [Real.sqrt_mul (by positivity)]
  have eq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r)
  linarith only [single,congrArg (fun v => v * Real.sqrt P * c x e) eq]

private theorem small (h : Kept x Q G L α) (sub : T ⊆ G) (hr : 0 < r) (hp : 0 < P)
    (shell : ∀ e ∈ T, (r:ℝ)/2 ≤ longest e ∧ longest e < (r:ℝ))
    (row : ∀ e ∈ T, (P:ℝ) ≤ length (short e) ∧ length (short e) < 2*(P:ℝ)) :
    Real.sqrt r * (∑ e ∈ T, c x e) ≤
      192 * Real.sqrt (X x) * Z x * ((P:ℝ) / Real.sqrt r) := by
  have ya : (∑ p ∈ T.image short, y x p ^ 2) ≤ Real.sqrt (X x)^2 := by
    rw [Real.sq_sqrt (X_nn x)]
    exact y_sum x _
  have le := SquareBlock.small (h.oriented.subset sub) hp (fun e he => (row e he).2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ya (w_budget x _) (w_budget x _)
  apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt ((P:ℝ)*r) by positivity)
  refine ((product h sub shell row).trans (mul_le_mul_of_nonneg_left le (by norm_num))).trans_eq ?_
  rw [show (P:ℝ)^3 = (P:ℝ)^2 * P by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),mul_assoc _ (Real.sqrt (Z x)),
    Real.mul_self_sqrt (Z_nn x)]
  field_simp
  ring

private theorem large (h : Kept x Q G L α) (sub : T ⊆ G) (low : Low T D)
    (hp : 0 < P) (pr : P ≤ r) (rp : r ≤ P^2)
    (shell : ∀ e ∈ T, (r:ℝ)/2 ≤ longest e ∧ longest e < (r:ℝ))
    (row : ∀ e ∈ T, (P:ℝ) ≤ length (short e) ∧ length (short e) < 2*(P:ℝ))
    {a : ℝ} (ha : 0 ≤ a) (ya : (∑ p ∈ T.image short, y x p ^ 2) ≤ a^2)
    (U : Finset Lattice) (partners : T.image other ⊆ U) :
    Real.sqrt r * (∑ e ∈ T, c x e) ≤
      16 * (1 + Real.sqrt (constant D)) * Real.sqrt (Z x) *
        (a * (∑ q ∈ pick U (w x) (P*r), w x q) / Real.sqrt ((P:ℝ)*r)) := by
  have hr := hp.trans_le pr
  have col (e) (he : e ∈ T) : length e.1 < 2*(r:ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) ((shell e he).2.trans_le (by linarith))
  have tail (e) (he : e ∈ T) (hn : other e ∉ pick U (w x) (P*r)) :
      w x (other e) ≤ (∑ q ∈ pick U (w x) (P*r), w x q) / ((P:ℝ)*r) := by
    apply (le_div_iff₀' (by positivity)).mpr
    simpa only [Nat.cast_mul] using outside (partners (mem_image_of_mem other he)) hn
  have le := SquareBlock.large low (h.oriented.subset sub) hp pr rp
    (fun e he => (row e he).2) col (y_nonneg x) (w_nonneg x) ha (Real.sqrt_nonneg _) ya
    (w_budget x _) _ tail
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact ((product h sub shell row).trans (mul_le_mul_of_nonneg_left le (by norm_num))).trans_eq
    (by ring)

/-- The split point is measured against the same cutoff for every row.
Both terms on the right are nonnegative, including for an empty band. -/
private theorem band_bound (h : Kept x Q G L α) (sub : T ⊆ G) (low : Low T D)
    (hr : 0 < r) (hp : 0 < P)
    (shell : ∀ e ∈ T, (r:ℝ)/2 ≤ longest e ∧ longest e < (r:ℝ))
    (row : ∀ e ∈ T, (P:ℝ) ≤ length (short e) ∧ length (short e) < 2*(P:ℝ))
    {a : ℝ} (ha : 0 ≤ a) (ya : (∑ p ∈ T.image short, y x p ^ 2) ≤ a^2)
    (U : Finset Lattice) (partners : T.image other ⊆ U) :
    Real.sqrt r * (∑ e ∈ T, c x e) ≤
      192 * Real.sqrt (X x) * Z x * (if (P:ℝ) < Real.sqrt r then (P:ℝ)/Real.sqrt r else 0) +
      16 * (1 + Real.sqrt (constant D)) * Real.sqrt (Z x) *
        (a * (∑ q ∈ pick U (w x) (P*r), w x q) / Real.sqrt ((P:ℝ)*r)) := by
  have hz := Z_nn x
  have pick_nn : 0 ≤ ∑ q ∈ pick U (w x) (P*r), w x q := sum_nonneg fun _ _ => w_nonneg x _
  split
  · exact (small h sub hr hp shell row).trans (le_add_of_nonneg_right (by positivity))
  next big =>
    rw [mul_zero,zero_add]
    obtain empty | ⟨e,he⟩ := T.eq_empty_or_nonempty
    · rw [empty,sum_empty,mul_zero]
      positivity
    have pr : P ≤ r := by
      exact_mod_cast ((row e he).1.trans (short_upper e) |>.trans (shell e he).2.le)
    have rp : r ≤ P^2 := by exact_mod_cast (Real.sqrt_le_iff.mp (le_of_not_gt big)).2
    exact large h sub low hp pr rp shell row ha ya U partners

/-- Use the same partition on the edges and on the distinct shorter
inputs. Squaring each row norm then adds up to at most X. -/
private theorem grouped (h : Kept x Q G L α) (sub : T ⊆ G) (low : Low T D)
    (hr : 0 < r) (shell : ∀ e ∈ T, (r:ℝ)/2 ≤ longest e ∧ longest e < (r:ℝ)) :
    Real.sqrt r * (∑ e ∈ T, c x e) ≤ cost D * Real.sqrt (X x) * Z x := by
  let E (i : ℕ) := SquarePartition.band (fun e => length (short e)) T ((2:ℝ)^i)
  let R (i : ℕ) := SquarePartition.band length (T.image short) ((2:ℝ)^i)
  let a (i : ℕ) := Real.sqrt (∑ p ∈ R i, y x p ^ 2)
  let U := T.image other
  have lo (e) (he : e ∈ T) : 1 ≤ length (short e) := short_one h (sub he)
  have hi (e) (he : e ∈ T) : length (short e) < (2:ℝ)^r :=
    ((short_upper e).trans_lt (shell e he).2).trans
      (by exact_mod_cast (Nat.lt_two_pow_self (n := r)))
  have parts : (∑ e ∈ T, c x e) = ∑ i ∈ range r, ∑ e ∈ E i, c x e :=
    SquarePartition.partition _ _ _ lo hi
  have mass (i : ℕ) : a i ^ 2 = ∑ p ∈ R i, y x p ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have total : (∑ i ∈ range r, a i ^ 2) ≤ X x := by
    have split := SquarePartition.partition length (fun p => y x p ^ 2) (T.image short)
      (n := r) (by
        intro p hp
        obtain ⟨e,he,rfl⟩ := mem_image.mp hp
        exact lo e he) (by
        intro p hp
        obtain ⟨e,he,rfl⟩ := mem_image.mp hp
        exact hi e he)
    simp only [mass,R]
    rw [← split]
    exact y_sum x _
  have each (i : ℕ) (_ : i ∈ range r) :
      Real.sqrt r * (∑ e ∈ E i, c x e) ≤
        192 * Real.sqrt (X x) * Z x *
          (if (2:ℝ)^i < Real.sqrt r then (2:ℝ)^i / Real.sqrt r else 0) +
        16 * (1 + Real.sqrt (constant D)) * Real.sqrt (Z x) *
          (a i * (∑ q ∈ pick U (w x) (2^i*r), w x q) / Real.sqrt ((2:ℝ)^i*r)) := by
    have st : E i ⊆ T := filter_subset _ _
    have row (e) (he : e ∈ E i) :
        ((2^i : ℕ):ℝ) ≤ length (short e) ∧ length (short e) < 2*((2^i : ℕ):ℝ) := by
      push_cast
      exact (mem_filter.mp he).2
    have rows : (E i).image short ⊆ R i := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_image_of_mem _ (st he),(mem_filter.mp he).2⟩
    have ya : (∑ p ∈ (E i).image short, y x p ^ 2) ≤ a i ^ 2 := by
      rw [mass]
      exact sum_le_sum_of_subset_of_nonneg rows fun _ _ _ => sq_nonneg _
    have band := band_bound h (st.trans sub) (low.mono st) hr (by positivity)
      (fun e he => shell e (st he)) row (Real.sqrt_nonneg _) ya U (image_subset_image st)
    push_cast at band
    exact band
  have hz := Z_nn x
  have first := SquarePartition.small r (by positivity : 0 < (r:ℝ))
  have second := picked U (w x) a r hr (fun _ _ => Real.sqrt_nonneg _) total (w_sum x U)
  rw [parts,mul_sum]
  apply (sum_le_sum each).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left first (by positivity))
    (mul_le_mul_of_nonneg_left second (by positivity))).trans_eq ?_
  unfold cost
  have sq := Real.sq_sqrt hz
  rw [show 16 * (1 + Real.sqrt (constant D)) * Real.sqrt (Z x) *
      (3 * Real.sqrt (X x) * Real.sqrt (Z x)) =
      48 * (1 + Real.sqrt (constant D)) * Real.sqrt (X x) * Real.sqrt (Z x)^2 by ring, sq]
  ring

/-- Sum every shorter-input band in one shell of longest lengths.
The shell need not start at a power of two. -/
theorem bound (h : Kept x Q G L α) (sub : F ⊆ G) (low : Low F D)
    {r : ℕ} (hr : 0 < r) :
    Real.sqrt r * (∑ e ∈ SquareCharge.block F r, c x e) ≤ cost D * Real.sqrt (X x) * Z x := by
  have st : SquareCharge.block F r ⊆ F := filter_subset _ _
  have shell (e) (he : e ∈ SquareCharge.block F r) :
      ((2*r:ℕ):ℝ)/2 ≤ longest e ∧ longest e < ((2*r:ℕ):ℝ) := by
    push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (mem_filter.mp he).2
  have nn := sum_nonneg (s := SquareCharge.block F r) (f := c x)
    fun _ he => (h.positive _ (sub (st he))).le
  refine le_trans ?_ (grouped h (st.trans sub) (low.mono st) (by positivity) shell)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast
    (show r ≤ 2*r by omega))) nn

end
end APulso.SquareShell
