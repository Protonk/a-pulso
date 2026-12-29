import APulso.SquareChange
import APulso.BrocotLattice

/-! Bound the contribution discarded by two lower cutoffs on the longest
key of a split. One uses only the energy. The other uses the comparison
in (59) at the output, with its incident sum taken before the cut. -/

namespace APulso.SquareShort
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.Lifetime Brocot RelayOrders RelayPositive RelayRoots RelayInterval
open RelayVertices RelayPeel SquarePacking Finset
open scoped Classical
noncomputable section

variable {r a S M L α : ℝ} {F G : Finset Order} {P : Set Lattice} {x : State}

private theorem input_le (e : Order) : length e.2 ≤ longest e :=
  (le_max_right _ _).trans (le_max_right _ _)

private theorem inverse_sq (hr : 0 ≤ r) {V : Finset Lattice}
    (cut : ∀ p ∈ V, length p ≤ r) : (∑ p ∈ V, (length p)⁻¹ ^ 2) ≤ 26 * r := by
  have sub : V ⊆ cube ⌊r⌋₊ := fun p hp =>
    (mem_cube p _).mpr (Nat.le_floor ((radius_le p).trans (cut p hp)))
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
    ((low_sum _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hr) (by norm_num)))

private theorem energy_sum (x : State) (V : Finset Lattice) :
    (∑ p ∈ V, ‖x.val p‖ ^ 2) ≤ energy x := by
  have h : HasSum (fun p => ‖x.val p‖ ^ 2) (energy x) := by
    simpa [profile, energy_eq] using Brocot.squares x 0 (by decide)
  exact (h.summable.sum_le_tsum V (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq

private theorem mass (x : State) (hr : 0 ≤ r) {V : Finset Lattice}
    (cut : ∀ p ∈ V, length p ≤ r) :
    (∑ p ∈ V, ‖x.val p‖) ^ 2 ≤ 26 * r * (r^2 * energy x) := by
  have steps (p) (hp : p ∈ V) :
      ‖x.val p‖ ^ 2 ≤ (length p)⁻¹ ^ 2 * (r^2 * ‖x.val p‖ ^ 2) := by
    by_cases h : p = 0
    · simp [h, x.property.1.1]
    have pos := zero_lt_one.trans_le (frequency_gap h)
    calc
      _ = (length p)⁻¹ ^ 2 * (length p ^ 2 * ‖x.val p‖ ^ 2) := by field_simp
      _ ≤ _ := by gcongr; exact cut p hp
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul V (fun _ _ => sq_nonneg _)
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) steps).trans ?_
  rw [← mul_sum]
  exact mul_le_mul (inverse_sq hr cut)
    (mul_le_mul_of_nonneg_left (energy_sum x V) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)

/-- At one recorded input the outputs are distinct, as are the partners.
The two square sums therefore cost at most the energy each. -/
private theorem one_input (x : State) (p : Lattice)
    (fixed : ∀ e ∈ F, e.2 = p) (cut : ∀ e ∈ F, longest e ≤ r) :
    (∑ e ∈ F, c x e) ≤ r^2 * energy x * ‖x.val p‖ := by
  have sums (f : Order → Lattice) (inj : Set.InjOn f ↑F) :
      (∑ e ∈ F, ‖x.val (f e)‖ ^ 2) ≤ energy x := by
    simpa only [sum_image inj] using energy_sum x (F.image f)
  have fst := sums Prod.fst (by
    intro e he d hd h
    exact Prod.ext h ((fixed e he).trans (fixed d hd).symm))
  have other := sums (fun e => e.1-e.2) (by
    intro e he d hd h
    have eq := (fixed e he).trans (fixed d hd).symm
    change e.1-e.2 = d.1-d.2 at h
    rw [eq] at h
    exact Prod.ext (sub_left_inj.mp h) eq)
  have bound : (∑ e ∈ F, ‖x.val e.1‖ * ‖x.val (e.1-e.2)‖) ≤ energy x := by
    apply le_of_sq_le_sq _ (energy_nn x)
    rw [sq (energy x)]
    exact (sum_mul_sq_le_sq_mul_sq F _ _).trans
      (mul_le_mul fst other (sum_nonneg fun _ _ => sq_nonneg _) (energy_nn x))
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ r^2 * ‖x.val p‖))
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  have le : length e.1 ≤ r := (le_max_left _ _).trans (cut e he)
  refine ((le_abs_self _).trans (SquareChange.paired x e)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) le 2)
    (by positivity)).trans_eq ?_
  rw [← fixed e he]
  rcases short_cases e with h|h <;> rw [h.1,h.2] <;> ring

/-- The exponent 7/2 comes from two powers of the output length and
the square root of a three-dimensional count of input frequencies. -/
theorem concentration (x : State) (hr : 0 ≤ r) (cut : ∀ e ∈ F, longest e ≤ r) :
    (∑ e ∈ F, c x e) ≤
      Real.sqrt 26 * r^((7:ℝ)/2) * (energy x)^((3:ℝ)/2) := by
  let V := F.image Prod.snd
  have low (p) (hp : p ∈ V) : length p ≤ r := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact (input_le e).trans (cut e he)
  have le : (∑ e ∈ F, c x e) ≤ r^2 * energy x * (∑ p ∈ V, ‖x.val p‖) := by
    rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := V)
      (fun _ he => mem_image_of_mem _ he), mul_sum]
    exact sum_le_sum fun p _ => one_input x p
      (fun _ he => (mem_filter.mp he).2) (fun _ he => cut _ (mem_filter.mp he).1)
  have nn := energy_nn x
  refine le.trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow (Real.sqrt 26 * _), mul_pow (Real.sqrt 26),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 26), ← Real.rpow_mul_natCast hr,
    ← Real.rpow_mul_natCast nn]
  norm_num
  exact (mul_le_mul_of_nonneg_left (mass x hr low)
    (sq_nonneg (r^2 * energy x))).trans_eq (by ring)

/-- A cutoff scaled to a contribution S costs at most a fixed multiple
of S under the energy cap M. -/
theorem low (ha : 0 ≤ a) (hs : 0 ≤ S) (hm : energy x ≤ M)
    (cut : ∀ e ∈ F, longest e ≤ a * S^((2:ℝ)/7)) :
    (∑ e ∈ F, c x e) ≤ Real.sqrt 26 * a^((7:ℝ)/2) * M^((3:ℝ)/2) * S := by
  have nn := energy_nn x
  refine (concentration x (by positivity) cut).trans ?_
  rw [Real.mul_rpow ha (by positivity), ← Real.rpow_mul hs, show (2:ℝ)/7 * (7/2) = 1 by norm_num,
    Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow nn hm
    (by norm_num : (0:ℝ) ≤ 3/2)) (by positivity)).trans_eq ?_
  ring

private theorem inverse (hr : 0 ≤ r) {V : Finset Lattice}
    (cut : ∀ p ∈ V, length p ≤ r) : (∑ p ∈ V, (length p)⁻¹) ≤ 26 * r^2 := by
  have step (p) (hp : p ∈ V) : (length p)⁻¹ ≤ r * (length p)⁻¹ ^ 2 := by
    by_cases z : length p = 0
    · simp [z]
    have pos := lt_of_le_of_ne (show 0 ≤ length p from norm_nonneg _) (Ne.symm z)
    field_simp
    exact cut p hp
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (inverse_sq hr cut) hr).trans_eq (by ring)

/-- For one output the recorded inputs are distinct. Charge the reciprocal
of the longest length against the reciprocal of that input length. -/
private theorem one_output (h : Kept x P G L α) (sub : F ⊆ G) (hr : 0 ≤ r)
    (cut : ∀ e ∈ F, longest e ≤ r) (k : Lattice) (fixed : ∀ e ∈ F, e.1 = k) :
    L * (1+X x) * (∑ e ∈ F, c x e) ≤ 26 * r^2 * total inc (c x) G (true,k) := by
  have pos (e) (he : e ∈ F) : 0 < length e.2 :=
    zero_lt_one.trans_le (frequency_gap (RelayPositive.distinct (h.positive e (sub he))).2.1)
  have nn : 0 ≤ total inc (c x) G (true,k) :=
    sum_nonneg fun _ he => (h.positive _ (mem_filter.mp he).1).le
  refine RelayReuse.lost_share F longest (c x) nn
    (fun e he => (pos e he).trans_le (input_le e))
    (fun e he => (h.small e (sub he) (true,k) (fixed e he)).le) ?_
  have inj : Set.InjOn Prod.snd ↑F :=
    fun e he f hf eq => Prod.ext ((fixed e he).trans (fixed f hf).symm) eq
  have low (p) (hp : p ∈ F.image Prod.snd) : length p ≤ r := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact (input_le e).trans (cut e he)
  have bound := inverse hr low
  rw [sum_image inj] at bound
  exact (sum_le_sum fun e he => inv_anti₀ (pos e he) (input_le e)).trans bound

/-- The small splits in any subset F are priced against the full
output sums of G. No new local comparison in F is assumed. -/
theorem small (h : Kept x P G L α) (sub : F ⊆ G) (hr : 0 ≤ r)
    (cut : ∀ e ∈ F, longest e ≤ r) :
    L * (1+X x) * (∑ e ∈ F, c x e) ≤ 26 * r^2 * ∑ e ∈ G, c x e := by
  let V := G.image Prod.fst
  rw [← sum_fiberwise_of_maps_to (s := F) (g := Prod.fst) (t := V)
      (fun _ he => mem_image_of_mem _ (sub he)),
    ← sum_fiberwise_of_maps_to (s := G) (g := Prod.fst) (t := V)
      (fun _ he => mem_image_of_mem _ he), mul_sum, mul_sum]
  apply sum_le_sum
  intro k _
  simpa only [total, inc, if_true] using one_output h
    ((filter_subset (fun e : Order => e.1 = k) F).trans sub) hr
    (fun _ he => cut _ (mem_filter.mp he).1) k (fun _ he => (mem_filter.mp he).2)

theorem small_share (h : Kept x P G L α) (sub : F ⊆ G) (hr : 0 ≤ r)
    (cut : ∀ e ∈ F, longest e ≤ r) (hl : 0 < L) :
    (∑ e ∈ F, c x e) ≤ 26 * r^2 / L * ∑ e ∈ G, c x e := by
  have nn : 0 ≤ ∑ e ∈ F, c x e := sum_nonneg fun _ he => (h.positive _ (sub he)).le
  rw [div_mul_eq_mul_div, le_div_iff₀' hl]
  exact (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hl.le (le_add_of_nonneg_right (X_nn x))) nn).trans
      (small h sub hr cut)

end
end APulso.SquareShort
