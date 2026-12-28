import APulso.PresenceSum

/-! Weight the effects of keeping a pair by the change in squared frequency.
The outer sum counts each signed key, as in `presence_sum`. -/

namespace APulso.Brocot
open Toromi Toromi.Sobolev Toromi.PeriodicStability Toromi.SuccessorProcedure
open Toromi.GlobalControl Toromi.Lifetime Finset
noncomputable section

def weightedEffect (u : State) (k q : Lattice) : ℝ :=
  (length q ^ 2 - length k ^ 2) * effect u k u.val q

def redistribution (u : State) (k : Lattice) : ℝ := ∑' q, weightedEffect u k q

private theorem cross (u : State) (p : Lattice) (S : Finset Lattice)
    (r s : ℕ) (hr : r ≤ 5) (hs : s ≤ 5) :
    ∑ q ∈ S, profile r u.val q * profile s u.val (p-q) ≤
      sizeAt r u.val * sizeAt s u.val := by
  have bound {f : Lattice → ℝ} {v : ℝ} (h : HasSum (fun k => f k ^ 2) v) :
      (∑ k ∈ S, f k ^ 2) ≤ v :=
    (h.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans h.tsum_eq.le
  have a := bound (squares u r hr)
  have b := bound (f := fun q => profile s u.val (p-q))
    ((Equiv.subLeft p).hasSum_iff.mpr (squares u s hs))
  apply le_of_sq_le_sq _ (by unfold sizeAt totalSize; positivity)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq S _ _).trans
    (mul_le_mul a b (by positivity) (sq_nonneg _))

private theorem gap (q p : Lattice) :
    |length q ^ 2 - length p ^ 2| ≤ 2 * length q * length (p-q) + length (p-q) ^ 2 := by
  have diff : vector (p-q) = vector p - vector q := by
    ext i
    fin_cases i <;> simp [vector]
  have h : |length p - length q| ≤ length (p-q) := by
    unfold length
    rw [diff]
    exact abs_norm_sub_norm_le ..
  have a : 0 ≤ length q := norm_nonneg _
  have b : 0 ≤ length p := norm_nonneg _
  have c : 0 ≤ length (p-q) := norm_nonneg _
  rw [abs_sub_comm, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg b a)]
  rw [mul_comm (length p + length q)]
  apply (mul_le_mul h (show length p + length q ≤ 2 * length q + length (p-q) by
    linarith [(abs_le.mp h).2]) (by positivity) c).trans_eq
  ring

private def gapCost (u : State) (p q : Lattice) : ℝ :=
  2 * (profile 2 u.val q * profile 1 u.val (p-q)) +
    profile 1 u.val q * profile 2 u.val (p-q)

private theorem gap_cost (u : State) (p q : Lattice) :
    |length q ^ 2 - length p ^ 2| * (profile 1 u.val q * ‖u.val (p-q)‖) ≤ gapCost u p q := by
  have a : 0 ≤ length q := norm_nonneg _
  apply (mul_le_mul_of_nonneg_right (gap q p) (by unfold profile; positivity :
    0 ≤ profile 1 u.val q * ‖u.val (p-q)‖)).trans
  unfold gapCost profile
  exact le_of_eq (by ring)

private theorem cost_list (u : State) (p : Lattice) (S : Finset Lattice) :
    ∑ q ∈ S, gapCost u p q ≤ 3 * (sizeAt 1 u.val * sizeAt 2 u.val) := by
  unfold gapCost
  rw [sum_add_distrib, ← mul_sum]
  linarith only [cross u p S 2 1 (by decide) (by decide), cross u p S 1 2 (by decide) (by decide)]

/-- Even taking absolute values before summing over the observers costs
only the amplitude of the pair times the two indicated norms. -/
theorem weightedEffect_list (u : State) (k : Lattice) (S : Finset Lattice) :
    ∑ q ∈ S, |weightedEffect u k q| ≤
      ‖u.val k‖ * (6 * (sizeAt 1 u.val * sizeAt 2 u.val)) := by
  have row (q : Lattice) : |weightedEffect u k q| ≤ ‖u.val k‖ * (gapCost u k q + gapCost u (-k) q) := by
    rw [weightedEffect,abs_mul]
    apply (mul_le_mul_of_nonneg_left (effect_bound u k u.property.1 q) (abs_nonneg _)).trans
    have b := gap_cost u (-k) q
    rw [MildState.length_neg] at b
    convert mul_le_mul_of_nonneg_left (add_le_add (gap_cost u k q) b) (norm_nonneg (u.val k))
      using 1
    ring
  apply (sum_le_sum (s := S) fun q _ => row q).trans
  rw [← mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  linarith only [cost_list u k S,cost_list u (-k) S]

private theorem joint {f : Lattice → Lattice → ℝ} (u : State) (C : ℝ)
    (h : ∀ k S, ∑ q ∈ S, |f k q| ≤ ‖u.val k‖ * C) : Summable (Function.uncurry f) := by
  apply Summable.of_norm
  simp only [Real.norm_eq_abs]
  apply (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
  refine ⟨fun k => summable_of_sum_le (fun _ => abs_nonneg _) (h k), ?_⟩
  have x := (summable_masses u.property.1.1
    (lower_order u.property.1.1 (by decide : 3 ≤ 5) u.property.2)).2.1
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _)
    (fun k => ?_) (x.mul_right C)
  exact Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) (h k)

theorem weightedEffect_summable (u : State) :
    Summable (Function.uncurry (weightedEffect u)) :=
  joint u _ (weightedEffect_list u)

private theorem observer_summable (u : State) :
    Summable (Function.uncurry (fun k q => length q ^ 2 * effect u k u.val q)) := by
  apply joint u (2 * (sizeAt 3 u.val * sizeAt 0 u.val))
  intro k S
  let F (p q : Lattice) := profile 3 u.val q * profile 0 u.val (p-q)
  have row (q : Lattice) : |length q ^ 2 * effect u k u.val q| ≤ ‖u.val k‖ * (F k q + F (-k) q) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (effect_bound u k u.property.1 q) (sq_nonneg _)).trans
    unfold F profile
    exact le_of_eq (by ring)
  apply (sum_le_sum (s := S) fun q _ => row q).trans
  rw [← mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold F
  linarith only [cross u k S 3 0 (by decide) (by decide), cross u (-k) S 3 0 (by decide) (by decide)]

theorem redistribution_eq (u : State) (k : Lattice) :
    redistribution u k = (∑' q, length q ^ 2 * effect u k u.val q) +
      2 * (length k ^ 2 * rowWork u k) := by
  have h := ((observer_summable u).prod_factor k).hasSum.sub
    ((effect_sum u k u.property.1).mul_left (length k ^ 2))
  refine ((h.congr_fun (g := weightedEffect u k) ?_).tsum_eq).trans ?_
  · intro q
    simp only [weightedEffect,sub_mul,Function.uncurry_apply_pair]
  · simp only [rowWork,Function.uncurry_apply_pair]
    ring

/-- Interchanging observer and changed pair gives four copies of production.
Subtracting the frequency of the pair adds two more. -/
theorem redistribution_sum (u : State) : HasSum (redistribution u) (6 * production u) := by
  have h : HasSum (fun q => length q ^ 2 * rowWork u q) (production u) :=
    (transfer_summable (w := fun q => length q ^ 2) (fun _ => ⟨sq_nonneg _,le_rfl⟩) u).hasSum
  have a := (observer_summable u).prod.hasSum
  have b : (∑' k, ∑' q, length q ^ 2 * effect u k u.val q) = 4 * production u := by
    rw [← (observer_summable u).tsum_comm]
    refine (HasSum.congr_fun (h.mul_left 4) ?_).tsum_eq
    intro q
    rw [tsum_mul_left,(presence_sum u q).tsum_eq]
    ring
  simp only [Function.uncurry_apply_pair] at a
  rw [b] at a
  rw [show 6 * production u = 4 * production u + 2 * production u by ring]
  exact (a.add (h.mul_left 2)).congr_fun (redistribution_eq u)

theorem redistribution_bound (u : State) (k : Lattice) :
    |redistribution u k| ≤ ‖u.val k‖ * (6 * (sizeAt 1 u.val * sizeAt 2 u.val)) := by
  have sm : Summable (weightedEffect u k) := (weightedEffect_summable u).prod_factor k
  have h := norm_tsum_le_tsum_norm sm.norm
  simp only [Real.norm_eq_abs] at h
  apply h.trans
  exact Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) (weightedEffect_list u k)

end
end APulso.Brocot
